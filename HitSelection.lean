module

public import HitDefs

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box
open Set Topology Split Lift Model
noncomputable section

def SparseHits (K : Knot) {τ : ℝ} (w : ℝ) (x : FrameBase τ)
    (P : Set Space) (R B : Prop) : Prop :=
  ∃ i j : Fin 6, i ≠ j ∧
    (∀ k, vertices K w x k ∈ K.activeImage P →
      cyclicIndex (frameIndex k) = i ∨ cyclicIndex (frameIndex k) = j) ∧
    (R → 0 = i ∨ 0 = j) ∧ (B → 5 = i ∨ 5 = j)

def SparseSix (K : Knot) (t : Fin 6 → ℝ) (P : Set Space) : Prop :=
  ∃ i j : Fin 6, i ≠ j ∧ ∀ k, K.curve (t (modelToCyclic k)) ∈ K.activeImage P → k = i ∨ k = j

theorem SparseHits.on_six {K : Knot} {τ w : ℝ} {x : FrameBase τ} {P : Set Space} {R B : Prop}
    (h : SparseHits K w x P R B) (hw : 0 < w) (hs : w < 1/2) (a b : Time)
    (red : K.curve (orderedTimes hw hs x a b 2) ∈ K.activeImage P → R)
    (blue : K.curve (orderedTimes hw hs x a b 5) ∈ K.activeImage P → B) :
    SparseSix K (orderedTimes hw hs x a b) P := by
  obtain ⟨i,j,ne,frame,r,s⟩ := h
  refine ⟨i,j,ne,?_⟩
  simp only [Fin.forall_fin_succ,Fin.forall_fin_zero,and_true]
  exact ⟨fun hk => r (red hk),frame 1,frame 3,frame 2,frame 0,fun hk => s (blue hk)⟩

set_option maxHeartbeats 1200000 in
theorem choose_hits (K : Knot) {τ w ν : ℝ} (hw : 0 < w) (hs : w < 1/2)
    (Hit : Bool → (FrameBase τ → ℝ → Model.Point) → Set Space → Set (FrameBase τ))
    (possible : ∀ i, MissPossible K hw hs ν (Hit i))
    {L : Bool → ℝ} {C : Bool → FrameBase τ → ℝ} (cc : ∀ i, Continuous (C i))
    (sel : ∀ x, (∀ i, growth K hw hs x i * C i x = L i) → Selected K hw hs x) :
    ∃ E : Errors τ, (∀ i, Continuous (E i).uncurry) ∧
      (∀ i d u, E i (topEdge d,u) = E i (bottom d,u)) ∧
      (∀ i x, ∀ r ∈ Icc 0 (lastStation K), ‖E i x r‖ < ν) ∧
      ∀ x, (∀ i, growth K hw hs x i * C i x = L i) → ¬ CollinearFrame K hw hs x →
        ∀ P ∈ Support.planes K,
        SparseHits K w x P (x ∈ Hit false (E false) P) (x ∈ Hit true (E true) P) := by
  have op : IsOpen {x : FrameBase τ | Rear.mark K hw hs x ≠ 0} :=
    isOpen_ne_fun (Rear.mark_cont K hw hs) continuous_const
  obtain ⟨S,cS,sub,cover,_⟩ := op.exists_iUnion_isClosed
  let T (n : ℕ) := S n ∩ {x | ∀ i, growth K hw hs x i * C i x = L i}
  have compact (n) : IsCompact (T n) := by
    unfold T
    rw [ofPred_forall]
    exact ((cS n).inter (isClosed_iInter fun i =>
      isClosed_eq ((growth_continuous K hw hs i).mul (cc i)) continuous_const)).isCompact
  have noncol {n x} (m : x ∈ T n) : ¬ CollinearFrame K hw hs x :=
    fun h => sub n m.1 ((Rear.mark_zero K hw hs x).mpr h)
  have sparse (n) : SparseClocks K w (Support.planes K) (T n) :=
    fun x h => (sel x h.2).2.2 (noncol h)
  let _ : Countable (Support.planes K) := (Support.countable_planes K).to_subtype
  let J := ℕ × Support.planes K × Fin 4
  let A (j : J) := {x ∈ T j.1 | vertices K w x j.2.2 ∈ K.activeImage j.2.1.val}
  let M := withGrid K (Support.planes K)
  let _ : Countable M := (withGrid_countable K (Support.countable_planes K)).to_subtype
  let I := ℕ × Support.planes K × FramePair × M
  let B (i : I) := {x ∈ T i.1 |
    vertices K w x i.2.2.1.val.1 ∈ K.activeImage i.2.1.val ∧
    vertices K w x i.2.2.1.val.2 ∈ K.activeImage i.2.2.2.val}
  have closed (P : Set Space) (k : Fin 4) : IsClosed {x : FrameBase τ |
      vertices K w x k ∈ K.activeImage P} :=
    (K.activeImage_compact _).isClosed.preimage ((continuous_apply k).comp (vertices_continuous K w))
  let targets (Y : Set (FrameBase τ) × Set Space) :=
    IsCompact Y.1 ∧ IsTotallyDisconnected Y.1 ∧ (∀ x ∈ Y.1, ¬ CollinearFrame K hw hs x) ∧
      Y.2 ∈ Support.planes K
  let D (i : I) := (B i,i.2.1.val)
  have dgood (i) : targets (D i) := by
    exact ⟨(compact i.1).inter_right ((closed _ _).inter (closed _ _)),
      sparse_two K hs (sparse i.1) (fun _ => listed_closed) i.2.2.1.property (Or.inl i.2.1.property)
        i.2.2.2.property,fun _ hx => noncol hx.1,i.2.1.property⟩
  obtain ⟨r,cr,sr,br,cl,off⟩ := possible false (range D)
    (countable_range D) (by rintro _ ⟨i,rfl⟩; exact dgood i)
  let H (j : J) := (A j ∩ Hit false r j.2.1.val,j.2.1.val)
  have bg : ∀ y ∈ range D ∪ range H, targets y := by
    rintro _ (⟨i,rfl⟩|⟨j,rfl⟩)
    · exact dgood i
    refine ⟨((compact j.1).inter_right (closed _ _)).inter_right (cl _ j.2.1.property),
      disconnected_clocks hs ?_,fun _ hx => noncol hx.1.1,j.2.1.property⟩
    intro k
    by_cases e : j.2.2 = k
    · subst k
      exact fixed_clock K (listed_closed j.2.1.property) _ fun _ h => h.1.2
    apply irrational_clock
    rintro x ⟨⟨hx,hp⟩,hit⟩ t ht
    let i : I := (j.1,j.2.1,⟨(j.2.2,k),e⟩,⟨_,Or.inr ⟨t,rfl⟩⟩)
    exact off (D i) (mem_range_self i) x ⟨hx,hp,rational_active K ht⟩ hit
  obtain ⟨b,cb,sb,bb,_,avoid⟩ := possible true (range D ∪ range H)
    ((countable_range D).union (countable_range H)) bg
  refine ⟨fun i => if i then b else r,?_,?_,?_,?_⟩
  · intro i; cases i; exact cr; exact cb
  · intro i; cases i; exact sr; exact sb
  · intro i; cases i; exact br; exact bb
  intro x eq offLine P hp
  have mem : x ∈ ⋃ n, S n := by
    rw [cover]
    exact fun h => offLine ((Rear.mark_zero K hw hs x).mp h)
  obtain ⟨n,hn⟩ := mem_iUnion.mp mem
  have xu : x ∈ T n := ⟨hn,eq⟩
  have p : P ∈ M := Or.inl hp
  let F := fun k => vertices K w x k ∈ K.activeImage P
  let col := fun k => cyclicIndex (frameIndex k)
  by_cases one : ∃ j, F j
  case neg =>
    exact ⟨0,5,by decide,fun j hj => (one ⟨j,hj⟩).elim,fun _ => .inl rfl,fun _ => .inr rfl⟩
  obtain ⟨j,hj⟩ := one
  by_cases two : ∃ k, j ≠ k ∧ F k
  · obtain ⟨k,jk,hk⟩ := two
    let i : I := (n,⟨P,hp⟩,⟨(j,k),jk⟩,⟨P,p⟩)
    have mem : x ∈ B i := ⟨xu,hj,hk⟩
    have inj : Function.Injective frameIndex := by decide
    refine ⟨col j,col k,cyclicIndex_bijective.1.ne (inj.ne jk),?_,
      fun hit => (off (D i) (mem_range_self _) x mem hit).elim,
      fun hit => (avoid (D i) (Or.inl (mem_range_self _)) x mem hit).elim⟩
    intro l hl
    by_cases jl : j = l
    · exact .inl (congrArg col jl.symm)
    by_cases kl : k = l
    · exact .inr (congrArg col kl.symm)
    exact ((sparse n).third K xu jk jl kl p p p hj hk hl).elim
  have only (k) (hk : F k) : col k = col j :=
    congrArg col (by_contra fun ne => two ⟨k,Ne.symm ne,hk⟩)
  have free : ∀ j : Fin 4, col j ≠ 0 ∧ col j ≠ 5 := by decide
  by_cases hr : x ∈ Hit false r P
  · let z : J := (n,⟨P,hp⟩,j)
    exact ⟨col j,0,(free j).1,fun k h => .inl (only k h),fun _ => .inr rfl,
      fun hit => (avoid (H z) (Or.inr (mem_range_self _)) x ⟨⟨xu,hj⟩,hr⟩ hit).elim⟩
  exact ⟨col j,5,(free j).2,fun k h => .inl (only k h),fun hit => (hr hit).elim,fun _ => .inr rfl⟩

end
end Tame.Ray.Box

end
