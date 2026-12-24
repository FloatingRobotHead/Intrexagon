module

public import Intrexagon.FreeMiddle

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

variable {f g : ℝ → Strip} {L l t r R a b d i j e s p δ : ℝ} {I : Set ℝ} {u v : Z}
  {M : Strip ≃ₜ Strip} {J : Camera} {K : Knot} {m : Mode}

def SignedMiddle (J : Camera) (K : Knot) (p : ℝ) (m : Mode) (L l r R : ℝ) :=
  ClearsSigned J K p m (Chord.image J K p) (Icc L R) (Ioo l r) (wings L l r R) ∅

structure MiddleData (J : Camera) (K : Knot) (p L l t r R : ℝ) (f : ℝ → Strip) : Prop where
  target : Target J K p L t R
  survey : OrdinaryBase J K p
  dust : Graph.CleanPlane J K p
  frame : PairFrame f L l r R
  traces : Traced J K p f (Icc L R) (Ioo l r) (wings L l r R)

def OriginalOver (J : Camera) (K : Knot) (p : ℝ) (f : ℝ → Strip) (I : Set ℝ) (u : Z) :=
  ∀ i ∈ I, (f i).2 = u ∨ proj J K p i = u → f =ᶠ[𝓝[I] i] Chord.image J K p

structure PreparedPair (J : Camera) (K : Knot) (p L l t r R : ℝ) (f : ℝ → Strip) : Prop
    extends MiddleData J K p L l t r R f where
  cuts : ∀ i ∈ ({l,r} : Set ℝ), f i = Chord.image J K p i
  read : ∀ i ∈ ({l,r} : Set ℝ), ordinate J K p i ≠ 0 →
    OriginalOver J K p f (Icc L R) (proj J K p i)

theorem Target.pair (h : Target J K p L t R) (v : Survey J K p t m)
    (s : Split J K p) (a : L < l) (b : l < r) (c : r < R) :
    PairFrame (Chord.image J K p) L l r R :=
  ⟨a,b,c,(h.track v.reg.v).cont,(h.track v.reg.v).inj,s.thin (h.rp.trans h.pl) h.live⟩

theorem MiddleData.weak (h : MiddleData J K p L l t r R f) :
    WeakErrors f (Icc L R) (Ioo l r) (wings L l r R) :=
  h.traces.errors h.frame.pieces h.dust.sparse

theorem MiddleData.finished (h : MiddleData J K p L l t r R f)
    (c : ∀ i ∈ ({l,r} : Set ℝ), (f i).2 ∉ ErrorFootprint f (Ioo l r) (wings L l r R)) :
    OpenLow f L l r R :=
  h.frame.clear h.weak (c l (Or.inl rfl)) (c r (Or.inr rfl))

theorem PreparedPair.signed (h : PreparedPair J K p L l t r R f)
    (c : i ∈ ({l,r} : Set ℝ)) (z : ordinate J K p i = 0) :
    (f i).2 ∉ ErrorFootprint f (Ioo l r) (wings L l r R) :=
  fun y => h.weak.off _ y ((congrArg (fun x : Strip => x.2.2) (h.cuts i c)).trans z)

theorem SignedMiddle.straight (sg : SignedMiddle J K p .straight L l r R)
    (h : PairFrame (Chord.image J K p) L l r R) : OpenLow (Chord.image J K p) L l r R := by
  intro δ pos
  obtain ⟨M,a,s,k,u,g⟩ := ClearsSigned.line sg pos
  exact ⟨M,a,s,k,u,g _ _ Subset.rfl h.thin⟩

theorem WeakMiddle.contact (w : WeakMiddle J K p .plane L l r R)
    (h : PairFrame (Chord.image J K p) L l r R) (t0 : Target J K p L t R)
    (c : Cleared M (Chord.image J K p) (Icc L R) (Ioo l r) (wings L l r R)
      {y | Signed .plane y} ∅ δ)
    (k : Protects J K p .plane (Ioo l r) (wings L l r R) M (Chord.image J K p)) :
    Traced J K p (M ∘ Chord.image J K p) (Icc L R) (Ioo l r) (wings L l r R) := by
  intro i mi j mj lt e
  obtain ⟨ei,ej,off⟩ := c.remains i mi j mj lt e
  simp only [Function.comp_apply,ei,ej] at lt e
  have x := h.pieces.first mi
  have y := h.pieces.last mj
  have b : Bond J K p j i := ⟨t0.live j y,t0.live i x,e.symm,lt⟩
  have n : ¬ Signed .plane (ordinate J K p i) := off
  obtain ⟨u,v⟩ := k i mi j mj b n
  have z : OnlyWeak J K p .plane j i := mj.elim ((w i mi).1 j) ((w i mi).2 j)
  have same (a) : SameView J K p (Chord.image J K p) (Icc L R) a :=
    Eventually.of_forall fun _ => rfl
  exact ⟨b,fun e => n (.inl e),z (fun s => n s.1) b,(same i).map (h.cont i x) u,
    (same j).map (h.cont j y) v⟩

theorem ordinary_read (h : PairFrame (Chord.image J K p) L l r R)
    (s : Stack.Small M δ)
    (a : StillAway J K p .plane (Chord.image J K p) (Icc L R) δ M)
    (nz : δ+δ < |u.2|) :
    OriginalOver J K p (M ∘ Chord.image J K p) (Icc L R) u := by
  intro i mi e
  have g : δ < |ordinate J K p i| := by
    have n : δ + δ < |u.2| := nz
    have pos := (dist_nonneg (x := M 0) (y := (0 : Strip))).trans_lt (s _)
    rcases e with y|y
    · have e' := s (Chord.image J K p i)
      rw [Prod.dist_eq,max_lt_iff] at e'
      have w := e'.2
      change (M (Chord.image J K p i)).2 = u at y
      rw [y,Prod.dist_eq,max_lt_iff] at w
      have z := w.2
      rw [Real.dist_eq] at z
      have near : |u.2 - ordinate J K p i| < δ := z
      have v := abs_add_le (u.2 - ordinate J K p i) (ordinate J K p i)
      rw [sub_add_cancel] at v
      linarith
    rw [← y] at n
    change δ+δ < |ordinate J K p i| at n
    linarith
  exact (h.cont i mi).eventually (a rfl i mi g)

theorem SignedMiddle.prepare (sg : SignedMiddle J K p .plane L l r R)
    (w : WeakMiddle J K p .plane L l r R)
    (h : PairFrame (Chord.image J K p) L l r R) (a : Target J K p L t R)
    (v : Survey J K p t .plane) (sp : Graph.CleanPlane J K p) (pos : 0 < δ) :
    ∃ M : Strip ≃ₜ Strip, PL.Made M ∧ Stack.Small M δ ∧
      PreparedPair J K p L l t r R (M ∘ Chord.image J K p) := by
  let size (x : ℝ) := if x = 0 then (1:ℝ) else |x| / 3
  have p0 (x) : 0 < size x := by
    unfold size
    split
    · exact one_pos
    positivity
  let k := ordinate J K p
  let ε := min δ (min (size (k l)) (size (k r)))
  have pε : 0 < ε := lt_min pos (lt_min (p0 _) (p0 _))
  obtain ⟨M,g,y,z⟩ := sg ε pε
  have ord := w.contact h a g y
  refine ⟨M,g.appr,fun x => (g.short x).trans_le (min_le_left _ _),
    ⟨a,v.base,sp,h.moved (g.thin _ _ Subset.rfl h.thin),ord⟩,?_,?_⟩
  · intro i e
    exact g.lock (fun _ m => signed_plane m) i (h.joints _ e).1 (h.joints _ e).2
  intro i e n
  apply ordinary_read h g.short z
  have low : ε ≤ size (k i) := by
    rcases e with e|e
    · rw [e]; exact (min_le_right _ _).trans (min_le_left _ _)
    rw [mem_singleton_iff.mp e]; exact (min_le_right _ _).trans (min_le_right _ _)
  change ε ≤ if ordinate J K p i = 0 then 1 else |ordinate J K p i|/3 at low
  rw [ite_eq_right n] at low
  change ε+ε < |ordinate J K p i|
  linarith

def FinishMiddle (J : Camera) (K : Knot) (p : ℝ) (m : Mode) (L l t r R : ℝ) :=
  m = .plane → ∀ f, PreparedPair J K p L l t r R f → OpenLow f L l r R

theorem SignedMiddle.finish (sg : SignedMiddle J K p m L l r R)
    (w : WeakMiddle J K p m L l r R)
    (a : Target J K p L t R) (v : Survey J K p t m) (s : Split J K p) (d : Dust J K p m)
    (ll : L < l) (lt : l < t) (tr : t < r) (rr : r < R)
    (u : FinishMiddle J K p m L l t r R) : Inward J K p L l t r R := by
  have h := a.pair v s ll (lt.trans tr) rr
  refine (h.movable ?_).inward lt tr
  cases m with
  | straight => exact sg.straight h
  | plane =>
    apply OpenLow.seq
    intro δ pos
    obtain ⟨M,b,k,y⟩ := sg.prepare w h a v (d rfl) pos
    exact ⟨M,b,k,u rfl _ y⟩

theorem FinishMiddle.on_line (x : ordinate J K p l = 0) (y : ordinate J K p r = 0) :
    FinishMiddle J K p m L l t r R := by
  intro _ f h
  apply h.finished
  intro i e
  apply h.signed e
  rcases e with z|z
  · rwa [z]
  rwa [mem_singleton_iff.mp z]

end
end Tame.Level

end
