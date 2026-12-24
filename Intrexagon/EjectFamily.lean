module

public import Intrexagon.EjectedData

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Metric Flow Turn Stack Clear Engulf
noncomputable section
variable {b δ : ℝ} {f : ℝ → Strip} {I P Q D B : Set ℝ} {F : Set Strip}
  {M N : Strip ≃ₜ Strip} {u : Z}

def Stays (f : ℝ → Strip) (I : Set ℝ) (M : Strip ≃ₜ Strip) (X : Set ℝ) :=
  ∀ x ∈ X, Still f I M x

variable {X : Set ℝ} {E G : Set Strip}

theorem Stays.trans (h : Stays f I M X) (k : Stays (M ∘ f) I N X) :
    Stays f I (M.trans N) X := fun x m => (h x m).trans (k x m)

theorem free_follows {S : ℝ → ℝ → Prop}
    (fr : Clear.Free f I F u) (e : Eject f I S G u B M) : Clear.Free (M ∘ f) I F u := by
  intro i m k
  exact fr _ (e.visits m) (by rwa [Function.comp_apply,(e.removes i m.1 m.2).2.at_point m.1] at k)

theorem _root_.Tame.Clear.Eject.restrict {S : ℝ → ℝ → Prop}
    (e : Eject f I S F u B M) (sub : G ⊆ F) : Eject f I S G u B M :=
  ⟨e.approx,e.height,e.fixed.mono sub,e.thin,e.removes,e.keeps⟩

def ReservedAt (f : ℝ → Strip) (I P Q : Set ℝ) (b : ℝ) (X : Set ℝ) (E : Set Strip) (B : Set ℝ) :=
  ∀ {M : Strip ≃ₜ Strip} {F : Set Strip} {D : Set ℝ},
    Eject f I (adverse f P Q) F (f b).2 D M → Stays f I M X →
    ∀ {G : Set Strip} {δ : ℝ}, IsClosed G → Clear.Free (M ∘ f) I G (f b).2 →
    0 < δ → ∃ N, Stack.Small N δ ∧
      Eject (M ∘ f) I (adverse f P Q) (G ∪ E) (f b).2 B N ∧ Stays (M ∘ f) I N X

theorem reserve_bands {s t : ℝ} {W : Set ℝ} {U T : Set Z}
    (a : UniformAt f (Icc s t) (withinBands (adverse f P Q) W) (f b).2)
    (l : s < t) (c : ContinuousOn f (Icc s t)) (j : InjOn f (Icc s t))
    (bad_set : Graph.Thin (bad f (Icc s t) (adverse f P Q)))
    (side : Side U (f b).2) (thinT : Graph.Thin T) (cl : IsClosed B)
    (H : Set ℝ) (subH : H ⊆ W)
    (edge : ∀ x ∈ visits f (Icc s t) (f b).2, x ∈ B →
      ∀ᶠ y in 𝓝[Icc s t] x, y ∈ H ∧ (f y).2 ∉ U ∧ ((f y).2 ∈ closure U → (f y).2 ∈ T))
    (cover : ∀ x ∈ visits f (Icc s t) (f b).2,
      (∀ᶠ y in 𝓝[Icc s t] x, y ∈ H) ∨
      (∀ᶠ y in 𝓝[Icc s t] x, ∀ z ∈ H, adverse f P Q z y ∨ adverse f P Q y z → (f y).2 ∈ closure U) ∨
      (∀ᶠ y in 𝓝[Icc s t] x, y ∈ W ∧ ((f y).2 = (f b).2 → ∃ᶠ j in 𝓝[Icc s t] y, (f j).2 ∈ U)))
    (pin : b ∈ X) (st : ∀ i ∈ X, i ∈ Icc s t ∧ i ∉ W ∧ (f i).2 = (f b).2)
    (φ : ℝ → ℝ) (cφ : Continuous φ) (agrees : ∀ i ∈ Icc s t, φ (f i).1 = (f i).1)
    (outside : ∀ y ∉ E, φ y.1 = y.1) (base : ∀ y ∈ E, φ y.1 = (f b).1) :
    ReservedAt f (Icc s t) P Q b X E B := by
  intro M F D e kept K δ closed free p
  let I := Icc s t
  let u := (f b).2
  let R := adverse f P Q
  let f' := M ∘ f
  have c' : ContinuousOn f' I := M.continuous.comp_continuousOn c
  let pinned := {y ∈ W | (f y).2 = u → ∃ᶠ j in 𝓝[I] y, (f j).2 ∈ U}
  let protectedSet := {y | ∀ z ∈ H, R z y ∨ R y z → (f y).2 ∈ closure U}
  let good (A : Set ℝ) := ((A ⊆ H ∨ A ⊆ pinned) ∨ A ⊆ protectedSet) ∧
    ((A ∩ B).Nonempty → ∀ y ∈ A, y ∈ H ∧ (f y).2 ∉ U ∧ ((f y).2 ∈ closure U → (f y).2 ∈ T))
  have ready (x) (m : x ∈ visits f I u) : ∃ V ∈ 𝓝[I] x, ∀ A ⊆ V, good A := by
    by_cases d : x ∈ B
    · exact ⟨_,edge x m d,fun _ a =>
        ⟨.inl (.inl (fun _ y => (a y).1)),fun _ _ y => a y⟩⟩
    have off : Bᶜ ∈ 𝓝[I] x := mem_nhdsWithin_of_mem_nhds (cl.isOpen_compl.mem_nhds d)
    obtain ⟨V,v,w⟩ : ∃ V ∈ 𝓝[I] x, (V ⊆ H ∨ V ⊆ pinned) ∨ V ⊆ protectedSet := by
      rcases cover x m with a|a|a
      · exact ⟨H,a,.inl (.inl Subset.rfl)⟩
      · exact ⟨protectedSet,a,.inr Subset.rfl⟩
      exact ⟨pinned,a,.inl (.inr Subset.rfl)⟩
    refine ⟨_,inter_mem v off,fun A a => ⟨?_,fun ⟨_,y,z⟩ => ((a y).2 z).elim⟩⟩
    have sub := a.trans inter_subset_left
    exact w.imp (Or.imp sub.trans sub.trans) sub.trans
  obtain ⟨ι,fin,A,h,ρ,pos,stage,ha,same,seed⟩ := a.seeded l c c'
    (M.injective.injOn.comp j (mapsTo_univ _ _)) (e.thin u) closed free e.visits
    (fun _ m => (e.removes _ m.1 m.2).2) good ready
  have hit (i) : u ∈ Tip.shadow f' (A i) := by
    obtain ⟨x,m,nb⟩ := seed i
    have xi := mem_of_mem_nhdsWithin m.1 nb
    exact ⟨x,xi,(congrArg Prod.snd (same i xi)).trans m.2⟩
  let Y := {i | (A i ∩ B).Nonempty}
  let J := {i | A i ⊆ H ∨ A i ⊆ pinned}
  have active (i) (n : i ∈ J) : A i ⊆ W := n.elim (fun v => v.trans subH) (fun v => v.trans (sep_subset _ _))
  have mark (i) (m : i ∈ Y) (x) (mx : x ∈ A i) :
      x ∈ H ∧ (f' x).2 ∉ U ∧ ((f' x).2 ∈ closure U → (f' x).2 ∈ T) := by
    rw [same i mx]
    exact (ha i).2 m x mx
  have root : Root (ball u ρ) u (fun i => Tip.shadow f' (A i)) Y U T := by
    refine ⟨side,?_,?_⟩
    · intro i n
      apply disjoint_left.mpr
      rintro _ ⟨s,k,rfl⟩
      exact (mark i n s k).2.1
    rintro i n _ ⟨⟨⟨s,k,rfl⟩,v⟩,_⟩
    exact (mark i n s k).2.2 v
  obtain ⟨O,d,sm,G,g,k⟩ := stage.pinned root thinT hit
    (fun _ v => lt_irrefl _ v.2.2) same bad_set (ball_mem_nhds _ pos) J p
  have cross {i j : ι} {x y : ℝ} (il : x ∈ A i) (jl : y ∈ A j) (r : R x y ∨ R y x)
      (hi : i ∈ J) (hj : j ∉ J) : G i = Homeomorph.refl Z ∨ (f' y).2 ∈ closure U := by
    rw [same j jl]
    rcases hi with b|b
    · exact .inr (((ha j).1.resolve_left hj) jl x (b il) r)
    obtain ⟨v,mv,nb⟩ := seed i
    have freq := (b (mem_of_mem_nhdsWithin mv.1 nb)).2 mv.2
    have cv := c.snd v mv.1
    rw [ContinuousWithinAt,mv.2] at cv
    exact .inl (k i (isClosed_closure.mem_of_frequently_of_tendsto ((freq.and_eventually nb).mono
      (fun s a => subset_closure (show (f s).2 ∈ U ∩ Tip.shadow f' (A i) from
        ⟨a.1,s,a.2,congrArg Prod.snd (same i a.2)⟩))) cv))
  let h' := h.clamp φ cφ
  have high : Clear.Stage f' I (withinBands R W) (K \ E) (ball u ρ) A h' := by
    refine ⟨stage.spatial,stage.comparisons,stage.sub,?_,?_⟩
    · intro s ms r
      obtain ⟨j,b,k⟩ := stage.locate _ ms r
      refine ⟨j,b,?_⟩
      filter_upwards [self_mem_nhdsWithin,k] with t mt eq
      exact (congrArg (h.gate j) (show φ (f' t).1 = (f' t).1 by
        rw [show (f' t).1 = (f t).1 from e.height _,agrees _ mt])).trans eq
    intro y my n j
    exact (congrArg (h.gate j) (outside _ my.2)).trans (stage.safe _ my.1 n j)
  obtain ⟨N,y⟩ := h'.place (fun i => (g.step i).lift)
  have anchor (i) (m : i ∈ X) : i ∈ visits f' I u := by
    obtain ⟨mi,_,v⟩ := st i m
    exact ⟨mi,(congrArg Prod.snd ((kept _ m).at_point mi)).trans v⟩
  have fix : EqOn N id E := by
    intro t mt
    obtain ⟨mb,nb,_⟩ := st b pin
    obtain ⟨i,ix,v⟩ := stage.locate b mb ((anchor b pin).2.symm ▸ mem_ball_self pos)
    have off : i ∉ J := fun v => nb (active i v ix)
    have k : h'.gate i t.1 = 1 := (congrArg (h.gate i)
      ((base _ mt).trans (e.height _).symm)).trans (v.self_of_nhdsWithin mb)
    exact Prod.ext (y.height t) ((y.plateau i t k).trans (by rw [g.off i off]; rfl))
  have target (i) (n : (A i ∩ B).Nonempty) : i ∈ Y ∩ J :=
    ⟨n,.inl (fun _ v => (mark i n _ v).1)⟩
  obtain ⟨l,j⟩ := high.eject g active target side.touch c' ordConnected_Icc e.thin d (mem_ball_self pos) y (by
    intro i j s l t n r eq
    by_cases hi : i ∈ J
    · by_cases hj : j ∈ J
      · exact .inl ⟨hi,hj⟩
      rcases cross l n (.inl r) hi hj with w|w
      · exact .inr (.inl ⟨w,g.off j hj⟩)
      exact .inr (.inr (by rw [eq,g.off j hj]; exact w))
    by_cases hj : j ∈ J
    · rcases cross n l (.inr r) hj hi with w|w
      · exact .inr (.inl ⟨g.off i hi,w⟩)
      exact .inr (.inr (by rw [g.off i hi]; exact w))
    exact .inr (.inl ⟨g.off i hi,g.off j hj⟩))
  refine ⟨N,short_in_patch y.height y.outside p sm,⟨l.approx,l.height,?_,l.thin,l.removes,l.keeps⟩,
    fun i m => j i (anchor i m) (st i m).2.1⟩
  rintro t (v|v)
  · exact (em (t ∈ E)).elim (fun a => fix a) (fun a => l.fixed ⟨v,a⟩)
  exact fix v

theorem reserve_one {s t : ℝ} {W : Set ℝ} {U T : Set Z}
    (a : UniformAt f (Icc s t) (withinBands (adverse f P Q) W) (f b).2)
    (l : s < t) (c : ContinuousOn f (Icc s t)) (j : InjOn f (Icc s t))
    (bad_set : Graph.Thin (bad f (Icc s t) (adverse f P Q)))
    (side : Side U (f b).2) (thinT : Graph.Thin T) (cl : IsClosed B)
    (mb : b ∈ Icc s t) (bv : b ∉ W)
    (H : Set ℝ) (subH : H ⊆ W)
    (edge : ∀ x ∈ visits f (Icc s t) (f b).2, x ∈ B →
      ∀ᶠ y in 𝓝[Icc s t] x, y ∈ H ∧ (f y).2 ∉ U ∧ ((f y).2 ∈ closure U → (f y).2 ∈ T))
    (cover : ∀ x ∈ visits f (Icc s t) (f b).2,
      (∀ᶠ y in 𝓝[Icc s t] x, y ∈ H) ∨
      (∀ᶠ y in 𝓝[Icc s t] x, ∀ z ∈ H, adverse f P Q z y ∨ adverse f P Q y z → (f y).2 ∈ closure U) ∨
      (∀ᶠ y in 𝓝[Icc s t] x, y ∈ W ∧ ((f y).2 = (f b).2 → ∃ᶠ j in 𝓝[Icc s t] y, (f j).2 ∈ U)))
    : ReservedAt f (Icc s t) P Q b {b} ∅ B :=
  reserve_bands a l c j bad_set side thinT cl H subH edge cover rfl
    (by rintro _ rfl; exact ⟨mb,bv,rfl⟩) id continuous_id (fun _ _ => rfl)
    (fun _ _ => rfl) (by simp)

def ReservedCover (f : ℝ → Strip) (I P Q : Set ℝ) (b : ℝ) (X : Set ℝ) (E : Set Strip) (B : Set ℝ) :=
  ∀ i ∈ B, i ∈ visits f I (f b).2 → ∃ V ∈ 𝓝 i, ReservedAt f I P Q b X E V

theorem ReservedCover.compact (v : ReservedCover f I P Q b X E B)
    (c : ContinuousOn f I) (cp : IsCompact I) (k : IsCompact B) :
    ReservedAt f I P Q b X E B := by
  have avoid (Y : Set ℝ) (h : ∀ x ∈ visits f I (f b).2, x ∉ Y) :
      ReservedAt f I P Q b X E Y := by
    intro M F D e a G δ cg fr p
    exact ⟨Homeomorph.refl _,fun _ => (dist_self _).trans_lt p,
      Eject.refl e.thin _ _ _ (fun _ y => h _ (e.visits y)),fun _ _ => Eventually.of_forall fun _ => rfl⟩
  apply k.induction_on (p := ReservedAt f I P Q b X E)
  · exact avoid _ (fun _ _ => notMem_empty _)
  · intro A B sub h M F D m a G δ cg fr p
    obtain ⟨N,w,e,r⟩ := h m a cg fr p
    exact ⟨N,w,⟨e.approx,e.height,e.fixed,e.thin,fun i hi y =>
      ⟨fun z => (e.removes i hi y).1 (sub z),(e.removes i hi y).2⟩,e.keeps⟩,r⟩
  · intro A B g h M F D m a G δ cg fr p
    obtain ⟨N,w,e,r⟩ := g m a cg fr (half_pos p)
    have u := (m.restrict (empty_subset _)).trans (e.restrict (empty_subset _))
    have fg := free_follows fr e
    obtain ⟨L,w',e',r'⟩ := h u (a.trans r) cg fg (half_pos p)
    exact ⟨_,small_pair w w',e.trans e',r.trans r'⟩
  intro i h
  by_cases y : i ∈ visits f I (f b).2
  · obtain ⟨V,n,g⟩ := v i h y
    exact ⟨V,mem_nhdsWithin_of_mem_nhds n,g⟩
  exact ⟨_,mem_nhdsWithin_of_mem_nhds ((visits_compact cp c _).isClosed.isOpen_compl.mem_nhds y),
    avoid (visits f I (f b).2)ᶜ (fun _ m bad => bad m)⟩

theorem ReservedCover.start (v : ReservedCover f I P Q b {b} ∅ B)
    (h : Pieces f I P Q) (thin : ∀ u, Thin f I u)
    (cf : IsClosed F) (fr : Clear.Free f I F (f b).2) (k : IsCompact B) (pos : 0 < δ) :
    ∃ M, Stack.Small M δ ∧ Eject f I (adverse f P Q) F (f b).2 B M ∧ Still f I M b := by
  have r := Eject.refl (B:=∅) thin (adverse f P Q) ∅ (f b).2 (fun _ _ => notMem_empty _)
  obtain ⟨M,w,g,a⟩ := v.compact h.cont h.comp k
    r (fun _ _ => Eventually.of_forall fun _ => rfl) cf fr pos
  rw [union_empty] at g
  exact ⟨M,w,g,a b rfl⟩

end
end Tame.Level

namespace Tame.Clear
open Set Filter Topology Metric Flow Turn Stack Engulf
noncomputable section

open Chord Tame.Placed Support Level
variable {A b C e p L t R δ i j : ℝ} {D P Q : Set ℝ} {f : ℝ → Strip} {F : Set Strip}
  {J : Camera} {K : Knot} {M : Strip ≃ₜ Strip}
variable {B U₀ : Set ℝ} {u : Z} {U T : Set Z} {S : ℝ → ℝ → Prop}

theorem Reserve.available {s : ℝ} (r : Reserve f (Icc s t) B b (f b).2 U T) (z : IsClosed B)
    (mb : b ∈ Icc s t) (l : s < t) (c : ContinuousOn f (Icc s t))
    (j : InjOn f (Icc s t)) (q : ∀ x, Thin f (Icc s t) x)
    (e : Graph.Thin (bad f (Icc s t) (adverse f P Q)))
    (a : AwayUniform f (Icc s t) (adverse f P Q) b (f b).2) :
    ReservedAt f (Icc s t) P Q b {b} ∅ B := by
  obtain ⟨W,_,bv,o,k,_⟩ := Thin.windows (q _) c j isCompact_Icc ⟨mb,rfl⟩ z r.miss r.core
  exact reserve_one (a W bv o) l c j e r.side r.sparse z mb bv
    W Subset.rfl (by
      intro x mx bx
      have wx : x ∈ W := Classical.byContradiction fun n => (k x mx n).1 bx
      exact ((o x mx).mono fun _ h => h.mpr wx).and (r.edge x mx bx)) (by
      intro x mx
      by_cases wx : x ∈ W
      · exact .inl ((o x mx).mono fun _ h => h.mpr wx)
      exact .inr (.inl ((k x mx wx).2.mono fun _ h _ _ _ => h.2)))

def CanEject (f : ℝ → Strip) (I B : Set ℝ) (b : ℝ) (u : Z) :=
  IsClosed B ∧ ∃ U T, Reserve f I B b u U T

theorem eject_compact (h : OrdinaryData J K p L t R A b C f P Q F)
    (o : (f b).2.2 ≠ 0) (k : IsCompact B)
    (loc : ∀ i ∈ B, i ∈ visits f (Icc A C) (f b).2 →
      ∃ V ∈ 𝓝 i, CanEject f (Icc A C) V b (f b).2) (pos : 0 < δ) :
    ∃ M, Stack.Small M δ ∧ Eject f (Icc A C) (adverse f P Q) F (f b).2 B M ∧
      Still f (Icc A C) M b := by
  have mb := Ioo_subset_Icc_self h.frame.cut
  have fr : Free f (Icc A C) F (f b).2 := by
    intro i m l
    obtain rfl := h.frame.locked _ m.1 l
    exact h.apart o m.2
  refine ReservedCover.start ?_ h.frame.tk h.frame.thin h.frame.closed fr k pos
  intro i mi v
  obtain ⟨V,n,z,U,T,res⟩ := loc i mi v
  have sm := h.weak.small
  rw [← adverse_bad h.frame.tk] at sm
  exact ⟨V,n,res.available z mb (h.frame.cut.1.trans h.frame.cut.2)
    h.frame.tk.cont h.frame.tk.inj h.frame.thin sm
    (away_adverse h.frame.tk (split_disjoint h.frame.div) h.weak
      (fun _ m => split_stable h.frame.div m.1))⟩

end
end Tame.Clear

end
