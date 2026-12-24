module

public import Intrexagon.ZeroRoom

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Chord Placed Support Flow Turn Stack
noncomputable section

variable {p i j a b t A C L R : ℝ} {J : Camera} {K : Knot} {P Q T : Set ℝ} {s : Bool}
  {f : ℝ → Strip} {F : Set Strip}

theorem OrdinaryCut.signs (h : OrdinaryCut J K p A b C)
    (live : ∀ i ∈ Icc A C, front J K p i) (sub : T ⊆ Ico A b)
    (con : IsPreconnected T) (z : ∀ i ∈ T, ordinate J K p i = 0) :
    ∃ s, MissingSign J K p 0 s T (closure (Ioc b C)) := by
  have lb := live b ⟨h.ab.le,h.bc.le⟩
  have nz : level J K p 0 b ≠ 0 := fun e => h.away (lb.level_iff.mp e)
  have zero (i) (mi : i ∈ T) := (live _ (show i ∈ Icc A C from
    ⟨(sub mi).1,((sub mi).2.trans h.bc).le⟩)).level_iff.mpr (z i mi)
  have init : ∃ s, ∀ i ∈ T, Initial (orients s (level J K p 0)) i b := by
    rcases level_initial con zero (fun _ m => gap_before (continuous_signal (layer J 0) K p)
      (sub m).2 nz) with l|r
    · exact ⟨true,l⟩
    exact ⟨false,r⟩
  obtain ⟨s,w⟩ := init
  refine ⟨s,?_⟩
  intro i mi j mj g u
  have m : j ∈ Icc b C := closure_minimal Ioc_subset_Icc_self isClosed_Icc mj
  apply h.miss i (Ico_subset_Icc_self (sub mi)) j m
  apply g.act (z _ mi) (Or.inl rfl)
  have v := extend_initial (w i mi) m.1
  cases s with
  | true => exact Or.inl ⟨v,u⟩
  | false => exact Or.inr ⟨v,u⟩

theorem OrdinaryCut.flat_errors (h : OrdinaryCut J K p A b C)
    (live : ∀ i ∈ Icc A C, front J K p i) (one : UniformSide J K p s (Icc A C)) :
    FlatErrors J K p (Ico A b) (Ioc b C) := by
  intro j mj i mi g z
  by_contra nf
  have av : Far (orients s (level J K p 0)) j i :=
    uniform_available (one _ ⟨h.ab.le.trans mj.1.le,mj.2⟩) nf
  have nz : level J K p 0 b ≠ 0 :=
    fun e => h.away ((live b ⟨h.ab.le,h.bc.le⟩).level_iff.mp e)
  have init : Initial (orients s (level J K p 0)) i j := by
    refine ⟨⟨b,⟨mi.2,mj.1⟩,fun n => nz ((orients_zero _ _ _).mp n)⟩,?_⟩
    rintro u m ⟨x,xm,xn⟩
    exact ⟨x,xm,(uniform_value (one x ⟨mi.1.trans xm.1.le,
      xm.2.le.trans (m.2.trans mj.2)⟩)).lt_of_ne xn.symm⟩
  apply h.miss i (Ico_subset_Icc_self mi) j (Ioc_subset_Icc_self mj)
  apply g.act z (Or.inl rfl)
  cases s with
  | true => exact Or.inl ⟨init,av⟩
  | false => exact Or.inr ⟨init,av⟩

theorem OrdinaryCut.no_limit (h : OrdinaryCut J K p A b C)
    (r : Target J K p L t R) (v : Survey J K p t .plane)
    (la : L ≤ A) (cr : C ≤ R) (mi : i ∈ Ico A b) (y : ordinate J K p i = 0) :
    (i,j) ∉ closure (ordinaryErrors J K p (Ico A b) (Ioc b C)) := by
  intro z
  have mj := (ordinary_closure z).2
  have j0 : j ∈ Icc b C := closure_minimal Ioc_subset_Icc_self isClosed_Icc mj
  have ij := mi.2.trans_le j0.1
  have hi := r.live i ⟨la.trans mi.1,ij.le.trans (j0.2.trans cr)⟩
  have hj := r.live j ⟨la.trans (h.ab.le.trans j0.1),j0.2.trans cr⟩
  have near := mem_closure_iff_frequently.mp z
  have bond := bond_limit v.reg.v.faithful hi hj ij (r.small (la.trans mi.1) (j0.2.trans cr))
    (near.mono fun _ e => e.2.2.1)
  obtain ⟨s,w⟩ := h.signs (fun _ m => r.live _ (Icc_subset_Icc la cr m))
    (singleton_subset_iff.mpr mi) isPreconnected_singleton (by simpa using y)
  have miss : ¬ Full (level J K p 0) j i := by
    intro a
    apply w _ rfl _ mj bond
    cases s with
    | true => exact a.1
    | false => exact a.2
  obtain ⟨u,e,n⟩ := (near.and_eventually (pin_level hi hj miss)).exists
  exact e.2.2.2 (n e.2.2.1)

theorem OrdinaryCut.motion (h : OrdinaryCut J K p A b C)
    (r : Target J K p L t R) (v : Survey J K p t .plane)
    (la : L ≤ A) (cr : C ≤ R) (u : LowerBy (Chord.image J K p) f (Icc A C))
    (cf : IsClosed F)
    (away : ∀ i ∈ Ico A b, ∀ j ∈ Ioc b C, Bond J K p j i → f i ∉ F) :
    ClearsSigned J K p .plane f (Icc A C) (Ico A b) (Ioc b C) F := by
  let P := Ico A b
  let Q := Ioc b C
  let S := marked J K p .plane P Q
  let E := ordinaryErrors J K p P Q
  have live (i) (m : i ∈ Icc A C) := r.live _ (Icc_subset_Icc la cr m)
  have x := r.track v.reg.v
  have inc := Icc_subset_Icc la cr
  have tk : Pieces (Chord.image J K p) (Icc A C) P Q :=
    ⟨isCompact_Icc,x.cont.mono inc,x.inj.mono inc,
      fun _ m => ⟨m.1,(m.2.trans h.bc).le⟩,fun _ m => ⟨(h.ab.trans m.1).le,m.2⟩⟩
  have sep (i) (mi : i ∈ P) : i ∉ closure Q :=
    fun z => mi.2.not_ge (closure_minimal Ioc_subset_Icc_self isClosed_Icc z).1
  have out (i) (m : i ∈ S) : i ∉ closure Q ∧ f i ∉ F ∪ envelope f E := by
    obtain ⟨⟨mi,j,mj,lo,e⟩,sg⟩ := m
    have y := signed_plane sg
    refine ⟨sep _ mi,not_or.mpr ⟨away i mi j mj
      ⟨live _ (tk.last mj),live _ (tk.first mi),e.symm,lo⟩,?_⟩⟩
    apply (tk.lower u).avoid ordinary_sub (tk.first mi)
      ((congrArg Prod.snd (u.fixed (tk.first mi))).trans y)
    · exact fun _ => h.no_limit r v la cr mi y
    exact fun _ z => sep _ mi (ordinary_closure z).2
  have group : groupSigns (Chord.image J K p) (tests (Chord.image J K p) P Q) S := by
    intro T sub con
    have t0 : T ⊆ P := fun _ m => (sub m).1.1
    have y (i) (m : i ∈ T) := signed_plane (sub m).2
    have sg := sign_choice (h.signs live t0 con y)
    have l (i) (m : i ∈ T) := live _ (tk.first (t0 m))
    have q (j) (m : j ∈ closure Q) := live _ (closure_minimal tk.last isClosed_Icc m)
    exact (sg.safe l q).imp (fun g i mi => tk.safe (sep _ (t0 mi)) (g _ mi))
      (fun g i mi => tk.safe (sep _ (t0 mi)) (g _ mi))
  intro δ pos
  obtain ⟨M,g⟩ := tk.submotion (S := S) u
    ((cf.union (envelope_closed _ E)).union (still_closed δ .plane)) pos
    (fun _ m => tk.first m.1.1) (fun i mi => ⟨(out _ mi).1,not_or.mpr ⟨(out _ mi).2,
      still_off u (tk.first mi.1.1) pos mi.2⟩⟩) group
  have z : Cleared M f (Icc A C) P Q {y | Signed .plane y}
      ((F ∪ envelope f E) ∪ stillSet δ .plane) δ := by
    apply g.finish
    intro i mi j mj lt e y
    have a := Bond.of_lower u (tk.first mi) (tk.last mj)
      (live _ (tk.first mi)) (live _ (tk.last mj)) lt e
    change Signed .plane (f i).2.2 at y
    rw [u.fixed (tk.first mi)] at y
    exact ⟨⟨mi,j,mj,a.lt,a.same.symm⟩,y⟩
  refine ⟨M,{z with fixed := z.fixed.mono (fun _ e => Or.inl (Or.inl e))},?_,
    still_yields u (g.fixed.mono subset_union_right)⟩
  intro i mi j mj o n
  have y : ordinate J K p i ≠ 0 := fun z => n (Or.inl z)
  have pair : (i,j) ∈ closure E := subset_closure ⟨mi,mj,o,y⟩
  have fix (q) (a : q ∈ traceOf f E) (nz : q.2.2 ≠ 0) :
      (M : Strip → Strip) =ᶠ[𝓝 q] id :=
    (eventually_mem_set.mpr (envelope_mem a nz)).mono fun _ m => g.fixed (Or.inl (Or.inr m))
  exact ⟨fix _ (Or.inl ⟨(i,j),pair,rfl⟩) (by rw [u.fixed (tk.first mi)]; exact y),
    fix _ (Or.inr ⟨(i,j),pair,rfl⟩) (by rw [u.fixed (tk.last mj)]; exact o.on.trans_ne y)⟩

end
end Tame.Level

end
