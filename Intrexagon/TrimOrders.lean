module

public import Intrexagon.FinishZero

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Chord Placed Support Flow Turn Stack
noncomputable section

variable {p i j a b d t A C L R δ : ℝ} {J : Camera} {K : Knot} {m : Mode} {P Q D : Set ℝ}
  {g : ℝ → Strip} {F : Set Strip}

theorem TerminalB.off_orders (B : TerminalB J K p m D b d)
    (r : Target J K p L t R) (v : Survey J K p t m)
    (la : L ≤ A) (ab : A ≤ b) (dc : d ≤ C) (cr : C ≤ R)
    (before : Icc A b ⊆ D)
    (after : ∀ i ∈ Ioc b C, ordinate J K p i ≠ 0 → Ioc b i ⊆ D) :
    OffOrders J K p m (Icc A C) (Ioc b C) (Ico A b) := by
  intro line g lower F cf zero out
  subst m
  let P := trimmed J K p (Ioc b C)
  let Q := trimmed J K p (Ico A b)
  have subP : P ⊆ Icc A C := fun _ w => ⟨ab.trans w.1.1.le,w.1.2⟩
  have subQ : Q ⊆ Icc A C := fun _ w => ⟨w.1.1,w.1.2.le.trans (B.lt.le.trans dc)⟩
  have x := r.track v.reg.v
  have sub := Icc_subset_Icc la cr
  have tk : Pieces (Chord.image J K p) (Icc A C) P Q :=
    ⟨isCompact_Icc,x.cont.mono sub,x.inj.mono sub,subP,subQ⟩
  have cut : ClosingEdge g P Q b F := by
    intro i mi
    have z : i ∈ Icc b C :=
      closure_minimal (show P ⊆ Icc b C from fun _ u => Ioc_subset_Icc_self u.1) isClosed_Icc mi
    rcases z.1.eq_or_lt with e|bi
    · exact Or.inr (Or.inl e.symm)
    by_cases y : ordinate J K p i = 0
    · have ii := lower.fixed (show i ∈ Icc A C from ⟨ab.trans bi.le,z.2⟩)
      refine Or.inr (Or.inr ⟨zero _ ((congrArg Prod.snd ii).trans y),?_⟩)
      intro j mj eq
      rw [ii,lower.fixed (subQ mj)] at eq
      exact mj.2 ((congrArg Prod.snd eq.symm).trans y)
    exact Or.inl ⟨⟨bi,z.2⟩,y⟩
  have ok (j) (mj : j ∈ closure Q) : j ∈ D ∧ j ∈ Icc L b := by
    have z : j ∈ Icc A b :=
      closure_minimal (show Q ⊆ Icc A b from fun _ u => Ico_subset_Icc_self u.1) isClosed_Icc mj
    exact ⟨before z,la.trans z.1,z.2⟩
  have on (i) (mi : i ∈ P) : i ∈ D ∧ i ∈ Ioc b R :=
    ⟨after i mi.1 mi.2 ⟨mi.1.1,le_rfl⟩,mi.1.1,mi.1.2.trans cr⟩
  have out' : ∀ i ∈ marked J K p .straight P Q, g i ∉ F := by
    rintro i ⟨⟨mi,j,mj,l,e⟩,sg⟩
    exact (out i mi j mj ⟨r.live _ (sub (subQ mj)),r.live _ (sub (subP mi)),e.symm,l⟩ sg).1
  intro δ pos
  obtain ⟨M,h⟩ := B.signed_motion r v (la.trans ab) (dc.trans cr) ok (fun _ w => w.1.2)
    on cut (fun i mi _ e => after _ mi.1 mi.2 ⟨B.lt.trans_le e.1,e.2⟩) tk lower cf pos out'
    (fun i mi j mj sg a => (out j mj i mi a sg).2)
  exact ⟨M,h,fun _ _ _ _ _ n => (n (Or.inr rfl)).elim,fun e => by cases e⟩

theorem TerminalF.off_orders (B : TerminalF J K p m (Icc A C) a b)
    (r : Target J K p L t R) (v : Survey J K p t m)
    (la : L ≤ A) (aa : A ≤ a) (bc : b ≤ C) (cr : C ≤ R) :
    OffOrders J K p m (Icc A C) (Ico A b) (Ioc b C) := by
  intro line g lower F cf zero out
  subst m
  have z := B.back_interval
  have a1 := back_order.antitone aa
  have off := z.off_orders r.back v.back (back_order.antitone cr) (back_order.antitone bc) a1
    (back_order.antitone la)
    (Icc_subset_Icc_right (z.lt.le.trans a1))
    (fun _ m _ _ n => ⟨(back_order.antitone bc).trans n.1.le,n.2.trans m.2⟩)
  apply ClearsSigned.turn (off rfl _ (lower_turn lower) F cf zero (out.turn ?_ ?_))
  · exact fun i h => ⟨back_order.mapsTo_Ico h.1,(back_ordinate J K p i).trans_ne h.2⟩
  · exact fun i h => ⟨back_order.mapsTo_Ioc h.1,(back_ordinate J K p i).trans_ne h.2⟩
  · exact fun _ h => ⟨reverse_ioc h.1,by simpa only [ordinate,reverse_proj] using h.2⟩
  exact fun _ h => ⟨reverse_ico h.1,by simpa only [ordinate,reverse_proj] using h.2⟩

end
end Tame.Level

end
