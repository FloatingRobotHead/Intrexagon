module

public import Intrexagon.Consequences.Arbitrary

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace IndependentIntrexagon.Hull
open Set Filter Topology

/-- Two separate excursions into one open half-space in a single period.
The middle contacts may coincide at a tangency, as may the outer contacts
after identifying the ends of a period. -/
def Excursions (g : ℝ → ℝ) : Prop :=
  ∃ a b c d : ℝ, a < b ∧ b ≤ c ∧ c < d ∧ d ≤ a+1 ∧
    g a = 0 ∧ g b = 0 ∧ g c = 0 ∧ g d = 0 ∧
    (∀ t ∈ Ioo a b, 0 < g t) ∧ (∀ t ∈ Ioo c d, 0 < g t)

private theorem isolate {g : ℝ → ℝ} (cg : Continuous g) {x y z : ℝ}
    (xy : x < y) (yz : y < z) (hx : g x ≤ 0) (hy : 0 < g y) (hz : g z ≤ 0) :
    ∃ a b, x ≤ a ∧ a < y ∧ y < b ∧ b ≤ z ∧ g a = 0 ∧ g b = 0 ∧
      ∀ t ∈ Ioo a b, 0 < g t := by
  have cl : IsClosed {t | g t = 0} := isClosed_eq cg continuous_const
  obtain ⟨l,hl,el⟩ := intermediate_value_Icc xy.le cg.continuousOn
    (show (0 : ℝ) ∈ Icc (g x) (g y) from ⟨hx,hy.le⟩)
  obtain ⟨r,hr,er⟩ := intermediate_value_Icc' yz.le cg.continuousOn
    (show (0 : ℝ) ∈ Icc (g z) (g y) from ⟨hz,hy.le⟩)
  obtain ⟨a,⟨⟨xa,ay⟩,ea⟩,last⟩ := (isCompact_Icc.inter_right cl).exists_isGreatest
    (show (Icc x y ∩ {t | g t = 0}).Nonempty from ⟨l,hl,el⟩)
  obtain ⟨b,⟨⟨yb,bz⟩,eb⟩,first⟩ := (isCompact_Icc.inter_right cl).exists_isLeast
    (show (Icc y z ∩ {t | g t = 0}).Nonempty from ⟨r,hr,er⟩)
  change g a = 0 at ea
  change g b = 0 at eb
  refine ⟨a,b,xa,ay.lt_of_ne (by rintro rfl; exact hy.ne' ea),
    yb.lt_of_ne (by rintro rfl; exact hy.ne' eb),bz,ea,eb,?_⟩
  rintro t ⟨at',tb⟩
  by_contra! bad
  rcases le_total t y with le|le
  · obtain ⟨s,⟨ts,sy⟩,eq⟩ := intermediate_value_Icc le cg.continuousOn
      (show (0 : ℝ) ∈ Icc (g t) (g y) from ⟨bad,hy.le⟩)
    exact (at'.trans_le ts).not_ge (last ⟨⟨xa.trans (at'.le.trans ts),sy⟩,eq⟩)
  obtain ⟨s,⟨ys,st⟩,eq⟩ := intermediate_value_Icc' le cg.continuousOn
    (show (0 : ℝ) ∈ Icc (g t) (g y) from ⟨bad,hy.le⟩)
  exact (st.trans_lt tb).not_ge (first ⟨⟨ys,st.trans (tb.le.trans bz)⟩,eq⟩)

private theorem two {g : ℝ → ℝ} (cg : Continuous g) (per : Function.Periodic g 1)
    {a b c d : ℝ} (ab : a < b) (bc : b < c) (cd : c < d) (da : d < a+1)
    (A : g a ≤ 0) (B : 0 < g b) (C : g c ≤ 0) (D : 0 < g d) : Excursions g := by
  obtain ⟨l,r,al,lb,br,rc,el,er,p⟩ := isolate cg ab bc A B C
  obtain ⟨u,v,cu,ud,dv,va,eu,ev,q⟩ := isolate cg cd da C D (by rwa [per a])
  exact ⟨l,r,u,v,lb.trans br,rc.trans cu,ud.trans dv,by linarith,el,er,eu,ev,p,q⟩

theorem actual_contacts {K : Knot} {H : Space →ₗ[ℝ] ℝ} {s : ℝ}
    (cuts : FourCuts K H s) :
    Excursions (fun t => H (K.curve t)-s) ∨ Excursions (fun t => s-H (K.curve t)) := by
  obtain ⟨a,b,c,d,ab,bc,cd,da,w⟩ := cuts
  have cg := (H.continuous_of_finiteDimensional.comp K.continuous).sub (continuous_const (y:=s))
  have ch : Continuous (fun t => s-H (K.curve t)) := (continuous_const (y:=s)).sub (H.continuous_of_finiteDimensional.comp K.continuous)
  have pg : Function.Periodic (fun t => H (K.curve t)-s) 1 := fun x => by simp only [K.periodic x]
  have ph : Function.Periodic (fun t => s-H (K.curve t)) 1 := fun x => by simp only [K.periodic x]
  have loop : a+1 < b+1 := by linarith
  rcases w with ⟨A,B,C,D⟩|⟨A,B,C,D⟩|⟨A,B,C,D⟩|⟨A,B,C,D⟩
  · exact Or.inl (two cg pg bc cd da loop B C D (by rwa [K.periodic a]))
  · right
    apply two ch ph ab bc cd da <;> linarith
  · right
    apply two ch ph bc cd da loop <;> (try rw [K.periodic a]) <;> linarith
  · exact Or.inl (two cg pg ab bc cd da A B C D)
end IndependentIntrexagon.Hull


end
