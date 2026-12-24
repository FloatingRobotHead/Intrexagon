module

public import Intrexagon.DiskParallel

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Subdivision
open Set Function Topology Filter Metric WeakSakuma WeakSakuma.Radial Poly
open Double (Sphere)
open scoped OnePoint
noncomputable section
variable {F : Domain → R3} {x y : R3} {u v z : Plane} {s t : T} {a b r : ℝ}
open Tame.Cut Banks
variable {m : ℤ} {e h : Plane → R3} {k l : ℝ} {p : R3}

def twistMap (F : Domain → R3) (m : ℤ) (x : R3) :=
  angles F (azimuth x.2,modOne x.1 + m • azimuth x.2)

abbrev band (a b : ℝ) := Icc a b ×ˢ Poly.edge
abbrev wallBand (F : Domain → R3) (m : ℤ) (a b : ℝ) := twistMap F m '' band a b
abbrev wallLoop (F : Domain → R3) (m : ℤ) (a : ℝ) := (fun z => twistMap F m (a,z)) '' Poly.edge

theorem band_compact (a b) : IsCompact (band a b) :=
  isCompact_Icc.prod (isCompact_range rim_cont)
theorem band_conn (a b) : IsPreconnected (band a b) :=
  isPreconnected_Icc.prod (isPreconnected_range rim_cont)
theorem azimuth_rim (i : z ∈ Poly.edge) : rim (azimuth z) = z := by
  obtain ⟨s,rfl⟩ := i
  rw [azimuth_unit]

theorem twist_rim (F m k s) :
    twistMap F m (k,rim s) = F (s,rim (modOne k + m • s)) := by
  simp [twistMap,azimuth_unit,angles]

theorem twist_zero (F m s) :
    twistMap F m (0,rim s) = slope F m s := by rw [twist_rim,modOne_zero,zero_add]; rfl

theorem Lining.twist_eq (t : Lining F) (i : u ∈ Poly.edge) (j : v ∈ Poly.edge)
    (eq : twistMap F m (a,u) = twistMap F m (b,v)) :
    modOne a = modOne b ∧ u = v := by
  have w := t.param.injective eq
  have e : azimuth u = azimuth v := congrArg Prod.fst w
  have k : modOne a + m • azimuth u = modOne b + m • azimuth v := congrArg Prod.snd w
  rw [e] at k
  exact ⟨add_right_cancel k,(azimuth_rim i).symm.trans ((congrArg rim e).trans (azimuth_rim j))⟩

theorem Lining.twist_inj (t : Lining F) (b₀ : b < a+1) : InjOn (twistMap F m) (band a b) := by
  intro x i y j e
  obtain ⟨s,r⟩ := t.twist_eq i.2 j.2 e
  exact Prod.ext ((AddCircle.coe_eq_coe_iff_of_mem_Ico (p:=(1:ℝ))
    ⟨i.1.1,i.1.2.trans_lt b₀⟩ ⟨j.1.1,j.1.2.trans_lt b₀⟩).mp s) r

theorem Lining.twist_cont (t : Lining F) : ContinuousOn (twistMap F m) (band a b) := by
  have c : ContinuousOn (fun x => azimuth x.2) (band a b) :=
    azimuth_cont.comp continuous_snd.continuousOn (fun x i =>
      show 0 < ‖x.2‖ by rw [edge_iff.mp i.2]; exact one_pos)
  exact t.param.continuous.comp_continuousOn
    (c.prodMk ((modOne_cont.comp continuous_fst).continuousOn.add ((continuous_const_smul m).comp_continuousOn c)))

theorem real_azimuth : ∃ g, Form Poly.edge g ∧ ∀ z ∈ Poly.edge, modOne (g z) = azimuth z := by
  exact ⟨squareRead,squareRead_form _,fun x h =>
    rim_inj ((squareRead_rim (edge_iff.mp h)).trans (azimuth_rim h).symm)⟩

theorem Lining.twist_form (t : Lining F) : Form (band a b) (twistMap F m) := by
  obtain ⟨g,h,l⟩ := real_azimuth
  have z := Writes.ident (band a b) id
  have p : Form (band a b) (fun x => g x.2) := h.comp z.snd (fun x i => i.2)
  apply (t.pl.angle p (z.fst.add (p.mul (m:ℝ))) (band_compact _ _)).congr
  intro x i
  simp only [id_eq,modOne_add,modOne_zmul,l _ i.2,twistMap]

theorem twist_skin (F m x) : twistMap F m x ∈ F '' skin :=
  mem_image_of_mem F (show (azimuth x.2,rim (modOne x.1 + m • azimuth x.2)) ∈ skin from rim_norm _)

end
end Tame.Subdivision

end
