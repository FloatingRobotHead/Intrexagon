module
public import Pyramid
public import Mathlib.Analysis.Convex.Topology
public import Intrexagon.PolyInverse

@[expose] public section
namespace WeakSakuma
open Set Topology Function Filter
noncomputable section

open Tame.Poly
namespace Finite3
variable {f : Peak → R3}

theorem flat_image (h : Finite3 f) {S : Set Peak}
    (flat : FlatCover (Subtype.val '' S : Set R3) 2) : FlatCover (f '' S) 2 := by
  exact flat.select_affine (h.mono (subset_univ _))

private theorem pyramid_regular : closure (interior pyramid) = pyramid := by
  have cv : Convex ℝ pyramid := by
    rintro x ⟨hx,hx'⟩ y ⟨hy,hy'⟩ a b ha hb hab
    constructor
    · change ‖a • x.2 + b • y.2‖ ≤ a * x.1 + b * y.1
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul_of_nonneg ha,norm_smul_of_nonneg hb]
      exact add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
    change a * x.1 + b * y.1 ≤ 1
    exact (add_le_add (mul_le_of_le_one_right ha hx') (mul_le_of_le_one_right hb hy')).trans
      hab.le
  have ne : (interior pyramid).Nonempty := by
    let U : Set R3 := {p | ‖p.2‖ < p.1 ∧ p.1 < 1}
    have op : IsOpen U := (isOpen_lt continuous_snd.norm continuous_fst).inter
      (isOpen_lt continuous_fst continuous_const)
    have sub : U ⊆ pyramid := fun _ h => ⟨h.1.le,h.2.le⟩
    exact ⟨(1/2,0),interior_maximal sub op (by norm_num [U])⟩
  have cl : IsClosed pyramid := (isClosed_le continuous_snd.norm continuous_fst).inter
    (isClosed_le continuous_fst continuous_const)
  rw [cv.closure_interior_eq_closure_of_nonempty_interior ne,cl.closure_eq]

theorem flat_preimage (h : Finite3 f) (cf : Continuous f) (inj : Injective f)
    {S : Set Peak} (flat : FlatCover (f '' S) 2) :
    FlatCover (Subtype.val '' S : Set R3) 2 := by
  let g : R3 → R3 := extend Subtype.val f 0
  have eq (p : Peak) : g p.val = f p := Subtype.val_injective.extend_apply _ _ p
  have form := inverse_map (k := g) h (fun p _ => eq p)
  rw [image_univ,Subtype.range_val] at form
  have c : ContinuousOn g pyramid := by
    rw [continuousOn_iff_continuous_domRestrict,show pyramid.domRestrict g = f from funext eq]
    exact cf
  have i : InjOn g pyramid := by
    intro a ha b hb e
    exact congrArg Subtype.val (inj ((eq ⟨a,ha⟩).symm.trans (e.trans (eq ⟨b,hb⟩))))
  obtain ⟨A,fin,w⟩ := Tame.Poly.inverse form c i pyramid_regular.ge
  apply flat.select_affine
  exact ⟨A,fin,fun p _ => by simpa only [eq p,id_eq] using w p.val p.property⟩

end Finite3
end
end WeakSakuma
end
