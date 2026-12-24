module

public import Tame.LineFamily
public import Tame.SupportPlanes
public import ArcAxes

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box
open Set Topology Filter
noncomputable section

structure PlaneEquation (P : Set Space) where
  H : Space →ₗ[ℝ] ℝ
  d : ℝ
  n : Space
  normalized : H n = 1
  plane : P = {y | H y = d}

theorem plane_equation {K : Knot} (P : Support.planes K) :
    Nonempty (PlaneEquation P.val) := by
  obtain ⟨H,d,_,n,hp,hn,_⟩ := P.property
  exact ⟨⟨H.toLinearMap,d,n,hn,hp⟩⟩

namespace PlaneEquation
variable {P : Set Space} (A : PlaneEquation P)

theorem nonzero : A.H ≠ 0 := fun e => zero_ne_one (by simpa only [e,LinearMap.zero_apply] using A.normalized)

include A in
theorem closed : IsClosed P := by
  rw [A.plane]
  exact isClosed_eq A.H.continuous_of_finiteDimensional continuous_const

theorem diff {X Y : Space} (hx : X ∈ P) (hy : Y ∈ P) : A.H (Y-X) = 0 := by
  rw [A.plane] at hx hy
  rw [map_sub,show A.H X = A.d from hx,show A.H Y = A.d from hy,sub_self]

theorem lateral {X v : Space} (hx : X ∈ P) (hv : A.H v = 0) (nv : v ≠ 0) :
    ∃ F : Space →ₗ[ℝ] ℝ, F v = 0 ∧ (∃ C ∈ P, F (C-X) ≠ 0) ∧
      ∀ y, A.H y = 0 → F y = 0 → y ∈ Submodule.span ℝ {v} := by
  obtain ⟨_,F,_,fv,t,ht,_,ft⟩ := Arc.normal_axes A.nonzero nv hv
  have nt : F t ≠ 0 := ft.trans_ne one_ne_zero
  refine ⟨F.toLinearMap,fv,⟨t+X,?_,?_⟩,fun y => Arc.lateral_zero (X := F.toLinearMap)
    A.nonzero hv nv fv ht nt⟩
  · rw [A.plane] at hx ⊢
    exact (map_add A.H t X).trans (by rw [ht,zero_add]; exact hx)
  rw [add_sub_cancel_right]
  exact nt

end PlaneEquation

def Rear.WeakPlaneSide (K : Knot) (P : Set Space) (X : Space) (t : ℝ) : Prop :=
  ∃ F : Space →ₗ[ℝ] ℝ, F (K.curve t - X) = 0 ∧ (∃ C ∈ P, F (C-X) ≠ 0) ∧
    ∀ᶠ s in 𝓝 t, K.curve s ∈ P ∧ 0 ≤ F (K.curve s - X)

end
end Tame.Ray.Box

end
