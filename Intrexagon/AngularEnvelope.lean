module

public import Intrexagon.AngularStrict
public import Intrexagon.AngularTangent

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Angle
open Set Filter Topology Placed Chord Support
noncomputable section

variable {J : Camera} {K : Knot} {p t a b c d i j k x y z u v w r : ℝ} {I D : Set ℝ}
  {A B T : Pt} {C : Set Pt}
open Graph
variable {g : ℝ → ℝ} {τ σ m : ℝ}

theorem convex_dense (c : Continuous g) (v : Convex ℝ I) (d : Dense D)
    (h : ∀ x ∈ D, x ∈ I → ∃ m : ℝ, ∀ y ∈ I, g x + m*(y-x) ≤ g y) :
    ConvexOn ℝ I g := by
  apply convexOn_of_slope_mono_adjacent v
  intro x y z hx hz xy yz
  have a : Continuous (fun u => (g u-g x)*(z-u)) := by fun_prop
  have b : Continuous (fun u => (g z-g u)*(u-x)) := by fun_prop
  rw [div_le_div_iff₀ (sub_pos.mpr xy) (sub_pos.mpr yz)]
  apply le_of_tendsto_of_tendsto_of_frequently (a.tendsto y) (b.tendsto y)
  refine ((mem_closure_iff_frequently.mp (d y)).and_eventually
    (eventually_mem_set.mpr (Ioo_mem_nhds xy yz))).mono ?_
  rintro u ⟨w,l,r⟩
  obtain ⟨m,t⟩ := h u w (v.ordConnected.out hx hz ⟨l.le,r.le⟩)
  linarith only [mul_le_mul_of_nonneg_right (t x hx) (sub_nonneg.mpr r.le),
    mul_le_mul_of_nonneg_right (t z hz) (sub_nonneg.mpr l.le)]

theorem strict_support (v : StrictConvexOn ℝ I g)
    (a : x ∈ I) (b : y ∈ I) (n : x ≠ y) (h : ∀ z ∈ I, g x+m*(z-x) ≤ g z) :
    g x + m*(y-x) < g y := by
  have q := v.2 a b n (show (0:ℝ)<1/2 by norm_num) (show (0:ℝ)<1/2 by norm_num) (by norm_num)
  have e := h _ (v.1 a b (show (0:ℝ)≤1/2 by norm_num) (show (0:ℝ)≤1/2 by norm_num) (by norm_num))
  simp only [smul_eq_mul] at q e
  linarith only [q,e]

def Touch (J : Camera) (K : Knot) (t : ℝ) (g : ℝ → ℝ) (σ x : ℝ) :=
  ∀ A τ, Approaching J K t A τ → σ*τ*(A.2-g x - deriv g x*(A.1-x)) ≤ 0

theorem LimitTest.touches (h : LimitTest J K t p t j D σ) (l : Lens J K t p D g)
    (z : SameAngle J K t p j) :
    ∀ᶠ x in 𝓝 (proj J K t p).1, Refined J K t g x → Touch J K t g σ x := by
  obtain ⟨m,_,S,u,T,v,e⟩ := h
  filter_upwards [l.viewers _ e,l.mates j (Or.inr z) (interior T)
    (isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr v))] with x ⟨q,⟨d,c⟩,_,eq⟩ ⟨i,w,n,f⟩ a B τ ap
  exact a.tangent d eq n f u (mem_interior_iff_mem_nhds.mp w) c ap

theorem Touch.support (h : Touch (look J a b) K t g σ x)
    (d : C ⊆ closure (C ∩ {z | Approach J K t z})) (u : (y,g y) ∈ shear a b '' C) :
    σ*g x + (σ*deriv g x)*(y-x) ≤ σ*g y := by
  obtain ⟨B,m,e⟩ := u
  let S := {A : Pt | σ*g x + (σ*deriv g x)*((shear a b A).1-x) ≤ σ*(shear a b A).2}
  have closed : IsClosed S := by
    apply isClosed_le <;> have := cont_shear a b <;> fun_prop
  have t : C ∩ {z | Approach J K t z} ⊆ S := by
    rintro A ⟨_,v⟩
    have f := (show Approach J K t A from v).negative
    have f' : Approaching (look J a b) K t (shear a b A) (-1) :=
      f.mono fun i k => ⟨k.1,k.2.1,by rw [proj_look,k.2.2]⟩
    have r := h _ _ f'
    change σ*g x + (σ*deriv g x)*((shear a b A).1-x) ≤ σ*(shear a b A).2
    linarith only [r]
  simpa only [S,mem_ofPred_eq,e] using closure_minimal t closed (d m)

end
end Tame.Angle

end
