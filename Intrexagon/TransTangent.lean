module

public import Intrexagon.PolyBall

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Transverse
open Set Function Topology Filter Metric WeakSakuma Poly
noncomputable section

abbrev Piece := R3 →ᵃ[ℝ] R3
abbrev Sub := Submodule ℝ R3
abbrev Code := Piece × Set Piece

def level (a : Piece) : R3 →ₗ[ℝ] ℝ := (LinearMap.fst ℝ ℝ Plane).comp a.linear

def locus (k : Code) := {x : R3 | ∀ b ∈ k.2, b x = k.1 x ∧ (b x).1 = 0}

def tangent (k : Code) : Sub where
  carrier := {v | ∀ b ∈ k.2, b.linear v = k.1.linear v ∧ level b v = 0}
  add_mem' := by
    intro v w a b f l
    rw [map_add,map_add,map_add,(a f l).1,(a f l).2,(b f l).1,(b f l).2,zero_add]
    exact ⟨rfl,rfl⟩
  zero_mem' := by intro f l; simp
  smul_mem' := by
    intro r v a f l
    rw [map_smul,map_smul,map_smul,(a f l).1,(a f l).2,smul_zero]
    exact ⟨rfl,rfl⟩

variable {x y z v : R3} {k : Code} {a : Piece} {E : R3 ≃ₜ R3} {S : Set R3}

theorem affine_sub (a : Piece) (x y : R3) : a.linear (x-y) = a x - a y := by
  rw [map_sub,show a x = a.linear x + a 0 from congrFun a.decomp _,
    show a y = a.linear y + a 0 from congrFun a.decomp _,add_sub_add_right_eq_sub]

theorem difference (h : x ∈ locus k) (p : y ∈ locus k) : x-y ∈ tangent k := by
  intro b t
  change b.linear (x-y) = k.1.linear (x-y) ∧ (b.linear (x-y)).1 = 0
  rw [affine_sub,affine_sub,Prod.fst_sub,(h b t).2,(p b t).2,(h b t).1,(p b t).1,sub_zero]
  exact ⟨rfl,rfl⟩

theorem level_dim (h : Injective a) : Module.finrank ℝ (LinearMap.ker (level a)) ≤ 2 := by
  have s := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp
    (a.linear_injective_iff.mpr h)
  obtain ⟨v,r⟩ := s (1,0)
  have i : LinearMap.ker (level a) < ⊤ := by
    refine lt_top_iff_ne_top.mpr fun e => ?_
    have l : v ∈ LinearMap.ker (level a) := by rw [e]; exact Submodule.mem_top
    have t : (a.linear v).1 = 0 := l
    rw [r] at t
    exact one_ne_zero t
  have := Submodule.finrank_lt_finrank_of_lt i
  have d : Module.finrank ℝ (⊤ : Sub) = 3 := by rw [finrank_top]; norm_num [R3]
  omega

theorem tangent_le (m : a ∈ k.2) : tangent k ≤ LinearMap.ker (level a) :=
  fun _ h => (h a m).2

structure Fits (S : Set R3) (x : R3) (k : Code) (E : R3 ≃ₜ R3) : Prop where
  pl : PL.Both E
  flat : Sides.LocalPlane S E x
  here : x ∈ locus k
  base : k.1 ∈ k.2
  fin : k.2.Finite
  nice : ∀ a ∈ k.2, Injective a
  near : ∀ᶠ y in 𝓝 x, ∃ b ∈ k.2, E y = b y

theorem Fits.planar (p : Fits S x k E) (d : 2 ≤ Module.finrank ℝ (tangent k)) :
    ∃ L : R3 →ₗ[ℝ] ℝ, tangent k = LinearMap.ker L ∧ ∀ᶠ y in 𝓝 x, y ∈ S ↔ L (y-x) = 0 := by
  have e (b) (m : b ∈ k.2) : tangent k = LinearMap.ker (level b) :=
    Submodule.eq_of_le_of_finrank_le (tangent_le m) ((level_dim (p.nice _ m)).trans d)
  refine ⟨level k.1,e _ p.base,?_⟩
  filter_upwards [p.flat,p.near] with y t w
  obtain ⟨b,m,r⟩ := w
  rw [t,r,← LinearMap.mem_ker,← e _ p.base,e _ m,LinearMap.mem_ker]
  change (b y).1 = 0 ↔ (b.linear (y-x)).1 = 0
  rw [affine_sub,Prod.fst_sub,(p.here b m).2,sub_zero]

theorem Fits.along (p : Fits S x k E) :
    ∃ V ∈ 𝓝 x, ∀ y ∈ V, ∀ z ∈ V, y-z ∈ tangent k → E y - E z = k.1.linear (y-z) := by
  obtain ⟨r,b,t⟩ := Metric.mem_nhds_iff.mp p.near
  refine ⟨_,ball_mem_nhds x b,fun y h z m l => ?_⟩
  let F (w : R3) := E w - k.1.linear (w-z)
  have c : Continuous F := E.continuous.sub
    (k.1.linear.continuous_of_finiteDimensional.comp (continuous_id.sub continuous_const))
  have g : F '' segment ℝ z y ⊆ (fun a : Piece => a z) '' k.2 := by
    rintro _ ⟨u,q,rfl⟩
    obtain ⟨a,j,e⟩ := t ((convex_ball x r).segment_subset m h q)
    have v : u-z ∈ tangent k := by
      rw [segment_eq_image'] at q
      obtain ⟨s,_,rfl⟩ := q
      rw [add_sub_cancel_left]
      exact (tangent k).smul_mem s l
    exact ⟨a,j,by unfold F; rw [e,← (v a j).1,affine_sub,sub_sub_cancel]⟩
  have w : F y = F z := finite_connected ((convex_segment z y).isPreconnected.image _ c.continuousOn)
    ((p.fin.image _).subset g) (mem_image_of_mem _ (right_mem_segment _ _ _))
      (mem_image_of_mem _ (left_mem_segment _ _ _))
  unfold F at w
  rw [sub_self,map_zero,sub_zero] at w
  rw [← w,sub_sub_cancel]

end
end Tame.Transverse

end
