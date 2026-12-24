module

public import Intrexagon.MatchRadius

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Matching
open Function hiding extend
open Set Topology Filter Metric WeakSakuma Banks Poly Subdivision
open Double (Sphere)
open scoped OnePoint
noncomputable section
variable {a u t r ε : ℝ} {e : Plane → R3} {g k : R3 → Sphere} {h j : Sphere → Sphere} {x y : R3}
open NormedSpace
variable {ρ : R3 → ℝ} {C : Set R3}

theorem shrink_zero (ρ) : shrink ρ 0 = 0 := smul_zero _

namespace Radius
variable (p : Radius ρ C r)
include p

omit p in
theorem shrink_eq (ρ) : shrink ρ = extend (fun y => ρ y • y) := by
  funext x
  rw [shrink,extend,smul_comm,dir,norm_smul_normalize]

theorem norm_le (x) : ‖shrink ρ x‖ ≤ ‖x‖ := by
  rw [shrink,norm_smul_of_nonneg (p.pos _).le]
  exact mul_le_of_le_one_left (norm_nonneg _) (p.le _)

theorem maps : MapsTo (shrink ρ) box box := by
  intro x m
  rw [box,mem_closedBall,dist_zero_right]
  exact (p.norm_le x).trans (by simpa using m)

theorem continuous : Continuous (shrink ρ) := by
  rw [shrink_eq]
  apply extend_cont (f := fun x => ρ x • x) (p.cont.smul continuous_id).continuousOn
  rw [← shrink_eq]
  exact p.norm_le

theorem direction (x) : dir (shrink ρ x) = dir x := normalize_smul_of_pos (p.pos _) _

theorem inj : Injective (shrink ρ) := by
  intro x y e
  have h := p.direction x
  rw [e,p.direction] at h
  rw [shrink,shrink,h] at e
  exact (smul_right_inj (p.pos _).ne').mp e

theorem model (q : Model g) : Model (g ∘ shrink ρ) :=
  model_comp q p.continuous.continuousOn p.inj.injOn p.maps

omit p in
theorem cube_eq (i : x ∈ cube) : shrink ρ x = ρ x • x := by rw [shrink,Cone.unit i]

omit p in
theorem rays (i : x ∈ cube) (j : 0 ≤ t) : shrink ρ (t • x) = (ρ x * t) • x := by
  rcases j.eq_or_lt with e|e
  · rw [← e,zero_smul,shrink_zero,mul_zero,zero_smul]
  rw [shrink,read_ray i e,smul_smul]

theorem thin (i : x ∈ box) : ‖(shrink ρ x).2‖ ≤ r := by
  obtain ⟨y,j,t,k,rfl⟩ := coordinates i
  rw [rays j k.1,Prod.smul_snd,norm_smul_of_nonneg (mul_nonneg (p.pos _).le k.1)]
  exact (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (p.pos _).le k.2)
    (norm_nonneg _)).trans (p.width _)

theorem axis_eq (t) : shrink ρ (ax t) = ax t := by
  rw [shrink_eq]
  apply Cone.axial
  · rw [(p.fixed _).mpr p.neg,one_smul]
  rw [(p.fixed _).mpr p.plus,one_smul]

theorem surface (q : Model g) (i : x ∈ cube) :
    g x ∈ (g ∘ shrink ρ) '' cube ↔ x ∈ C := by
  constructor
  · rintro ⟨y,j,h⟩
    have e := q.inj (p.maps (cube_box j)) (cube_box i) h
    rw [cube_eq j] at e
    obtain ⟨rfl,u⟩ := ray_eq j i (p.pos _) one_pos (e.trans (one_smul ℝ x).symm)
    exact (p.fixed _).mp u
  intro m
  exact ⟨x,i,by rw [comp_apply,cube_eq i,(p.fixed _).mpr m,one_smul]⟩

end Radius
end
end Tame.Matching

end
