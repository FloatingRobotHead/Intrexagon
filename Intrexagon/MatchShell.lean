module

public import Intrexagon.MatchShrink

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Matching
open Function hiding extend
open Set Topology Filter Metric WeakSakuma Banks Poly Subdivision
open Double (Sphere)
open scoped OnePoint
noncomputable section
variable {a b u v t l r : ℝ} {B : Set Sphere} {M : Set R3} {d e f : Plane → R3}
  {w g k : R3 → Sphere} {h j : Sphere → Sphere} {x y : R3} {z : Plane}
open NormedSpace
variable {ρ : R3 → ℝ} {C : Set R3} {s : ℝ}

def rate (ρ : R3 → ℝ) (x : R3) (t : ℝ) := 1-t*(1-ρ x)
def run (ρ : R3 → ℝ) (p : R3 × ℝ) := rate ρ p.1 p.2 • p.1
abbrev trace (ρ : R3 → ℝ) (g : R3 → Sphere) := (g ∘ run ρ) '' (cube ×ˢ times)

theorem run_first (ρ x) : run ρ (x,0) = x := by simp [run,rate]
theorem run_last (i : x ∈ cube) : run ρ (x,1) = shrink ρ x := by
  simp [run,rate,Radius.cube_eq i]

theorem rate_eq (x : R3) : rate ρ x t = rate ρ x s ↔ t = s ∨ ρ x = 1 := by
  rw [rate,rate,sub_right_inj]
  constructor
  · intro h
    exact or_iff_not_imp_right.mpr fun n => mul_right_cancel₀ (sub_ne_zero.mpr (Ne.symm n)) h
  rintro (rfl|h) <;> simp_all

namespace Radius
variable (p : Radius ρ C r)
include p

theorem rate_bounds (x) (i : t ∈ times) : rate ρ x t ∈ Icc (ρ x) 1 := by
  unfold rate
  constructor <;> nlinarith [i.1,i.2,p.le x]

theorem run_maps : MapsTo (run ρ) (cube ×ˢ times) box := by
  rintro ⟨x,t⟩ ⟨a,b⟩
  exact ray_in a ⟨(p.pos _).le.trans (p.rate_bounds x b).1,(p.rate_bounds x b).2⟩

theorem between (q : Model g) :
    ∃ f, Between (g '' cube) ((g ∘ shrink ρ) '' cube) (trace ρ g) f := by
  have c : Continuous (run ρ) := by have h := p.cont; unfold run rate; fun_prop
  apply Between.param (p:=g ∘ run ρ) (B:=cube) (M:=fun x => ρ x = 1)
    cube_compact (q.cont.comp c.continuousOn p.run_maps)
    (image_congr fun x _ => congrArg g (run_first ρ x))
    (image_congr fun x i => congrArg g (run_last i)) rfl
  intro x m y n s i t j
  have a : 0 < rate ρ x s := (p.pos _).trans_le (p.rate_bounds x i).1
  have b : 0 < rate ρ y t := (p.pos _).trans_le (p.rate_bounds y j).1
  rw [comp_apply,comp_apply,q.inj.eq_iff (p.run_maps ⟨m,i⟩) (p.run_maps ⟨n,j⟩)]
  constructor
  · intro e
    obtain ⟨rfl,k⟩ := ray_eq m n a b e
    exact ⟨rfl,(rate_eq x).mp k⟩
  rintro ⟨rfl,d⟩
  exact congrArg (fun r : ℝ => r • x) ((rate_eq x).mpr d)

theorem inside_ray (m : x ∈ cube) (n : t ∈ times) (i : t ≤ ρ x) :
    t • x ∈ shrink ρ '' box := by
  have a : t/ρ x ∈ times := ⟨div_nonneg n.1 (p.pos _).le,(div_le_one (p.pos _)).mpr i⟩
  exact ⟨_,ray_in m a,by rw [rays m a.1,mul_div_cancel₀ _ (p.pos _).ne']⟩

omit p in
theorem swept_ray (m : x ∈ cube) (n : t ∈ times) (i : ρ x ≤ t) :
    t • x ∈ run ρ '' (cube ×ˢ times) := by
  have a : Continuous (rate ρ x) := by unfold rate; fun_prop
  have b : t ∈ Icc (rate ρ x 1) (rate ρ x 0) := by simpa [rate] using And.intro i n.2
  obtain ⟨s,u,h⟩ := intermediate_value_Icc' zero_le_one a.continuousOn b
  exact ⟨(x,s),⟨m,u⟩,by rw [run]; exact congrArg (fun r : ℝ => r • x) h⟩

theorem cover (g : R3 → Sphere) :
    trace ρ g ∪ (g ∘ shrink ρ) '' box = g '' box := by
  rw [trace,image_comp,image_comp,← image_union]
  apply congrArg (image g)
  refine Subset.antisymm (union_subset p.run_maps.image_subset p.maps.image_subset) ?_
  intro y i
  obtain ⟨x,m,t,n,rfl⟩ := coordinates i
  exact (le_total (ρ x) t).imp (swept_ray m n) (p.inside_ray m n)

theorem meet (q : Model g) :
    trace ρ g ∩ (g ∘ shrink ρ) '' box = (g ∘ shrink ρ) '' cube := by
  obtain ⟨f,l⟩ := p.between q
  refine Subset.antisymm ?_ (subset_inter l.right (image_mono cube_box))
  rintro _ ⟨⟨⟨x,s⟩,⟨m,n⟩,rfl⟩,y,v,h⟩
  obtain ⟨z,a,t,b,rfl⟩ := coordinates v
  have e := q.inj (p.maps v) (p.run_maps (show (x,s) ∈ cube ×ˢ times from ⟨m,n⟩)) h
  rw [rays a b.1,run] at e
  have u : 0 < rate ρ x s := (p.pos _).trans_le (p.rate_bounds x n).1
  have r := congrArg norm e
  change ‖(ρ z*t) • z‖ = ‖rate ρ x s • x‖ at r
  rw [ray a (mul_nonneg (p.pos _).le b.1),ray m u.le] at r
  have j := (ray_eq a m (r.symm ▸ u) u e).1
  subst z
  have w := le_antisymm (r.symm.trans_le (mul_le_of_le_one_right (p.pos x).le b.2))
    (p.rate_bounds x n).1
  exact ⟨x,m,by simp [run,w,cube_eq m]⟩

end Radius
end
end Tame.Matching

end
