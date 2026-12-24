module

public import Intrexagon.OrientationFlip
public import Intrexagon.SquareCylinder

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Orientation
open Set Function Topology Filter Metric WeakSakuma Poly Sides
open scoped OnePoint
noncomputable section
variable {x y z v : R3} {U V : Set R3} {A B : Piece} {f g : R3 → R3} {r t s : ℝ}
variable {S : Set R3} {φ ψ : R3 → ℝ} {h k : R3 → R3}
open Cut Square
variable {Z : Set R3} {d e : Plane → R3}

theorem cap_germ (r : ℝ) (p : |r| = 1)
    (a : ∀ z ∈ slab, f (r,z) = g (r,z)) :
    f =ᶠ[𝓝[cube] ((r,0):R3)] g := by
  apply eventually_nhdsWithin_iff.mpr
  have s : (0:ℝ) < r * r := by
    rcases (abs_eq one_pos.le).mp p with h|h <;> rw [h] <;> norm_num
  have c : Continuous (fun z : R3 => r * z.1) := continuous_const.mul continuous_fst
  filter_upwards [(c.tendsto (r,0)).eventually (lt_mem_nhds s),
    (continuous_snd.tendsto ((r,0):R3)).eventually (isOpen_ball.mem_nhds zero_inner)] with y i j m
  have b := cube_iff.mp m
  rw [Prod.norm_def,Real.norm_eq_abs] at b
  have h := ((max_choice |y.1| ‖y.2‖).resolve_right
    (fun e => (inner_iff.mp j).ne (e.symm.trans b))).symm.trans b
  have t : r = y.1 := by
    rcases (abs_eq one_pos.le).mp p with u|u <;>
      rcases (abs_eq one_pos.le).mp h with v|v <;>
      change 0 < r * y.1 at i <;> rw [u,v] at i ⊢ <;> norm_num at *
  exact (show (r,y.2) = y from Prod.ext t rfl) ▸ a _ (inner_slab j)

theorem ends (p : Capped S U d e) (q : Capped Z V d e)
    (j : ∀ x, Signed S φ x) (k : ∀ x, Signed Z ψ x)
    (u : φ =ᶠ[𝓝 (d 0)] ψ) (v : φ =ᶠ[𝓝 (e 0)] ψ) :
    ∃ (s : ℝ) (f g : R3 → R3), |s| = 1 ∧ Param f S ∧ Param g Z ∧
      (∀ z ∈ slab, f (1,z) = d z ∧ g (1,z) = d z) ∧
      (∀ z ∈ slab, f (-1,z) = e (mirror s z) ∧ g (-1,z) = e (mirror s z)) := by
  obtain ⟨s,f,a,b,h,l⟩ := capped_param p
  obtain ⟨t,g,c,i,o,r⟩ := capped_param q
  obtain ⟨α,αn,A⟩ := orientation b j
  obtain ⟨β,_,B⟩ := orientation i k
  have m := inner_slab zero_inner
  have n := top_mem m
  have top : f =ᶠ[𝓝[cube] ((1,0):R3)] g :=
    cap_germ _ abs_one fun z p => (h z p).trans (o z p).symm
  have t1 := Trace.unique n ((A _ n).congr n top (by rw [h _ m]; exact u)) (B _ n)
  have bot : ((-1,0):R3) ∈ cube := by rw [cube_iff,Prod.norm_mk]; norm_num
  have eq : t = s := by
    by_contra ne
    have y : t = -s := (abs_eq_abs.mp (c.trans a.symm)).resolve_left ne
    have R : f =ᶠ[𝓝[cube] ((-1,0):R3)] (g ∘ flip3) := by
      apply cap_germ _ (by norm_num)
      intro z m
      have p : (z.1,-z.2) ∈ slab := by
        change ‖(z.1,-z.2)‖ ≤ 1
        simpa only [Prod.norm_def,norm_neg] using (show ‖z‖ ≤ 1 from m)
      rw [l z m,comp_apply,flip_apply,r _ p,y]
      simp [mirror]
    have t2 := Trace.unique bot ((A _ bot).congr bot R (by rw [l _ m,mirror_zero]; exact v))
      ((B _ (by rwa [cube_iff,flip_norm,← cube_iff])).flip)
    exact αn (by linarith)
  subst t
  exact ⟨_,_,_,a,b,i,fun z p => ⟨h z p,o z p⟩,fun z p => ⟨l z p,r z p⟩⟩

end
end Tame.Orientation

end
