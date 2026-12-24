module

public import Intrexagon.SquareGerm

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Square
open Set Function Topology Metric Filter WeakSakuma Poly
noncomputable section
variable {x y z p : Plane} {a b c r k : ℝ} {g : Plane → ℝ}

def mirror (s : ℝ) (z : Plane) : Plane := (z.1,s*z.2)

theorem mirror_eq {s} (h : |s| = 1) (z : Plane) : mirror s (mirror s z) = z := by
  rcases (abs_eq one_pos.le).mp h with rfl|rfl <;> simp [mirror]

@[simp] theorem mirror_zero (s : ℝ) : mirror s 0 = 0 := by simp [mirror]

theorem mirror_norm {s} (h : |s| = 1) (z : Plane) : ‖mirror s z‖ = ‖z‖ := by
  simp [mirror,Prod.norm_def,Real.norm_eq_abs,h]

theorem mirror_smul (s t : ℝ) (z : Plane) : mirror s (t • z) = t • mirror s z :=
  Prod.ext rfl (by simp [mirror,mul_left_comm])

theorem mirror_cont (s : ℝ) : Continuous (mirror s) := by unfold mirror; fun_prop
theorem decomposition (L : Plane →ₗ[ℝ] Plane) (z : Plane) :
    L z = z.1 • L (1,0) + z.2 • L (0,1) := by
  rw [← map_smul,← map_smul,← map_add]
  congr 1
  simp

theorem pivot (z : Plane) (n : z ≠ 0) :
    ∃ c d, (shear d (raise c z)).1 = 1 := by
  have v : ∃ c, z.2+c*z.1 ≠ 0 := by
    by_cases a : z.2 = 0
    · refine ⟨1,?_⟩
      simp only [a,one_mul,zero_add]
      exact fun t => n (Prod.ext t a)
    exact ⟨0,by simpa using a⟩
  obtain ⟨c,h⟩ := v
  exact ⟨c,(1-z.1)/(z.2+c*z.1),by simp only [shear,raise,div_mul_cancel₀ _ h]; ring⟩

theorem triangular (B : Plane → Plane) (i : Injective B)
    (h : ∀ z : Plane, B z = z.1 • B (1,0) + z.2 • B (0,1)) (p : (B (1,0)).1 = 1) :
    ∃ s, |s| = 1 ∧ Germ 0 (fun z => B (mirror s z)) := by
  let c := (B (1,0)).2
  let b := (B (0,1)).1
  let d := (B (0,1)).2
  have v (z : Plane) : B z = (z.1+b*z.2,c*z.1+d*z.2) := by
    refine (h z).trans (Prod.ext ?_ ?_) <;> simp [c,b,d,p,mul_comm]
  have n : d-c*b ≠ 0 := by
    intro t
    have u : B (-b,1) = B 0 := by rw [v,v 0]; simp; linarith
    exact one_ne_zero (congrArg Prod.snd (i u))
  obtain ⟨s,r,k⟩ : ∃ s : ℝ, |s| = 1 ∧ 0 < (d-c*b)*s := by
    rcases lt_or_gt_of_ne n with j|j
    · exact ⟨-1,by norm_num,by linarith⟩
    exact ⟨1,abs_one,by linarith⟩
  have m := (scale_ok k).zero (shear_ok (b*s)) (by simp [shear])
  refine ⟨s,r,((raise_ok c).zero m (by simp [shear])).congr fun z => ?_⟩
  rw [v]
  apply Prod.ext <;> simp only [comp_apply,raise,shear,mirror] <;> ring

theorem linear (L : Plane →ₗ[ℝ] Plane) (i : Injective L) :
    ∃ s, |s| = 1 ∧ Germ 0 (fun z => L (mirror s z)) := by
  obtain ⟨c,d,p⟩ := pivot (L (1,0)) (by
    rw [← L.map_zero]
    exact i.ne (by simp))
  let B := fun z => shear d (raise c (L z))
  have r (z) : raise (-c) (shear (-d) (B z)) = L z := by
    apply Prod.ext <;> simp only [B,shear,raise] <;> ring
  have u : Injective B :=
    fun x y h => i ((r x).symm.trans ((congrArg (raise (-c) ∘ shear (-d)) h).trans (r y)))
  have v (z : Plane) : B z = z.1 • B (1,0) + z.2 • B (0,1) := by
    unfold B
    rw [decomposition L z]
    apply Prod.ext <;> simp [raise,shear] <;> ring
  obtain ⟨s,h,m⟩ := triangular B u v p
  have b0 : B (mirror s 0) = 0 := by simp [B,raise,shear]
  have g := (raise_ok (-c)).zero (shear_ok (-d)) (by simp [shear])
  exact ⟨s,h,(g.zero m b0).congr fun z => r _⟩

theorem affine (L : Plane →ₗ[ℝ] Plane) (i : Injective L) (m : p ∈ Poly.inner) :
    ∃ s, |s| = 1 ∧ Germ 0 (fun z => p + L (mirror s z)) := by
  obtain ⟨s,h,g⟩ := linear L i
  have t : L (mirror s 0) = 0 := by simp
  exact ⟨s,h,Germ.comp (u := fun z => L (mirror s z)) (v := fun x => p+x)
    (by rw [t]; exact move m) g⟩

end
end Tame.Square

end
