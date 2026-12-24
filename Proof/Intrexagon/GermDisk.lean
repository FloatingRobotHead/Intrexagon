module

public import Intrexagon.GermSides

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Sides
open Set Function Topology Filter Metric WeakSakuma
noncomputable section
variable {x y : R3} {S A : Set R3} {g h : R3 → ℝ} {r : R3 → R3 → ℝ}
variable {d : Plane → R3} {u v : Plane → ℝ} {z : Plane}
open Classical
open Poly

theorem sign_along (c : Continuous d) (k : ∀ z, Nearby S (r (d z)) (d z))
    (t : ∀ z, Two S (d z)) : ∃ g : Plane → R3 → ℝ, (∀ z, Nearby S (g z) (d z)) ∧
      ∀ z, ∀ᶠ w in 𝓝 z, g z =ᶠ[𝓝 (d w)] g w := by
  obtain ⟨u,l⟩ := (choices_along c k t).global_sign
  unfold Knows at l
  choose g n b using l
  refine ⟨g,n,fun z => ?_⟩
  filter_upwards [b z,(c.tendsto z).eventually
    (Filter.Eventually.eventually_nhds (n z))] with w e m
  exact label_unique (k w) m (n w) (t w) (e.symm.trans (b w).eq_of_nhds)

theorem slab_retract :
    ∃ j : Plane → Plane, Continuous j ∧ (∀ z, j z ∈ slab) ∧ EqOn j id slab := by
  let f z := max 1 ‖(z:Plane)‖
  have c : Continuous f := continuous_const.max continuous_norm
  have p (z) : 0 < f z := lt_max_of_lt_left one_pos
  refine ⟨fun z => (f z)⁻¹ • z,(c.inv₀ fun z => (p z).ne').smul continuous_id,?_,?_⟩
  · intro z
    change ‖(f z)⁻¹ • z‖ ≤ 1
    rw [norm_smul_of_nonneg (inv_nonneg.mpr (p z).le),inv_mul_le_iff₀ (p z),mul_one]
    exact le_max_right _ _
  intro z h
  dsimp [f]
  rw [max_eq_left h,inv_one,one_smul]

theorem disk_signs (c : Fit d slab A) (k : ∀ x ∈ A, ∃ g, Nearby S g x)
    (t : ∀ x ∈ A, Two S x) : ∃ g, ∀ x ∈ A, Nearby S g x := by
  choose! r q using k
  obtain ⟨j,o,i,e⟩ := slab_retract
  have h : Continuous (d ∘ j) := c.cont.comp_continuous o i
  have m (w) : (d ∘ j) w ∈ A := c.maps (i w)
  obtain ⟨g,n,b⟩ := sign_along h (fun w => q _ (m w)) (fun w => t _ (m w))
  let v := invFunOn d slab
  have u (x) (i : x ∈ A) : (d ∘ j) (v x) = x := by
    rw [comp_apply,e ((c.inverse slab_compact).maps i),id_eq]
    exact c.right i
  have z : ∀ x ∈ A, ∀ᶠ y in 𝓝[A] x, (g ∘ v) x =ᶠ[𝓝 y] (g ∘ v) y := by
    intro x i
    filter_upwards [((c.inverse slab_compact).cont x i).eventually (b (v x)),self_mem_nhdsWithin]
      with y a l
    rw [u y l] at a
    exact a
  obtain ⟨f,w⟩ := merge_compact (c.compact slab_compact) z
  refine ⟨f,fun x i => ?_⟩
  have a := n (v x)
  rw [u x i] at a
  exact a.change (w x i).symm

open Tame.Cut Subdivision

theorem coherent_disk {e : Plane → R3} (p : Disk d) (q : Disk e) (j : panel e ⊆ face d) :
    ∃ g, ∀ x ∈ panel e, Nearby (panel d) g x := by
  apply disk_signs (Fit.inclusion q.cont q.inj)
  · intro x i
    obtain ⟨z,h,rfl⟩ := j i
    obtain ⟨_,_,_,l⟩ := local_disk p h
    exact ⟨_,l.nearby⟩
  intro x i
  obtain ⟨z,h,rfl⟩ := j i
  obtain ⟨_,_,_,l⟩ := local_disk p h
  exact l.two

end
end Tame.Sides

end
