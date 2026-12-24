module

public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Algebra.Order.Group
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.PL
open Filter Set Topology
noncomputable section
variable {X ι : Type*} [TopologicalSpace X] {F : ι → X → ℝ} {r : X → ℝ}

theorem lattice {K : Set X} (k : IsCompact K) (x₀ : X)
    (c : ∀ i, Continuous (F i)) (d : Continuous r)
    (upper : ∀ i j, ∃ l, ∀ x, F l x = max (F i x) (F j x))
    (lower : ∀ i j, ∃ l, ∀ x, F l x = min (F i x) (F j x))
    (hit : ∀ x y, ∃ i, F i x = r x ∧ F i y = r y) {ε : ℝ} (pos : 0 < ε) :
    ∃ i, ∀ x ∈ K, |F i x - r x| < ε := by
  have above (x : X) : ∃ i, F i x = r x ∧ ∀ y ∈ K, r y - ε < F i y := by
    refine k.induction_on
      (p := fun S => ∃ i, F i x = r x ∧ ∀ y ∈ S, r y - ε < F i y) ?_ ?_ ?_ ?_
    · obtain ⟨i,h,_⟩ := hit x x
      exact ⟨i,h,fun _ hy => hy.elim⟩
    · rintro _ _ s ⟨i,e,h⟩
      exact ⟨i,e,fun y hy => h y (s hy)⟩
    · rintro _ _ ⟨i,e,h⟩ ⟨j,f,g⟩
      obtain ⟨l,eq⟩ := upper i j
      refine ⟨l,by rw [eq,e,f,max_self],?_⟩
      rintro y (hy|hy)
      · rw [eq]
        exact (h y hy).trans_le (le_max_left _ _)
      rw [eq]
      exact (g y hy).trans_le (le_max_right _ _)
    · intro y _
      obtain ⟨i,e,f⟩ := hit x y
      refine ⟨{z | r z - ε < F i z},?_,i,e,fun _ hz => hz⟩
      apply mem_nhdsWithin_of_mem_nhds
      exact (isOpen_lt (d.sub continuous_const) (c i)).mem_nhds
        (show r y - ε < F i y by rw [f]; exact sub_lt_self _ pos)
  have both : ∃ i, (∀ y ∈ K, r y - ε < F i y) ∧ ∀ x ∈ K, F i x < r x + ε := by
    refine k.induction_on
      (p := fun S => ∃ i, (∀ y ∈ K, r y - ε < F i y) ∧ ∀ x ∈ S, F i x < r x + ε)
      ?_ ?_ ?_ ?_
    · obtain ⟨i,_,h⟩ := above x₀
      exact ⟨i,h,fun _ hx => hx.elim⟩
    · rintro _ _ s ⟨i,h,g⟩
      exact ⟨i,h,fun y hy => g y (s hy)⟩
    · rintro _ _ ⟨i,e,h⟩ ⟨j,f,g⟩
      obtain ⟨l,eq⟩ := lower i j
      refine ⟨l,fun y hy => ?_,?_⟩
      · rw [eq]
        exact lt_min (e y hy) (f y hy)
      rintro x (hx|hx)
      · rw [eq]
        exact (min_le_left _ _).trans_lt (h x hx)
      rw [eq]
      exact (min_le_right _ _).trans_lt (g x hx)
    · intro x _
      obtain ⟨i,e,h⟩ := above x
      refine ⟨{z | F i z < r z + ε},?_,i,h,fun _ hz => hz⟩
      apply mem_nhdsWithin_of_mem_nhds
      exact (isOpen_lt (c i) (d.add continuous_const)).mem_nhds
        (show F i x < r x + ε by rw [e]; exact lt_add_of_pos_right _ pos)
  obtain ⟨i,h,g⟩ := both
  refine ⟨i,fun x hx => abs_lt.mpr ⟨?_,?_⟩⟩
  · rw [lt_sub_iff_add_lt,add_comm,← sub_eq_add_neg]
    exact h x hx
  rw [sub_lt_iff_lt_add,add_comm]
  exact g x hx

end
end Tame.PL

end
