module

public import Intrexagon.TubeCarrier

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Sides
open Set Function Topology Filter Metric WeakSakuma
noncomputable section
variable {x y : R3} {A B C : Set R3} {g h : R3 → ℝ} {r : R3 → R3 → ℝ}

theorem merge_closed (c : IsClosed A) (d : IsClosed B)
    (m : ∀ x ∈ A, g =ᶠ[𝓝 x] r x) (n : ∀ x ∈ B, h =ᶠ[𝓝 x] r x) :
    ∃ f, ∀ x ∈ A ∪ B, f =ᶠ[𝓝 x] r x := by
  classical
  let E := {x | g =ᶠ[𝓝 x] h}
  have o : IsOpen E := isOpen_setOfPred_eventually_nhds
  have b : A ⊆ Bᶜ ∪ E := fun x i => or_iff_not_imp_left.mpr fun j =>
    (m x i).trans (n x (not_not.mp j)).symm
  obtain ⟨U,u,t,s⟩ := normal_exists_closure_subset c (d.isOpen_compl.union o) b
  let f y := if y ∈ U then g y else h y
  refine ⟨f,?_⟩
  rintro x (i|i)
  · refine EventuallyEq.trans ?_ (m x i)
    filter_upwards [u.mem_nhds (t i)] with y j
    exact ite_eq_left j
  refine EventuallyEq.trans ?_ (n x i)
  by_cases j : x ∈ closure U
  · have w : g =ᶠ[𝓝 x] h := (s j).resolve_left (fun z => z i)
    filter_upwards [w] with y l
    simp [f,l]
  filter_upwards [isClosed_closure.isOpen_compl.mem_nhds j] with y l
  exact ite_eq_right (fun a => l (subset_closure a))

theorem merge_compact (c : IsCompact C) (w : ∀ x ∈ C, ∀ᶠ y in 𝓝[C] x, r x =ᶠ[𝓝 y] r y) :
    ∃ f, ∀ x ∈ C, f =ᶠ[𝓝 x] r x := by
  suffices h : ∃ f, ∀ x ∈ closure C ∩ C, f =ᶠ[𝓝 x] r x from
    by rw [c.isClosed.closure_eq,inter_self] at h; exact h
  apply c.induction_on (p := fun A => ∃ f, ∀ x ∈ closure A ∩ C, f =ᶠ[𝓝 x] r x)
  · exact ⟨0,by simp⟩
  · rintro _ _ t ⟨g,h⟩
    exact ⟨g,fun x i => h _ ⟨closure_mono t i.1,i.2⟩⟩
  · rintro _ _ ⟨g,h⟩ ⟨u,v⟩
    rw [closure_union,union_inter_distrib_right]
    exact merge_closed (isClosed_closure.inter c.isClosed) (isClosed_closure.inter c.isClosed) h v
  intro x m
  obtain ⟨D,n,b⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (w x m)
  obtain ⟨δ,i,j⟩ := Metric.nhds_basis_closedBall.mem_iff.mp n
  refine ⟨_,mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds x i),r x,?_⟩
  rw [isClosed_closedBall.closure_eq]
  exact fun _ t => b ⟨j t.1,t.2⟩

end
end Tame.Sides

end
