module

public import Winding

@[expose] public section
namespace WeakSakuma
open Set Topology Function
noncomputable section
variable {X : Type*} [TopologicalSpace X] [T2Space X]

theorem disk_cases (x : StandardDisk) :
    (∃ s, diskBoundary s = x) ∨ ‖x.val‖ < 1 := by
  obtain ⟨⟨s,t⟩,rfl⟩ := diskPoint_surjective x
  by_cases e : t = 0
  · exact .inl ⟨s,by rw [e]; rfl⟩
  right
  rw [diskPoint_norm]
  exact sub_lt_self _ (t.property.1.lt_of_ne (fun h => e (Subtype.ext h.symm)))

end
end WeakSakuma
end
