module

public import Intrexagon.MarkedGrid

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Engulf
open Set Filter Topology Metric Flow Turn Stack
noncomputable section

variable {p : Z} {r : ℝ}

theorem square_exterior (p : Z) (hr : 0 < r) : IsConnected (ball p r)ᶜ := by
  let a := p.1+r
  let b := p.2+r
  have da : r ≤ dist a p.1 := by simp [a,abs_of_pos hr]
  have db : r ≤ dist b p.2 := by simp [b,abs_of_pos hr]
  have v (s : ℝ) : IsConnected (range (fun z : ℝ => (s,z))) :=
    isConnected_range (continuous_const.prodMk continuous_id)
  have h (s : ℝ) : IsConnected (range (fun z : ℝ => (z,s))) :=
    isConnected_range (continuous_id.prodMk continuous_const)
  have sv (s : ℝ) (m : r ≤ dist s p.1) : range (fun z : ℝ => (s,z)) ⊆ (ball p r)ᶜ := by
    rintro _ ⟨z,rfl⟩
    rw [mem_compl_iff,mem_ball,Prod.dist_eq,not_lt]
    exact m.trans (le_max_left _ _)
  have sh (s : ℝ) (m : r ≤ dist s p.2) : range (fun z : ℝ => (z,s)) ⊆ (ball p r)ᶜ := by
    rintro _ ⟨z,rfl⟩
    rw [mem_compl_iff,mem_ball,Prod.dist_eq,not_lt]
    exact m.trans (le_max_right _ _)
  refine ⟨⟨(a,b),sv a da ⟨b,rfl⟩⟩,isPreconnected_of_forall (a,b) ?_⟩
  intro x hx
  rw [mem_compl_iff,mem_ball,Prod.dist_eq,not_lt,le_max_iff] at hx
  rcases hx with l|l
  · refine ⟨_,union_subset (sv x.1 l) (sh b db),Or.inr ⟨a,rfl⟩,Or.inl ⟨x.2,rfl⟩,?_⟩
    apply IsConnected.isPreconnected
    refine (v x.1).union ?_ (h b)
    exact ⟨(x.1,b),⟨b,rfl⟩,⟨x.1,rfl⟩⟩
  refine ⟨_,union_subset (sv a da) (sh x.2 l),Or.inl ⟨b,rfl⟩,Or.inr ⟨x.1,rfl⟩,?_⟩
  apply IsConnected.isPreconnected
  refine (v a).union ?_ (h x.2)
  exact ⟨(a,x.2),⟨x.2,rfl⟩,⟨a,rfl⟩⟩

theorem small_square {E : Set Z} (k : ∃ v ∈ E, v ≠ p) (hr : 0 < r) :
    ∃ d ∈ Ioo 0 r, (E ∩ (ball p d)ᶜ).Nonempty := by
  obtain ⟨v,m,n⟩ := k
  obtain ⟨d,pos,g⟩ := exists_between (lt_min hr (dist_pos.mpr n))
  exact ⟨d,⟨pos,(lt_min_iff.mp g).1⟩,v,m,fun q => (lt_min_iff.mp g).2.not_ge (mem_ball.mp q).le⟩

end
end Tame.Engulf

end
