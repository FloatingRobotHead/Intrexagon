module

public import SignSlot
public import MarkerBalance
public import MarkerSigns
public import ArmEndDef
public import MarkerEndpoint

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box
open Set Filter Topology Triangle
variable {K : Knot} {H : Space →ₗ[ℝ] ℝ} {d : ℝ} {J : Set Space} {rev : Bool}
    {p : Fin 5 → ℝ}

theorem exclude_paired {i j : Fin 5} {M : Space}
    (no : ¬ Minor.HasCertificate K) (ord : FiveOrder p)
    (ap : Approximable K H d M p i j) (m : ℝ) (loc : m ∈ uIoo (p 0) (p 2))
    (pos : d < H (K.curve m)) (pair : ∀ v : Fin 5 → ℝ, v i = p i → v j = p j →
      Paired (fun x => H (K.curve x)) d (v 0) (v 2) (v 3) (v 4)) : False := by
  obtain ⟨v,_,vi,vj,plane,_⟩ := ap univ univ_mem
  have pi := plane i
  have pj := plane j
  rw [vi] at pi
  rw [vj] at pj
  have bound := (arm_restriction no).both (s := fun _ => p) ord ap tendsto_const_nhds
    (Eventually.of_forall fun _ => pi) (Eventually.of_forall fun _ => pj)
    (Eventually.of_forall (f := atTop) (fun _ => pair)).frequently
  exact pos.not_ge (bound _ (Ioo_subset_Icc_self loc))

theorem axis_partner {j : Fin 6} (ij : 0 < j)
    (sj : ∃ᶠ x in 𝓝 (p (slot j)), 0 < Model.orient j * (H (K.curve x) - d)) :
    ∀ v : Fin 5 → ℝ, v (slot j) = p (slot j) →
      Partner true (fun x => H (K.curve x)) d (v 0) (v 2) (v 3) (v 4) := by
  intro v hv
  fin_cases j <;> simp at ij
  all_goals simp [slot, Model.orient, neg_sub, sub_pos] at sj hv
  all_goals rw [hv]
  · exact Or.inl sj
  · exact Or.inr (Or.inr (Or.inl sj))
  · exact Or.inr (Or.inl sj)
  · exact Or.inl sj
  · exact Or.inr (Or.inr (Or.inr sj))

end Tame.Ray.Box

end
