module

public import Tame.Lift
public import ArcAxes

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Lift
open Model
noncomputable section

theorem frame_functional (g : Space →ᵃ[ℝ] ℝ) (A U W Z : Space) (p : ℝ) (q : Point) :
    frameMap (g A) (g U) (g W) (g Z) p (toSpace q) = g (frameMap A U W Z p (toSpace q)) := by
  have rel (x : Space) : g x - g A = g.linear (x-A) := (g.linear_apply_vsub x A).symm
  apply (sub_left_inj (a := g A)).mp
  conv_rhs => rw [rel, frameMap_relative]
  rw [frameMap_relative]
  simp only [map_add, map_smul, map_sub, rel]

theorem affine_kernel {p b d : ℝ} {v w : Point} (hb : b ≠ 0) (hd : d ≠ 0)
    (g : Space →ᵃ[ℝ] ℝ) :
    kernel (changed p b d v w) (fun r => g (modelSpaceVertex p v w r)) := by
  have eval (q : Point) : frame p (fun r => g (modelSpaceVertex p v w r)) q = g (toSpace q) := by
    let x := modelSpaceVertex p v w
    refine (frame_functional g (x 4) (x 1) (x 3) (x 2) p q).trans (congrArg g ?_)
    change frameMap (toSpace (0,0,1)) (toSpace (0,0,-1))
      (toSpace (1,-p,0)) (toSpace (1,1-p,0)) p (toSpace q) = _
    rw [frameMap_apply]
    apply PiLp.ext
    simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
    norm_num [toSpace,-mul_eq_zero]
    ring
  exact (kernel_iff_frame p b d hb hd v w _).mpr ⟨eval v,eval w⟩

theorem image_span {p b d : ℝ} {v w : Point} (hb : b ≠ 0) (hd : d ≠ 0)
    (sec : Sectors (changed p b d v w))
    (f : Space →ᵃ[ℝ] Space) {P : Fin 6 → Space}
    (proj : ∀ r, f (modelSpaceVertex p v w r) = P r)
    {i j : Fin 6} (hij : i < j) (A : Space) (M : Submodule ℝ Space)
    (four : ∀ k, k ≠ i → k ≠ j → P k - A ∈ M) :
    ∀ k, P k - A ∈ M := by
  intro k
  apply (Submodule.Quotient.mk_eq_zero M).mp
  change M.mkQ (P k - A) = 0
  apply (Module.forall_dual_apply_eq_zero_iff ℝ _).mp
  intro φ
  let L := φ.comp M.mkQ
  let g := L.toAffineMap.comp (f - AffineMap.const ℝ Space A)
  have eq (r) : g (modelSpaceVertex p v w r) = φ (M.mkQ (P r - A)) := by
    change φ (M.mkQ (f (modelSpaceVertex p v w r) - A)) = _
    rw [proj]
  rw [← eq]
  apply sec.kernel_pair (affine_kernel hb hd g) hij _ k
  intro r ri rj
  rw [eq]
  have hr : M.mkQ (P r - A) = 0 := (Submodule.Quotient.mk_eq_zero M).mpr (four r ri rj)
  rw [hr, map_zero]

theorem axis_of_failure {P : Fin 6 → Space} (inj : Function.Injective P)
    {H : Space →ₗ[ℝ] ℝ} {n : Space} (hn : H n = 1)
    {a : ℝ} (hp : ∀ i, H (P i) = a) {i j k : Fin 6} (ij : i ≠ j)
    (fail : ¬ Transverse P n i j k) :
    P k - P i ∈ Submodule.span ℝ {P j - P i} := by
  by_contra off
  apply fail
  refine Arc.span_with_normal (hn.trans_ne one_ne_zero) (by simp [hp]) (by simp [hp])
    (sub_ne_zero.mpr (inj.ne ij.symm)) off ?_ ?_ ?_ <;> exact Submodule.subset_span (by simp)

theorem exchange_transverse {p b d : ℝ} {v w : Point} (hb : b ≠ 0) (hd : d ≠ 0)
    (sec : Sectors (changed p b d v w))
    (f : Space →ᵃ[ℝ] Space) {P : Fin 6 → Space}
    (proj : ∀ r, f (modelSpaceVertex p v w r) = P r)
    (inj : Function.Injective P) {H : Space →ₗ[ℝ] ℝ} {n : Space} (hn : H n = 1)
    {a : ℝ} (hp : ∀ i, H (P i) = a) (someSpan : ∃ x y z, Transverse P n x y z)
    {i j k l : Fin 6} (ij : i ≠ j) (ik : i ≠ k) (il : i ≠ l) (jk : j ≠ k)
    (jl : j ≠ l) (kl : k ≠ l) (fail : ¬ Transverse P n i j k) :
    Transverse P n i j l := by
  by_contra fail'
  let M := Submodule.span ℝ {P j - P i, P k - P i, n}
  have mj : P j - P i ∈ M := Submodule.subset_span (by simp)
  have mk : P k - P i ∈ M := Submodule.subset_span (by simp)
  have mn : n ∈ M := Submodule.subset_span (by simp)
  have ml : P l - P i ∈ M :=
    (Submodule.span_singleton_le_iff_mem _ M).mpr mj (axis_of_failure inj hn hp ij fail')
  let S : Finset (Fin 6) := {i,j,k,l}
  have card : Sᶜ.card = 2 := by
    rw [Finset.card_compl, Fintype.card_fin]
    simp [S,ij,ik,il,jk,jl,kl]
  obtain ⟨r,s,rs,comp⟩ := Finset.card_eq_two.mp card
  have four (x : Fin 6) (xr : x ≠ r) (xs : x ≠ s) : P x - P i ∈ M := by
    have hx : x ∈ S := by
      by_contra h
      have he := Finset.mem_compl.mpr h
      rw [comp] at he
      simp [xr,xs] at he
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl|rfl|rfl|rfl
    · rw [sub_self]
      exact M.zero_mem
    · exact mj
    · exact mk
    · exact ml
  have all (x) : P x - P i ∈ M := by
    rcases rs.lt_or_gt with lt|gt
    · exact image_span hb hd sec f proj lt (P i) M four x
    · exact image_span hb hd sec f proj gt (P i) M (fun t ht hs => four t hs ht) x
  obtain ⟨x,y,z,span⟩ := someSpan
  have sub (u) : P u - P x ∈ M := by simpa using M.sub_mem (all u) (all x)
  apply fail
  apply top_unique
  unfold Transverse at span
  rw [← span]
  apply Submodule.span_le.mpr
  exact Set.insert_subset_iff.mpr ⟨sub y,Set.insert_subset_iff.mpr
    ⟨sub z,Set.singleton_subset_iff.mpr mn⟩⟩

end
end Tame.Lift

end
