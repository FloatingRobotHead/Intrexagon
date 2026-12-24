module

public import Obstruction
public import Support

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open Set Filter Topology
namespace Tame.Direct
lemma knotted {v : V6} (tr : TrefoilHexagon v) : Knotted v := by
  obtain ⟨m,K,_,_,_,k⟩ := tr.2
  refine ⟨tr.1, ?_⟩
  rintro ⟨G,hg⟩
  apply obstruction m
  refine ⟨(K 1).symm.trans G,?_⟩
  change (G ∘ (K 1).symm) '' _ = _
  change K 1 '' _ = _ at k
  rw [image_comp,← k,Homeomorph.image_symm,preimage_image_eq _ (K 1).injective,hg]

theorem pierced {v : V6} (tr : TrefoilHexagon v) : Pierced v := piercedK (knotted tr)

lemma noSplitK {v : V6} (tr : Knotted v) {H : Form} {s : ℝ} (ne : H ≠ 0)
    (a : H (v 0)-s ≤ 0) (b : H (v 1)-s ≤ 0) (c : H (v 2)-s ≤ 0)
    (d : 0 ≤ H (v 3)-s) (e : 0 ≤ H (v 4)-s) (f : 0 ≤ H (v 5)-s) : False := by
  obtain ⟨n,hn⟩ := surjective_of_ne_zero_of_finrank_eq_one (K:=ℝ) (by simp) ne 1
  let w : V6 := fun i => if i.val < 3 then 0 else n
  have lim : Tendsto (fun t : ℝ => v + t • w) (𝓝[>] 0) (𝓝 v) := by
    simpa using (show Continuous fun t : ℝ => v + t • w by fun_prop).continuousWithinAt (x:=0) (s:=Ioi 0) |>.tendsto
  obtain ⟨t,ht,h⟩ := (eventually_mem_nhdsWithin.and (lim.eventually tr.stable)).exists
  change 0 < t at ht
  rcases piercedK h with u|u <;> apply forbid (H:=H) (s:=s) _ _ _ _ _ u <;>
    norm_num [w,map_smul,hn] <;> linarith

lemma noSplit {v : V6} (tr : TrefoilHexagon v) {H : Form} {s : ℝ} (ne : H ≠ 0)
    (a : H (v 0)-s ≤ 0) (b : H (v 1)-s ≤ 0) (c : H (v 2)-s ≤ 0)
    (d : 0 ≤ H (v 3)-s) (e : 0 ≤ H (v 4)-s) (f : 0 ≤ H (v 5)-s) : False :=
  noSplitK (knotted tr) ne a b c d e f

lemma planeThrough (A B C D : Space) :
    ∃ H : Form, H ≠ 0 ∧ H B-H A=0 ∧ H C-H A=0 ∧ 0 ≤ H D-H A := by
  let S : Set Space := {B - A, C - A}
  have small : Submodule.span ℝ S < ⊤ :=
    span_lt_top_of_ncard_lt_finrank (by simp [S]) ((ncard_insert_le _ _).trans_lt (by simp [Space]))
  obtain ⟨H,ne,sub⟩ := (Submodule.span ℝ S).exists_le_ker_of_lt_top small
  have b : H (B) - H (A) = 0 := by rw [← map_sub]; exact sub (Submodule.subset_span (by simp [S]))
  have c : H (C) - H (A) = 0 := by rw [← map_sub]; exact sub (Submodule.subset_span (by simp [S]))
  rcases le_total 0 (H D-H A) with h|h
  · exact ⟨H,ne,b,c,h⟩
  exact ⟨-H,neg_ne_zero.mpr ne,by simp only [LinearMap.neg_apply]; grind⟩

lemma planeK {v : V6} (tr : Knotted v) :
    ∃ (F : Form) (s : ℝ), F (v 0)-s=0 ∧ F (v 1)-s=0 ∧ F (v 2)-s=0 ∧
      0 < F (v 3)-s ∧ F (v 4)-s < 0 ∧ 0 < F (v 5)-s := by
  obtain ⟨H,ne,b,c,h⟩ := planeThrough (v 0) (v 1) (v 2) (v 3)

  have ns (i : Fin 6) := noSplitK (tr.rotate i) (s:=H (v 0)) ne
  norm_num [Fin.forall_fin_succ] at ns
  exact ⟨H,H (v 0),by grind⟩

lemma plane {v : V6} (tr : TrefoilHexagon v) :
    ∃ (F : Form) (s : ℝ), F (v 0)-s=0 ∧ F (v 1)-s=0 ∧ F (v 2)-s=0 ∧
      0 < F (v 3)-s ∧ F (v 4)-s < 0 ∧ 0 < F (v 5)-s :=
  planeK (knotted tr)

end Tame.Direct

end
