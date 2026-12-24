module

public import Tame.Statement
public import Mathlib.Analysis.Convex.PathConnected

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box
open Set

theorem grid_path {lo H : ℝ} {ι : Type} [Fintype ι] (T : ι → (Bool → ℝ)) (hT : ∀ n i, T n i ∈ Icc lo H)
    (m : ι) :
    ∃ G : Time → Bool → ℝ, Continuous G ∧ (∀ u i, G u i ∈ Icc lo H) ∧
      (∀ n, ∃ t : Time, t.val ∈ Ioo (0:ℝ) 1 ∧ G t = T n) ∧ ∀ u, ∃ n i, G u i = T n i := by
  classical
  let Q : Set (Bool → ℝ) := {x | (∀ i, x i ∈ Icc lo H) ∧ ∃ n i, x i = T n i}
  have straight {x y : (Bool → ℝ)} (hx : ∀ i, x i ∈ Icc lo H) (hy : ∀ i, y i ∈ Icc lo H)
      (n : ι) (i : Bool) (ex : x i = T n i) (ey : y i = T n i) :
      range (Path.segment x y) ⊆ Q := by
    rw [Path.range_segment]
    rintro _ ⟨a,b,ha,hb,hab,rfl⟩
    refine ⟨fun j => convex_Icc lo H (hx j) (hy j) ha hb hab,n,i,?_⟩
    change a * x i + b * y i = T n i
    rw [ex,ey,← add_mul,hab,one_mul]
  have reach (n : ι) : ∃ q : Path (T m) (T n), range q ⊆ Q := by
    let c : (Bool → ℝ) := fun i => if i then T n true else T m false
    have hc : ∀ i, c i ∈ Icc lo H := by
      intro i
      cases i
      · exact hT m false
      · exact hT n true
    refine ⟨(Path.segment (T m) c).trans (Path.segment c (T n)),?_⟩
    rw [Path.trans_range]
    exact union_subset (straight (hT m) hc m false rfl rfl)
      (straight hc (hT n) n true rfl rfl)

  have mid : (1:ℝ)/2 ∈ Ioo 0 1 := ⟨half_pos one_pos,half_lt_self one_pos⟩
  let h : Time := ⟨_,Ioo_subset_Icc_self mid⟩
  have loop (s : Finset ι) : ∃ p : Path (T m) (T m), p h = T m ∧
      range p ⊆ Q ∧ ∀ n ∈ s, T n ∈ range p := by
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨Path.refl (T m),rfl,?_,by simp⟩
      rw [Path.refl_range]
      exact singleton_subset_iff.mpr ⟨hT m,m,false,rfl⟩
    | @insert a s _ ih =>
      obtain ⟨p,_,hp,visit⟩ := ih
      obtain ⟨q,hq⟩ := reach a
      refine ⟨p.trans (q.trans q.symm),?_,?_⟩
      · rw [← Path.extend_apply,Path.extend_trans_of_le_half _ _ (show h.val ≤ 1/2 from le_rfl)]
        change p.extend (2*(1/2)) = _
        rw [mul_one_div_cancel (by norm_num : (2:ℝ) ≠ 0),p.extend_one]
      rw [Path.trans_range,Path.trans_range,Path.symm_range]
      refine ⟨union_subset hp (union_subset hq hq),?_⟩
      intro n hn
      rcases Finset.mem_insert.mp hn with rfl | hn
      · exact Or.inr (Or.inl q.target_mem_range)
      · exact Or.inl (visit n hn)
  obtain ⟨p,center,hp,visit⟩ := loop Finset.univ
  refine ⟨p,p.continuous,fun u => (hp (mem_range_self u)).1,?_,
    fun u => (hp (mem_range_self u)).2⟩
  intro n
  by_cases e : T n = T m
  · exact ⟨h,mid,center.trans e.symm⟩
  obtain ⟨t,hit⟩ := visit n (Finset.mem_univ n)
  refine ⟨t,⟨lt_of_le_of_ne t.property.1 ?_,lt_of_le_of_ne t.property.2 ?_⟩,hit⟩
  · intro z
    obtain rfl : t = 0 := Subtype.ext z.symm
    exact e (hit.symm.trans p.source)
  intro z
  obtain rfl : t = 1 := Subtype.ext z
  exact e (hit.symm.trans p.target)

end Tame.Ray.Box

end
