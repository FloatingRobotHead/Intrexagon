module

public import Intrexagon.Retarget

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Support
open Set Filter Topology
noncomputable section

abbrev Line := ℝ × ℝ

def value (X L : ℝ → ℝ) (w : Line) (u : ℝ) := X u - w.1 * L u - w.2

def Varies (X L : ℝ → ℝ) (w : Line) (S : Set ℝ) (u : ℝ) :=
  (∃ᶠ y in 𝓝 u, y ∈ S ∧ value X L w y < 0) ∧
    (∃ᶠ y in 𝓝 u, y ∈ S ∧ 0 < value X L w y)

structure Touch (X L : ℝ → ℝ) (w : Line) (S : Set ℝ) (u : ℝ) : Prop where
  mem : u ∈ S
  eq : value X L w u = 0
  fixed : ¬ Varies X L w S u

def exceptional (X L : ℝ → ℝ) (S T : Set ℝ) : Set Line :=
  {w | ∃ u v, L u < L v ∧ Touch X L w S u ∧ Touch X L w T v}

abbrev Code := ℚ × ℚ × Bool
def window (S : Set ℝ) (k : Code) := S ∩ Ioo (k.1:ℝ) (k.2.1:ℝ)

def oneSide (r : Bool) (x : ℝ) : Prop := if r then 0 ≤ x else x ≤ 0

def Contact (X L : ℝ → ℝ) (w : Line) (S : Set ℝ) (k : Code) :=
  (∃ u ∈ window S k, value X L w u = 0) ∧
  ∀ i ∈ window S k, oneSide k.2.2 (value X L w i)

variable {X L : ℝ → ℝ} {w z : Line} {u v : ℝ} {S T : Set ℝ} {k l : Code}

private theorem bounds (h : Contact X L w S k) (g : Contact X L z S k) :
    ∃ i ∈ window S k, w.1 * L i + w.2 ≤ z.1 * L i + z.2 := by
  obtain ⟨⟨a,ak,aw⟩,s⟩ := h
  obtain ⟨⟨b,bk,bz⟩,t⟩ := g
  cases eq : k.2.2
  · have d := t a ak
    simp only [oneSide,eq,Bool.false_eq_true,↓reduceIte,value] at d
    unfold value at aw
    exact ⟨a,ak,by linarith only [aw,d]⟩
  · have d := s b bk
    simp only [oneSide,eq,↓reduceIte,value] at d
    unfold value at bz
    exact ⟨b,bk,by linarith only [bz,d]⟩

private theorem slope (sep : ∀ u ∈ window S k, ∀ v ∈ window T l, L u < L v)
    (a : Contact X L w S k) (b : Contact X L w T l)
    (c : Contact X L z S k) (d : Contact X L z T l) : w.1 ≤ z.1 := by
  obtain ⟨i,ik,lo⟩ := bounds c a
  obtain ⟨j,jl,hi⟩ := bounds b d
  by_contra! big
  linarith only [lo,hi,mul_pos (sub_pos.mpr big) (sub_pos.mpr (sep i ik j jl))]

private theorem unique :
    {w | (∀ u ∈ window S k, ∀ v ∈ window T l, L u < L v) ∧
      Contact X L w S k ∧ Contact X L w T l}.Subsingleton := by
  rintro w ⟨sep,a,b⟩ z ⟨_,c,d⟩
  have h := (slope sep a b c d).antisymm (slope sep c d a b)
  obtain ⟨i,_,ij⟩ := bounds a c
  obtain ⟨j,_,ji⟩ := bounds c a
  rw [h] at ij ji
  exact Prod.ext h (by linarith only [ij,ji])

private theorem Touch.code (h : Touch X L w S u) {W : Set ℝ} (hw : W ∈ 𝓝 u) :
    ∃ k, window S k ⊆ W ∧ Contact X L w S k := by
  have choice : ∃ r : Bool, ∀ᶠ y in 𝓝 u, y ∈ S → oneSide r (value X L w y) := by
    have bad := h.fixed
    unfold Varies at bad
    rcases not_and_or.mp bad with n|n
    · refine ⟨true,?_⟩
      filter_upwards [not_frequently.mp n] with y ny my
      exact le_of_not_gt fun lt => ny ⟨my,lt⟩
    · refine ⟨false,?_⟩
      filter_upwards [not_frequently.mp n] with y ny my
      exact le_of_not_gt fun lt => ny ⟨my,lt⟩
  obtain ⟨r,e⟩ := choice
  obtain ⟨a,b,⟨lo,hi⟩,inc⟩ := mem_nhds_iff_exists_Ioo_subset.mp (inter_mem hw e)
  obtain ⟨i,ai,iu⟩ := exists_rat_btwn lo
  obtain ⟨j,uj,jb⟩ := exists_rat_btwn hi
  refine ⟨(i,j,r),fun y hy => ?_,⟨u,⟨h.mem,iu,uj⟩,h.eq⟩,fun y hy => ?_⟩
  · exact (inc (show y ∈ Ioo a b from ⟨ai.trans hy.2.1,hy.2.2.trans jb⟩)).1
  · exact (inc (show y ∈ Ioo a b from ⟨ai.trans hy.2.1,hy.2.2.trans jb⟩)).2 hy.1

theorem exceptional_countable (X : ℝ → ℝ) (cL : Continuous L) (S T : Set ℝ) :
    (exceptional X L S T).Countable := by
  let R (k l : Code) := {w | (∀ u ∈ window S k, ∀ v ∈ window T l, L u < L v) ∧
    Contact X L w S k ∧ Contact X L w T l}
  have small : (⋃ k, ⋃ l, R k l).Countable :=
    countable_iUnion fun k => countable_iUnion fun l => unique.countable
  apply small.mono
  rintro w ⟨u,v,lt,h,g⟩
  obtain ⟨m,lo,hi⟩ := exists_between lt
  obtain ⟨k,ks,kc⟩ := h.code ((cL.tendsto _).eventually (gt_mem_nhds lo))
  obtain ⟨l,ls,lc⟩ := g.code ((cL.tendsto _).eventually (lt_mem_nhds hi))
  apply mem_iUnion₂.mpr
  exact ⟨k,l,fun i ik j jl => lt_trans (ks ik) (ls jl),kc,lc⟩

end
end Tame.Support

end
