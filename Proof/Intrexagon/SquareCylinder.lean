module

public import Intrexagon.SquareNest

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Square
open Set Function Topology Metric Filter WeakSakuma Poly
noncomputable section
variable {x y z p : Plane} {a b c r k : ℝ} {F : Plane ≃ₜ Plane} {f : Plane → ℝ}
open Tame.Cut
variable {S : Set R3} {d e v : Plane → R3}

def topFace (x : Plane) : R3 := (1,x)
def rest (x : Plane) : R3 := (1 - 2 * height x,annDir x)

theorem top_disk : Disk topFace :=
  ⟨(continuous_const.prodMk continuous_id).continuousOn,
    fun _ _ _ _ h => congrArg Prod.snd h,(Writes.const _ _ _).prod (Writes.ident _ _)⟩

theorem rest_disk : Disk rest := by
  have h : ContinuousOn height slab := by unfold height; fun_prop
  have c := Writes.const slab id (1:ℝ)
  have a := Writes.ident slab id
  have t : Form slab height := c.mn ((c.sub a.norm2).mul 2)
  refine ⟨(continuousOn_const.sub (continuousOn_const.mul h)).prodMk annDir_cont.continuousOn,?_,
    (c.sub (t.mul 2)).prod (dir_form a)⟩
  intro x _ y _ e
  have j : 1-2*height x = 1-2*height y := congrArg Prod.fst e
  exact height_unique (mul_left_cancel₀ two_ne_zero (sub_right_injective j)) (congrArg Prod.snd e)

theorem rest_half (m : x ∈ slab) : rest (half x) = (-1,x) := by
  have h : ‖half x‖ ≤ 1/2 := half_in m
  have b : height (half x) = 1 := height_one.mpr h
  rw [rest,b,ann_small h,double_half]
  norm_num

theorem cylinder : Divide cube topFace rest := by
  have p : Pair topFace rest := by
    refine ⟨top_disk,rest_disk,?_,?_⟩
    · intro x m
      simp [topFace,rest,height_zero m,annDir_one (edge_iff.mp m)]
    apply disjoint_left.mpr
    rintro _ ⟨x,a,rfl⟩ ⟨y,b,j⟩
    have t : 1-2*height y = 1 := congrArg Prod.fst j
    exact (sub_lt_self _ (mul_pos zero_lt_two (height_pos b))).ne t
  have r : panel topFace ∪ panel rest ⊆ cube := by
    refine union_subset (image_subset_iff.mpr (fun _ h => top_mem h)) ?_
    rintro _ ⟨x,h,rfl⟩
    rcases le_or_gt ‖x‖ (1/2) with m|m
    · have a := half_mem h (by norm_num : |(-1:ℝ)| = 1)
      have e : height x = 1 := height_one.mpr m
      rwa [show rest x = halfShell (-1) x by rw [rest,halfShell,e]; norm_num]
    rw [cube_iff,rest,Prod.norm_mk,annDir_norm m.le h,Real.norm_eq_abs,max_eq_right]
    exact abs_le.mpr ⟨le_sub_comm.mpr (by
      rw [sub_neg_eq_add,one_add_one_eq_two]
      exact mul_le_of_le_one_right zero_le_two (min_le_left _ _)),
      sub_le_self _ (mul_nonneg zero_le_two (height_nonneg h))⟩
  exact ⟨p,(p.round.eq cube_round r).symm⟩

theorem capped_param {W : Set R3} (p : Capped S W d e) :
    ∃ (s : ℝ) (F : R3 → R3), |s| = 1 ∧ Param F S ∧
      (∀ z ∈ slab, F (1,z) = d z) ∧ (∀ z ∈ slab, F (-1,z) = e (mirror s z)) := by
  obtain ⟨v,q,_⟩ := p.cut
  have n : panel e ⊆ face v :=
    fun _ m => q.symm.out (p.swap.sub m) (disjoint_right.mp p.sep m)
  obtain ⟨s,f,h,r,z⟩ := nest q p.right n
  obtain ⟨F,a,b⟩ := cylinder.toPair.map_on r.toPair
  obtain ⟨c,t,i,m⟩ := cylinder.toPair.transport r.toPair a b
  rw [← cylinder.union] at c t i m
  rw [← r.union] at m
  exact ⟨s,F,h,⟨c,i,t,m⟩,a,fun x k => by rw [← rest_half k,b _ (half_in' k),z _ k]⟩

end
end Tame.Square

end
