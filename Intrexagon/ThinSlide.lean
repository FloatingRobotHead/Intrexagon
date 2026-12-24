module

public import Intrexagon.SlideMotion
public import Mathlib.Topology.Separation.CompletelyRegular

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Flow
open Set Filter Topology Turn PL Stack
noncomputable section

def scaled (s : Strip → ℝ) (a : ℝ) := slideY (fun x => a * s x)

variable {s : Strip → ℝ} {x y : Strip} {a b : ℝ}

theorem two_scales (d : a ≠ b) (u : (scaled s a x).2 = (scaled s a y).2)
    (v : (scaled s b x).2 = (scaled s b y).2) : x.2 = y.2 := by
  obtain ⟨l,e⟩ := Prod.mk.inj u
  have h : x.2.2 + b * s x = y.2.2 + b * s y := (Prod.mk.inj v).2
  have z : (a-b)*(s x-s y) = 0 := by linear_combination e - h
  rw [sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left (sub_ne_zero.mpr d))] at h
  exact Prod.ext l (add_right_cancel h)

theorem choose_scale (s : Strip → ℝ) (k : ℝ → Strip) :
    ∃ a ∈ Ioc (0:ℝ) 1, ∀ L R, (∀ u, Thin k (Icc L R) u) →
      ∀ u, Thin (scaled s a ∘ k) (Icc L R) u := by
  let Bad (l r : ℚ) := {a : ℝ |
    (∃ u, ∀ i ∈ Icc (l:ℝ) (r:ℝ), (scaled s a (k i)).2 = u) ∧
    ¬ ∃ u, ∀ i ∈ Icc (l:ℝ) (r:ℝ), (k i).2 = u}
  have one (l r : ℚ) : (Bad l r).Subsingleton := by
    rintro a ⟨⟨u,f⟩,n⟩ b ⟨⟨v,g⟩,_⟩
    by_contra ne
    apply n
    by_cases h : (l:ℝ) ≤ r
    · have m := left_mem_Icc.mpr h
      exact ⟨(k l).2,fun i mi => two_scales ne ((f i mi).trans (f l m).symm)
        ((g i mi).trans (g l m).symm)⟩
    exact ⟨0,fun _ m => (h (m.1.trans m.2)).elim⟩
  have c : (⋃ l, ⋃ r, Bad l r).Countable :=
    countable_iUnion fun l => countable_iUnion fun r => (one l r).countable
  have out : ∃ a ∈ Ioc (0:ℝ) 1, a ∉ ⋃ l, ⋃ r, Bad l r := by
    by_contra! inside
    have d := c.isTotallyDisconnected _ inside isPreconnected_Ioc
    exact (by norm_num : (1/2:ℝ) ≠ 1) (d (by constructor <;> norm_num) (by constructor <;> norm_num))
  obtain ⟨a,m,good⟩ := out
  refine ⟨a,m,?_⟩
  intro L R old u i mi j mj ij _ _
  by_contra! fixed
  obtain ⟨l,il,lj⟩ := exists_rat_btwn ij
  obtain ⟨r,lr,rj⟩ := exists_rat_btwn lj
  apply good
  refine mem_iUnion.mpr ⟨l,mem_iUnion.mpr ⟨r,⟨u,fun w mw => fixed w (Icc_subset_Ioo il rj mw)⟩,?_⟩⟩
  rintro ⟨v,f⟩
  have sub : Icc (l:ℝ) (r:ℝ) ⊆ Icc L R := Icc_subset_Icc (mi.1.trans il.le) (rj.le.trans mj.2)
  have left := left_mem_Icc.mpr lr.le
  have right := right_mem_Icc.mpr lr.le
  obtain ⟨w,mw,miss⟩ := old v _ (sub left) _ (sub right) lr (f _ left) (f _ right)
  exact miss (f _ (Ioo_subset_Icc_self mw))

end
end Tame.Flow

end
