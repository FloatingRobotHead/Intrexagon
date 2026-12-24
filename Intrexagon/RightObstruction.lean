module

public import Intrexagon.ReadyMiddle

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear

variable {J : Camera} {K : Knot} {p t a b d i j k x y z L l r R : ℝ} {m : Mode}
  {f g : ℝ → Strip} {u v : Z}
variable {s : Bool} {h : ℝ → ℝ} {w : ℝ}
variable {α : Bool} {duty : ℝ → Option Bool}
variable {θ : Bool}

structure TurnPlan (J : Camera) (K : Knot) (p k L a l t r R : ℝ)
    (α θ flag : Bool) (d : ℝ → Option Bool) : Prop where
  different : proj J K p l ≠ proj J K p r
  labels : Labels J K p k L l t r R α d
  tail : ∀ᶠ x in 𝓝 r, x < r → d x = some θ
  first : RightSafe J K p k l t r R α d (!θ)
  quiet : ¬ Facing (orients (!θ) (level J K p k)) (Ioo l r) r
  full : flag = false → Full (level J K p k) a r
  whole : flag = true → WingPlan J K p k l r (Ioc r R) (!θ)

theorem other_missing (z : h r = 0) (n : r ∉ bothSet h) (u : Plus (orients s h) r) :
    ¬ Plus (orients (!s) h) r := by
  intro w
  cases s
  · exact n ⟨z,w,(plus_neg _ _).mp u⟩
  exact n ⟨z,u,(plus_neg _ _).mp w⟩

variable (q : AtRight J K p m k L a l t r R)
include q

theorem AtRight.limited (diff : proj J K p l ≠ proj J K p r)
    (full : Full (level J K p k) a r) (v : Labels J K p k L l t r R α duty)
    (no : ¬ RightSafe J K p k l t r R α duty θ) :
    ∃ d, TurnPlan J K p k L a l t r R α θ false d := by
  unfold RightSafe at no
  push Not at no
  obtain ⟨i,mi,e,u,g⟩ := no
  obtain ⟨b,z⟩ := g (fun j mj h => q.full_rule full (v.seen mi e u) _ mi _ mj h e)
  have n := other_missing (q.active.bond.high.level_iff.mpr q.eq) (q.no_both v mi b u z) z.plus
  obtain ⟨d,v',tail,_⟩ := q.change v mi (left_mem_Icc.mpr q.frame.right.le) b e u z.plus
  refine ⟨d,diff,v',tail,?_,fun f => n f.plus,fun _ => full,by simp⟩
  intro i mi e w
  exact ⟨fun j mj h => q.full_rule full (v'.seen mi e w) _ mi _ mj h e,fun _ f => n f.plus⟩

theorem AtRight.broad (diff : proj J K p l ≠ proj J K p r)
    (v : Labels J K p k L l t r R α duty)
    (av : Access J K p k (!θ) a r) (n : ¬ Plus (orients (!θ) (level J K p k)) r)
    (flat : ∀ b, ¬ Facing (orients b (level J K p k)) (Ioo l r) r)
    (rule : OpenRule J K p k (Ioo l r) (Ioc r R) (!θ))
    (wing : WingPlan J K p k l r (Ioc r R) (!θ))
    (no : ¬ RightSafe J K p k l t r R α duty θ) :
    ∃ d, TurnPlan J K p k L a l t r R α θ true d := by
  unfold RightSafe at no
  push Not at no
  obtain ⟨i,mi,e,u,g⟩ := no
  have dep : ∃ y ∈ Icc r R, Bond J K p y i ∧ Plus (orients θ (level J K p k)) y := by
    by_cases good : ∀ j ∈ Ioc r R, Bond J K p j i → ¬ Access J K p k θ j i
    · obtain ⟨b,z⟩ := g good
      exact ⟨r,left_mem_Icc.mpr q.frame.right.le,b,z.plus⟩
    push Not at good
    obtain ⟨y,my,b,z⟩ := good
    have w := q.before_hit v mi (Ioc_subset_Icc_self my) b e u z
    exact ⟨y,Ioc_subset_Icc_self my,b,q.last_departure mi my b e w av z⟩
  obtain ⟨y,my,b,z⟩ := dep
  obtain ⟨d,v',tail,_⟩ := q.change v mi my b e u z
  exact ⟨d,diff,v',tail,fun _ x y _ => ⟨fun _ a b => rule _ x _ a b y,
    fun _ h => n h.plus⟩,flat _,by simp,fun _ => wing⟩

theorem AtRight.reduction :
    MiddleLevel J K p m L l r R k ∨
      ∃ α θ flag d, TurnPlan J K p k L a l t r R α θ flag d := by
  by_cases eq : proj J K p l = proj J K p r
  · exact .inl (q.common eq)
  obtain ⟨α,u⟩ := q.guide q.dist
  obtain ⟨d,h⟩ := q.labels
  have v : Labels J K p k L l t r R α d := ⟨u,h⟩
  by_cases z : ∀ s, RightSafe J K p k l t r R α d s
  · exact .inl (q.direct v z)
  push Not at z
  obtain ⟨θ,no⟩ := z
  by_cases full : Full (level J K p k) a r
  · exact .inr ⟨α,θ,false,q.limited eq full v no⟩
  obtain ⟨s,av,n,f,g,b⟩ := q.nonfull full
  have diff : s ≠ θ := by
    rintro rfl
    exact no fun _ x y _ => ⟨fun _ a b => g _ x _ a b y,fun _ e => n e.plus⟩
  have e : s = (!θ) := by revert diff; cases s <;> cases θ <;> decide
  subst s
  exact .inr ⟨α,θ,true,q.broad eq v av n f g b no⟩

end
end Tame.Level

end
