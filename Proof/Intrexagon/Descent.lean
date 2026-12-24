module

public import Intrexagon.SetRoof
public import Intrexagon.HorizontalLip

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Flow
open Set Filter Topology PL Turn Stack
noncomputable section

def OrderedAt (A B : Set Strip) (u : Z) :=
  ∀ a ∈ A, ∀ b ∈ B, a.2 = u → b.2 = u → a.1 ≤ b.1

structure Speed (A B : Set Strip) (u : Z) where
  v : Z → ℝ
  M : ℝ
  pos : 0 < M
  cont : Continuous v
  nn : ∀ p, 0 ≤ v p
  bd : ∀ p, v p ≤ M
  zero : v u = 0
  good : ∀ a ∈ A, ∀ b ∈ B, a.2 = b.2 → a.2 ≠ u → a.1 - b.1 < v a.2

variable {A B : Set Strip} {u : Z}

theorem speed_exists (ca : IsCompact A) (cb : IsCompact B)
    (h : OrderedAt A B u) : Nonempty (Speed A B u) := by
  let D := (A ×ˢ B) ∩ {w : Strip × Strip | w.1.2 = w.2.2}
  let f (w : Strip × Strip) : Strip := (w.1.1-w.2.1,w.1.2)
  let S := insert ((0:ℝ),u) (f '' D)
  have cd : IsCompact D := (ca.prod cb).inter_right
    (isClosed_eq continuous_fst.snd continuous_snd.snd)
  have cf : Continuous f := (continuous_fst.fst.sub continuous_snd.fst).prodMk continuous_fst.snd
  have cs : IsCompact S := (cd.image cf).insert _
  have under : Under S {(0,u)} := by
    rintro x (rfl|⟨⟨a,b⟩,⟨⟨ha,hb⟩,e⟩,rfl⟩) _ rfl eq
    · exact le_rfl
    change a.1 - b.1 ≤ 0
    exact sub_nonpos.mpr (h a ha b hb eq (Eq.trans (Eq.symm e) eq))
  obtain ⟨r,c,R⟩ := pair cs isCompact_singleton (insert_nonempty _ _) (singleton_nonempty _) under
  have ru : r u = 0 := R.touch (mem_insert _ _) rfl
  obtain ⟨N,bd⟩ := (cs.image continuous_fst).bddAbove
  have nz : 0 ≤ N := bd (mem_image_of_mem Prod.fst (show ((0:ℝ),u) ∈ S from mem_insert _ _))
  let M := N+1
  have pos : 0 < M := by unfold M; linarith
  refine ⟨fun p => min M (max 0 (r p)),M,pos,continuous_const.min (continuous_const.max c),
    fun _ => le_min pos.le (le_max_left _ _),fun _ => min_le_left _ _,?_,?_⟩
  · rw [ru,max_self,min_eq_right pos.le]
  intro a ha b hb e ne
  have m : (a.1-b.1,a.2) ∈ S := Or.inr ⟨(a,b),⟨⟨ha,hb⟩,e⟩,rfl⟩
  have n : (a.1-b.1,a.2) ∉ ({(0,u)} : Set Strip) :=
    fun eq => ne (congrArg Prod.snd (mem_singleton_iff.mp eq))
  have le : a.1-b.1 ≤ N := bd (mem_image_of_mem Prod.fst m)
  exact lt_min (le.trans_lt (lt_add_one _)) ((R.lt_left m n).trans_le (le_max_right _ _))

namespace Speed

variable (d : Speed A B u)

def fall (a : Strip) (s : ℝ) : Strip := (a.1-s*d.v a.2,a.2)

theorem fall_cont : Continuous (fun x : Strip × ℝ => d.fall x.1 x.2) :=
  (continuous_fst.fst.sub (continuous_snd.mul (d.cont.comp continuous_fst.snd))).prodMk
    continuous_fst.snd

theorem end_order (h : OrderedAt A B u) : Under ((fun a => d.fall a 1) '' A) B := by
  rintro _ ⟨a,ha,rfl⟩ b hb e
  change a.2 = b.2 at e
  change a.1-1*d.v a.2 ≤ b.1
  rw [one_mul]
  by_cases p : a.2 = u
  · rw [p,d.zero,sub_zero]
    exact h a ha b hb p (e.symm.trans p)
  linarith [d.good a ha b hb e p]

end Speed
end
end Tame.Flow

end
