module

public import Intrexagon.Positions

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Support
open Placed Horizontal Filter Topology Set
noncomputable section

def keep (g : ℝ → ℝ) (i : ℝ) : Set ℝ :=
  {v | g v = 0 ∧ (Plus g i → Plus g v) ∧ (Minus g i → Minus g v)}

def family (g : ℝ → ℝ) := range (keep g)

theorem family_countable (g : ℝ → ℝ) : (family g).Countable := by
  classical
  let F (p : Bool × Bool) := {u | g u = 0 ∧ (p.1 = true → Plus g u) ∧
    (p.2 = true → Minus g u)}
  apply (countable_range F).mono
  rintro _ ⟨i,rfl⟩
  refine ⟨(decide (Plus g i),decide (Minus g i)),?_⟩
  simp [F,keep]

variable {K : Knot} {J : Camera} {W I : Set ℝ} {i j k l p a b c d x y : ℝ}

theorem Faithful.distinct (f : Faithful J) (m : AtPlane J K p i x a)
    (n : AtPlane J K p j x b) (ij : i < j) (ji : j < i+1) : a ≠ b := by
  rintro rfl
  have off : ray K p i - ray K p j = 0 := by
    apply f
    · rw [map_sub,sub_eq_zero]
      exact mul_left_cancel₀ m.height.ne' (m.denom.trans n.denom.symm)
    · rw [map_sub,sub_eq_zero]
      exact mul_left_cancel₀ m.height.ne' (m.horiz.trans n.horiz.symm)
    · rw [map_sub,show J.Y (ray K p i) = 0 from m.level,
        show J.Y (ray K p j) = 0 from n.level,sub_zero]
  apply Ray.knot_distinct K ij ji
  have eq : K.curve i - K.curve p = K.curve j - K.curve p := sub_eq_zero.mp off
  exact sub_left_inj.mp eq

theorem mark_near (on : AtPlane J K p i x a) (h : W ∈ 𝓝 i) :
    Mark J K p (family (signal J K p)) (keep (signal J K p) i ∩ W) i x a := by
  refine ⟨on,⟨⟨on.level,id,id⟩,mem_of_mem_nhds h⟩,fun _ q => q.1.1,
    keep (signal J K p) i,mem_range_self _,?_⟩
  filter_upwards [h] with u hu
  exact ⟨fun q => q.1,fun q => ⟨q,hu⟩⟩

structure Ordered (i j k l p : ℝ) : Prop where
  ij : i < j
  jk : j < k
  kl : k < l
  lp : l < p
  pi : p < i+1

structure Linked (J : Camera) (K : Knot) (i j k l p : ℝ) : Prop extends Ordered i j k l p where
  two : ∃ x y a b c d, AtPlane J K p i x a ∧ AtPlane J K p j y b ∧ AtPlane J K p k x c ∧
    AtPlane J K p l y d ∧ a < c ∧ d < b

structure Ready (J : Camera) (K : Knot) (I : Set ℝ) (p : ℝ) : Prop where
  faithful : Faithful J
  room : I ∈ 𝓝 p
  off : ∀ x, ∃ᶠ u in 𝓝 p, signed J K p x u ≠ 0
  flat : ∀ u ∈ I, signal J K p u = 0
  clean : Clean (J.X ∘ K.curve) (J.L ∘ K.curve) (family (signal J K p)) p

theorem Ready.arrange (h : Ready J K I p) (z : Linked J K i j k l p)
    {A B E D U : Set ℝ} (a : A ∈ 𝓝 i) (b : B ∈ 𝓝 j) (c : E ∈ 𝓝 k)
    (d : D ∈ 𝓝 l) (u : U ∈ 𝓝 p) (sub : U ⊆ I) :
    ∃ J' : Camera, signal J' K p = signal J K p ∧ Achieved J' K p U
      (keep (signal J K p) i ∩ A) (keep (signal J K p) j ∩ B)
      (keep (signal J K p) k ∩ E) (keep (signal J K p) l ∩ D) := by
  obtain ⟨x,y,r,s,t,w,o₁,o₂,o₃,o₄,ac,db⟩ := z.two
  have m₁ := mark_near o₁ a
  have m₂ := mark_near o₂ b
  have m₃ := mark_near o₃ c
  have m₄ := mark_near o₄ d
  rcases eq_or_ne x y with eq|ne
  · subst y
    obtain ⟨v,nv,ev⟩ := pivot_of_near u (fun _ e => h.flat _ (sub e)) x (h.off x)
    have ij := z.ij
    have jk := z.jk
    have kl := z.kl
    have lp := z.lp
    have pi := z.pi
    refine ⟨reframe J v x,rfl,h.clean.common m₁ m₂ m₃ m₄ ac db ?_ ?_ ?_ ?_ nv ev⟩
    · exact h.faithful.distinct o₁ o₂ ij (by linarith)
    · exact h.faithful.distinct o₁ o₄ (by linarith) (by linarith)
    · exact h.faithful.distinct o₂ o₃ jk (by linarith)
    · exact h.faithful.distinct o₃ o₄ kl (by linarith)
  · obtain ⟨v,w⟩ := h.clean.apart m₁ m₂ m₃ m₄ ac db ne (mem_of_mem_nhds u)
    exact ⟨reframe J v x,rfl,w⟩

end
end Tame.Support

end
