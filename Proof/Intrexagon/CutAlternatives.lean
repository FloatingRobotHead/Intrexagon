module

public import Intrexagon.FullMates

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Support Filter Topology Set Placed
noncomputable section

def UpperFrom (J : Camera) (K : Knot) (p t : ℝ) (l : Filter ℝ) : Prop :=
  ∃ᶠ i in l, Higher J K p (planeSites J K p t).1 (planeSites J K p t).2 i

def LowerFrom (J : Camera) (K : Knot) (p t : ℝ) (l : Filter ℝ) : Prop :=
  ∃ᶠ i in l, FullLower J K p t (planeSites J K p t).1 (planeSites J K p t).2 i

variable {J : Camera} {K : Knot} {p t : ℝ} {F B : Prop}

inductive CutAlternative (J : Camera) (K : Knot) (p t : ℝ) (F B : Prop) : Prop where
  | ordered (no : ¬B) (left : ¬UpperFrom J K p t (𝓝[<] t))
      (right : ¬LowerFrom J K p t (𝓝[>] t))
  | reversed (no : ¬F) (right : ¬UpperFrom J K p t (𝓝[>] t))
      (left : ¬LowerFrom J K p t (𝓝[<] t))
  | high (l : ¬LowerFrom J K p t (𝓝[<] t)) (r : ¬LowerFrom J K p t (𝓝[>] t))
      (all : ¬ F ∧ ¬ B ∧ UpperFrom J K p t (𝓝[<] t) ∧ UpperFrom J K p t (𝓝[>] t))
  | forward (l : ¬LowerFrom J K p t (𝓝[<] t)) (r : ¬LowerFrom J K p t (𝓝[>] t))
      (f : F) (hi : UpperFrom J K p t (𝓝[<] t))
  | backward (l : ¬LowerFrom J K p t (𝓝[<] t)) (r : ¬LowerFrom J K p t (𝓝[>] t))
      (b : B) (hi : UpperFrom J K p t (𝓝[>] t))
  | remaining (l : ¬LowerFrom J K p t (𝓝[<] t)) (r : ¬LowerFrom J K p t (𝓝[>] t))
      (both : F ∧ B) (left : ¬UpperFrom J K p t (𝓝[<] t))
      (right : ¬UpperFrom J K p t (𝓝[>] t))

theorem Chosen.alternatives (a : Chosen J K p t) (absent : ¬ Minor.HasCertificate K)
    (left : LowerFrom J K p t (𝓝[<] t) → ¬B)
    (right : LowerFrom J K p t (𝓝[>] t) → ¬F) :
    Configured J K p t ∨ CutAlternative J K p t F B := by
  classical
  by_cases l : LowerFrom J K p t (𝓝[<] t)
  · by_cases r : LowerFrom J K p t (𝓝[>] t)
    · exact Or.inl ⟨a.opposed a.mark absent l r,
        Or.inl ⟨l.mono fun _ h => h.1,r.mono fun _ h => h.1⟩⟩
    by_cases u : UpperFrom J K p t (𝓝[<] t)
    · exact Or.inl ⟨a.mixed_left a.mark absent l u,
        Or.inr (Or.inl ⟨l.mono fun _ h => h.1,u⟩)⟩
    exact Or.inr (.ordered (left l) u r)
  by_cases r : LowerFrom J K p t (𝓝[>] t)
  · by_cases u : UpperFrom J K p t (𝓝[>] t)
    · exact Or.inl ⟨a.mixed_right a.mark absent r u,
        Or.inr (Or.inr ⟨r.mono fun _ h => h.1,u⟩)⟩
    exact Or.inr (.reversed (right r) u l)
  right
  by_cases f : F <;> by_cases b : B
  · by_cases u : UpperFrom J K p t (𝓝[<] t)
    · exact .forward l r f u
    by_cases v : UpperFrom J K p t (𝓝[>] t)
    · exact .backward l r b v
    exact .remaining l r ⟨f,b⟩ u v
  · by_cases u : UpperFrom J K p t (𝓝[<] t)
    · exact .forward l r f u
    exact .ordered b u r
  · by_cases v : UpperFrom J K p t (𝓝[>] t)
    · exact .backward l r b v
    exact .reversed f v l
  by_cases u : UpperFrom J K p t (𝓝[<] t)
  · by_cases v : UpperFrom J K p t (𝓝[>] t)
    · exact .high l r ⟨f,b,u,v⟩
    exact .reversed f v l
  exact .ordered b u r

end
end Tame.Level

end
