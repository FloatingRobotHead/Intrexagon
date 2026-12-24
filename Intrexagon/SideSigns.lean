module

public import Intrexagon.SideContinue

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Sides
open Set Function Filter Topology Metric
noncomputable section
variable {X : Type*} [TopologicalSpace X] {G : (X → ℝ) → X → Prop}
    {f g : X → ℝ} {U V : Set X} {x : X}
variable {S L R D : Set X}

def Signed (S : Set X) (f : X → ℝ) (x : X) : Prop :=
  (x ∈ S → f x = 0 ∧ (∃ᶠ y in 𝓝 x, f y = 1) ∧ (∃ᶠ y in 𝓝 x, f y = -1)) ∧
    (x ∉ S → (f x = 1 ∨ f x = -1) ∧ ∀ᶠ y in 𝓝 x, f y = f x)

def Nearby (S : Set X) (f : X → ℝ) (x : X) : Prop := ∀ᶠ y in 𝓝 x, Signed S f y

def Two (S : Set X) (x : X) : Prop := ∀ D ∈ 𝓝 x,
  ∃ L ⊆ D \ S, ∃ R ⊆ D \ S, IsPreconnected L ∧ IsPreconnected R ∧
    ∀ᶠ y in 𝓝 x, y ∉ S → y ∈ L ∪ R

theorem Signed.neg (e : Signed S f x) : Signed S (-f) x := by
  constructor
  · intro t
    obtain ⟨z,u,v⟩ := e.1 t
    exact ⟨by simp [z],v.mono fun y h => by simp [h],u.mono fun y h => by simp [h]⟩
  intro t
  obtain ⟨a,b⟩ := e.2 t
  exact ⟨a.symm.imp (fun h => by simp [h]) (fun h => by simp [h]),
    b.mono fun y h => congrArg Neg.neg h⟩

theorem Signed.congr (e : Signed S f x) (m : f =ᶠ[𝓝 x] g) : Signed S g x := by
  constructor
  · intro t
    obtain ⟨z,u,v⟩ := e.1 t
    exact ⟨m.eq_of_nhds.symm.trans z,
      (u.and_eventually m).mono fun _ l => l.2.symm.trans l.1,
      (v.and_eventually m).mono fun _ l => l.2.symm.trans l.1⟩
  intro t
  obtain ⟨a,b⟩ := e.2 t
  rw [← m.eq_of_nhds]
  exact ⟨a,(b.and m).mono fun _ l => l.2.symm.trans l.1⟩

theorem Signed.out (e : Signed S f x) (n : x ∉ S) : f x ≠ 0 := by
  rcases (e.2 n).1 with l|l <;> rw [l] <;> norm_num

theorem Signed.constant (c : IsPreconnected L) (q : L ⊆ D \ S)
    (j : ∀ z ∈ D, Signed S f z) {y} (a : x ∈ L) (b : y ∈ L) : f x = f y := by
  have t (z) (m : z ∈ L) : ∀ᶠ w in 𝓝[L] z, f z = f w :=
    ((((j z (q m).1).2 (q m).2).2).mono fun _ e => e.symm).filter_mono nhdsWithin_le_nhds
  exact c.induction₂ (fun z w => f z = f w) t
    (fun _ _ _ _ _ _ u v => u.trans v) (fun _ _ _ _ e => e.symm) a b

theorem Nearby.change (h : Nearby S f x) (e : f =ᶠ[𝓝 x] g) : Nearby S g x :=
  (Filter.Eventually.and h e.eventually_nhds).mono fun _ w => w.1.congr w.2

theorem Nearby.distinct (h : Nearby S f x) : ¬ f =ᶠ[𝓝 x] -f := by
  intro e
  have k := Filter.Eventually.self_of_nhds h
  by_cases j : x ∈ S
  · obtain ⟨y,t,u⟩ := (((k.1 j).2.1).and_eventually e).exists
    norm_num [t] at u
  have a := k.out j
  have b : f x = -f x := e.eq_of_nhds
  exact a (by linarith)

omit [TopologicalSpace X] in
theorem two_values {f : X → ℝ} {L R : Set X}
    (p : ∀ x ∈ L, ∀ y ∈ L, f x = f y) (q : ∀ x ∈ R, ∀ y ∈ R, f x = f y)
    (j : ∃ x ∈ L ∪ R, f x = 1) (k : ∃ x ∈ L ∪ R, f x = -1) :
    (EqOn f (fun _ => 1) L ∧ EqOn f (fun _ => -1) R) ∨
    (EqOn f (fun _ => -1) L ∧ EqOn f (fun _ => 1) R) := by
  obtain ⟨x,i,a⟩ := j
  obtain ⟨y,l,b⟩ := k
  rcases i with i|i <;> rcases l with l|l
  · linarith [p x i y l]
  · exact Or.inl ⟨fun _ m => (p _ m _ i).trans a,fun _ m => (q _ m _ l).trans b⟩
  · exact Or.inr ⟨fun _ m => (p _ m _ l).trans b,fun _ m => (q _ m _ i).trans a⟩
  linarith [q x i y l]

end
end Tame.Sides

end
