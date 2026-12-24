module

public import Intrexagon.SideSigns

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Sides
open Set Function Filter Topology Metric
noncomputable section
variable {X : Type*} [TopologicalSpace X] {G : (X → ℝ) → X → Prop}
    {f g : X → ℝ} {U V : Set X} {x : X}
variable {S L R D : Set X}

theorem Nearby.values (m : x ∈ S) (h : Nearby S f x) (n : D ∈ 𝓝 x)
    (e : ∀ y ∈ D, Signed S f y)
    (l : L ⊆ D \ S) (r : R ⊆ D \ S) (p : IsPreconnected L) (q : IsPreconnected R)
    (j : ∀ᶠ y in 𝓝 x, y ∉ S → y ∈ L ∪ R) :
    (EqOn f (fun _ => 1) L ∧ EqOn f (fun _ => -1) R) ∨
    (EqOn f (fun _ => -1) L ∧ EqOn f (fun _ => 1) R) := by
  obtain ⟨_,u,v⟩ := (Filter.Eventually.self_of_nhds h).1 m
  have k (a : ℝ) (ne : a ≠ 0) (t : ∃ᶠ y in 𝓝 x, f y = a) :
      ∃ y ∈ L ∪ R, f y = a := by
    obtain ⟨y,b,c,d⟩ := (t.and_eventually (j.and (eventually_mem_set.mpr n))).exists
    exact ⟨y,c (fun s => ne (b.symm.trans ((e y d).1 s).1)),b⟩
  exact two_values (fun _ a _ b => Signed.constant p l e a b)
    (fun _ a _ b => Signed.constant q r e a b) (k _ one_ne_zero u) (k _ (by norm_num) v)

theorem Nearby.unique (t : x ∈ S → Two S x) (p : Nearby S f x) (q : Nearby S g x) :
    f =ᶠ[𝓝 x] g ∨ f =ᶠ[𝓝 x] -g := by
  by_cases n : x ∈ S
  · let D := {z | Signed S f z ∧ Signed S g z}
    have a : D ∈ 𝓝 x := Filter.Eventually.and p q
    obtain ⟨L,l,R,r,c,d,e⟩ := t n D a
    have h := p.values n a (fun _ u => u.1) l r c d e
    have k := q.values n a (fun _ u => u.2) l r c d e
    have z : ∀ᶠ y in 𝓝 x, (f y = 0 ∧ g y = 0) ∨ y ∈ L ∨ y ∈ R := by
      filter_upwards [a,e] with y i j
      by_cases m : y ∈ S
      · exact Or.inl ⟨(i.1.1 m).1,(i.2.1 m).1⟩
      exact Or.inr (j m)
    rcases h with ⟨u,v⟩|⟨u,v⟩ <;> rcases k with ⟨w,b⟩|⟨w,b⟩
    · exact Or.inl (z.mono fun _ s => s.elim (fun i => i.1.trans i.2.symm)
        (fun i => i.elim (fun m => (u m).trans (w m).symm) (fun m => (v m).trans (b m).symm)))
    · right
      filter_upwards [z] with y h
      rcases h with ⟨i,j⟩|i|i
      · simp [i,j]
      · simp [u i,w i]
      · simp [v i,b i]
    · right
      filter_upwards [z] with y h
      rcases h with ⟨i,j⟩|i|i
      · simp [i,j]
      · simp [u i,w i]
      · simp [v i,b i]
    exact Or.inl (z.mono fun _ s => s.elim (fun i => i.1.trans i.2.symm)
      (fun i => i.elim (fun m => (u m).trans (w m).symm) (fun m => (v m).trans (b m).symm)))
  obtain ⟨a,b⟩ := (Filter.Eventually.self_of_nhds p).2 n
  obtain ⟨c,d⟩ := (Filter.Eventually.self_of_nhds q).2 n
  rcases (show f x = g x ∨ f x = -g x by rcases a with a|a <;> rcases c with c|c <;> simp [a,c])
    with h|h
  · exact Or.inl ((b.and d).mono fun _ u => (u.1.trans h).trans u.2.symm)
  exact Or.inr ((b.and d).mono fun _ u => (u.1.trans h).trans (congrArg Neg.neg u.2.symm))

structure Separating (S : Set X) : Prop where
  closed : IsClosed S
  patches : ∀ x ∈ S, ∃ f, Nearby S f x
  two : ∀ x ∈ S, Two S x

theorem Separating.choices (s : Separating S) : Choices (Nearby S) := by
  refine ⟨?_,fun h e => h.change e,fun h => Filter.Eventually.mono h fun _ v => v.neg,
    fun {x _ _} p q => Nearby.unique (s.two x) p q,fun h => h.distinct⟩
  intro x
  by_cases n : x ∈ S
  · obtain ⟨f,h⟩ := s.patches x n
    exact ⟨f,Filter.Eventually.eventually_nhds h⟩
  refine ⟨fun _ => 1,Filter.Eventually.eventually_nhds ?_⟩
  filter_upwards [s.closed.isOpen_compl.mem_nhds n] with y m
  exact ⟨fun h => (m h).elim,fun _ => ⟨Or.inl rfl,Eventually.of_forall fun _ => rfl⟩⟩

theorem Separating.global {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {S : Set V} (s : Separating S) : ∃ f, ∀ x, Signed S f x := by
  obtain ⟨f,h⟩ := s.choices.global_sign
  exact ⟨f,fun x => Filter.Eventually.self_of_nhds (h x)⟩

end
end Tame.Sides

end
