module

public import Intrexagon.SignedSweep

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Flow
open Set Metric Filter Topology Turn PL Stack
noncomputable section

variable {δ : ℝ} {F : Set Strip}
variable {k f : ℝ → Strip} {P Q I : Set ℝ}

def favorable (k : ℝ → Strip) (P Q : Set ℝ) :=
  ∀ i ∈ P, ∀ j ∈ Q, (k j).1 < (k i).1 → (k i).2.1 = (k j).2.1 → (k j).2.2 ≤ (k i).2.2

def unfavorable (k : ℝ → Strip) (P Q : Set ℝ) :=
  ∀ i ∈ P, ∀ j ∈ Q, (k j).1 < (k i).1 → (k i).2.1 = (k j).2.1 → (k i).2.2 ≤ (k j).2.2

def fixed_ok (f : ℝ → Strip) (P Q : Set ℝ) (F : Set Strip) :=
  ∀ i ∈ P, ∀ j ∈ Q, (f i).2 = (f j).2 →
    (i ∈ Q ∨ f i ∈ F) → (j ∈ P ∨ f j ∈ F) → (f i).1 ≤ (f j).1

theorem LowerBy.order (s : LowerBy k f I) (p : 0 < δ)
    (cp : IsCompact P) (cq : IsCompact Q) (cf : IsClosed F) (l : P ⊆ I) (r : Q ⊆ I)
    (c : ContinuousOn k I) (inj : InjOn k I)
    (sg : favorable k P Q ∨ unfavorable k P Q) (ok : fixed_ok f P Q F) :
    ∃ M : Strip ≃ₜ Strip, Made M ∧ Small M δ ∧ EqOn M id F ∧ WholeBefore (M ∘ f) P Q := by
  obtain ⟨G,g,e,h,b⟩ := s.chart
  let U := (k '' P) ∪ G ⁻¹' F
  let V := (k '' Q) ∪ G ⁻¹' F
  have cu : IsClosed U := (cp.image_of_continuousOn (c.mono l)).isClosed.union
    (cf.preimage G.continuous)
  have cv : IsClosed V := (cq.image_of_continuousOn (c.mono r)).isClosed.union
    (cf.preimage G.continuous)
  obtain ⟨A,B,away,dir⟩ : ∃ A B : Set Strip, G ⁻¹' F ⊆ A ∩ B ∧
      ((A = V ∧ B = U ∧ favorable k P Q) ∨ (A = U ∧ B = V ∧ unfavorable k P Q)) := by
    rcases sg with u|v
    · exact ⟨V,U,fun _ m => ⟨Or.inr m,Or.inr m⟩,Or.inl ⟨rfl,rfl,u⟩⟩
    exact ⟨U,V,fun _ m => ⟨Or.inr m,Or.inr m⟩,Or.inr ⟨rfl,rfl,v⟩⟩
  have t : (1:ℝ) ∈ Ioc 0 1 := ⟨one_pos,le_rfl⟩
  obtain ⟨M,ap,sm,w⟩ := scaled_slide g p A B ∅ ∅ t
  let H := scaled (stepY G δ A B ∅ ∅) 1
  refine ⟨M,ap,sm,?_,?_⟩
  · intro x m
    obtain ⟨x,rfl⟩ := G.surjective x
    rw [w]
    simp [slideY,stepY_zero (away m).1 (away m).2]
  have u (i) (mi : i ∈ I) : (M ∘ f) i = G (H (k i)) := by
    rw [Function.comp_apply,← show G (k i) = f i from e mi]
    exact w _
  intro i mi j mj z
  rw [u i (l mi),u j (r mj),h,h] at z
  rw [u i (l mi),u j (r mj),b _ _ z]
  change (k i).1 ≤ (k j).1
  by_contra! bad
  have eq := congrArg Prod.fst z
  have x : k i ∈ U := Or.inl (mem_image_of_mem _ mi)
  have y : k j ∈ V := Or.inl (mem_image_of_mem _ mj)
  have stop : (k i).2 = (k j).2 ∧ blocked V ∅ (k i) ∧ blocked U ∅ (k j) := by
    rcases dir with ⟨rfl,rfl,a⟩|⟨rfl,rfl,a⟩
    · exact surviving (G := G) p t (a i mi j mj bad eq) x y z
    have d := surviving (G := G) p t (a i mi j mj bad eq) y x z.symm
    exact ⟨d.1.symm,d.2.symm⟩
  simp only [blocked,cu.closure_eq,cv.closure_eq,closure_empty,notMem_empty,or_false] at stop
  have a : G (k i) = f i := e (l mi)
  have d : G (k j) = f j := e (r mj)
  apply bad.not_ge
  apply (b _ _ stop.1).mp
  rw [a,d]
  apply ok i mi j mj (by rw [s.fixed (l mi),s.fixed (r mj),stop.1])
  · rcases stop.2.1 with ⟨v,mv,q⟩|q
    · exact Or.inl (inj (r mv) (l mi) q ▸ mv)
    exact Or.inr (a ▸ (show G (k i) ∈ F from q))
  rcases stop.2.2 with ⟨v,mv,q⟩|q
  · exact Or.inl (inj (l mv) (r mj) q ▸ mv)
  exact Or.inr (d ▸ (show G (k j) ∈ F from q))

end
end Tame.Flow

end
