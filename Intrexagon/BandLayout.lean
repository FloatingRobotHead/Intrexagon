module

public import Intrexagon.GraphWall

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Clear
open Set Filter Topology Metric Flow Turn Stack Engulf
noncomputable section
variable {ι : Type*}

def links (R : ι → ι → Prop) (i j : ι) := R i j ∨ R j i

def valid (R : ι → ι → Prop) (E : ι → Set Z) :=
  ∀ i j, R i j → (E i).Nonempty ∧ (E j).Nonempty ∧
    ∃ (J : Z ≃ₜ Z) (m : ℝ), 0 ≤ m ∧ Cone (J '' E i) (J '' E j) m

theorem renew [Finite ι] (D : Set Z) (R : ι → ι → Prop) :
    Renewable D (links R) (valid R) := by
  intro E f h
  have sep (i j : ι) (r : R i j) : ∃ U V, Face (E i) (E j) U V ∧ Face (E j) (E i) V U ∧
      ∀ A B, Disjoint A U → Disjoint B V →
        ∃ (J : Z ≃ₜ Z) (m : ℝ), 0 ≤ m ∧ Cone (J '' A) (J '' B) m := by
    obtain ⟨a,b,J,m,p,c⟩ := h i j r
    obtain ⟨g,t⟩ := c.tight p (lt_add_one _) ((f.comp i).image J.continuous)
      ((f.comp j).image J.continuous) (a.image _) (b.image _)
    obtain ⟨U,V,w⟩ := wall t
    exact ⟨U,V,w.front,w.back,fun a b l r =>
      ⟨J,m+1,p.trans (lt_add_one _).le,w.reuse a b l r⟩⟩
  choose! U V w using sep
  let W (i : ι) := U i '' {j | R i j} ∪ (fun j => V j i) '' {j | R j i}
  have left {i j} (r : R i j) : U i j ∈ W i := Or.inl ⟨j,r,rfl⟩
  have right {i j} (r : R i j) : V i j ∈ W j := Or.inr ⟨i,r,rfl⟩
  have a : Layout D (links R) E W := by
    constructor
    · exact fun _ => ((toFinite _).image _).union ((toFinite _).image _)
    · rintro i _ (⟨j,r,rfl⟩|⟨j,r,rfl⟩)
      · exact (w i j r).1.safe
      exact (w j i r).2.1.safe
    · rintro i j (r|r)
      · have c := (w i j r).1
        exact ⟨_,left r,by rw [c.dual]; exact ⟨right r,c.co⟩⟩
      have c := (w j i r).2.1
      exact ⟨_,right r,by rw [c.dual]; exact ⟨left r,c.co⟩⟩
    rintro i _ (⟨j,r,rfl⟩|⟨j,r,rfl⟩) x _ m n
    · have c := (w i j r).1
      obtain ⟨p,q,l⟩ := c.edge x m n
      rw [c.dual]
      exact ⟨p,j,.inl r,q,right r,l⟩
    have c := (w j i r).2.1
    obtain ⟨p,q,l⟩ := c.edge x m n
    rw [c.dual]
    exact ⟨p,j,.inr r,q,left r,l⟩
  refine ⟨W,a,?_⟩
  intro F g i j r
  have live (i) (z : (E i).Nonempty) : (F i).Nonempty := by
    obtain ⟨G,b⟩ := g i
    rw [← b.image]
    exact z.image _
  have safe := g.apart a.avoids
  exact ⟨live i (h i j r).1,live j (h i j r).2.1,
    (w i j r).2.2 _ _ (safe i _ (left r)) (safe j _ (right r))⟩

end
end Tame.Clear

end
