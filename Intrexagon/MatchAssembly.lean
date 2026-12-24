module

public import Intrexagon.MatchThin

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Matching
open Function hiding extend
open Set Topology Filter Metric WeakSakuma Banks Poly Subdivision
open Double (Sphere)
open scoped OnePoint
noncomputable section
variable {K : Knot} {H : Space ≃ₜ R3} {S : Set Space} {a b u : ℝ} {X Y I O : Set Sphere}
  {d e f : Plane → R3} {g k : R3 → Sphere} {h j : Sphere → Sphere} {x y : R3} {z : Plane}
open Tame.Cut
variable {D : Set Sphere}
attribute [local instance] Double.metric
variable {C U Z X₁ X₂ Y₁ Y₂ Z₁ Z₂ C₁ C₂ D₁ D₂ : Set Sphere}
variable {ℬ ℬ₁ ℬ₂ : Set (Set Sphere)}

theorem Frame.congr (p : Frame K H S I O a b g h) (e : EqOn h j (closure I)) :
    Frame K H S I O a b g j := by
  have f := e.mono p.cell.split.left.limit
  exact ⟨p.cell,p.model,p.total.congr e,p.border.congr f,
    (f p.cell.first).symm.trans p.left,(f p.cell.last).symm.trans p.right⟩

inductive Assembly (K : Knot) : Set Sphere → Set Sphere → Set Sphere → Set Sphere →
    Set Sphere → (Sphere → Sphere) → Set (Set Sphere) → Prop where
  | active {H S I O a b g h : _} (p : Frame K H S I O a b g h) :
      Assembly K (closure I) (g '' box) (arc K a b) (g '' axis) (surface S) h {closure I}
  | frozen {X Y h : _} (c : IsClosed X) (p : Fit h X Y) : Assembly K X Y ∅ ∅ X h ((fun x => {x}) '' X)
  | join {X₁ Y₁ C₁ D₁ Z₁ X₂ Y₂ C₂ D₂ Z₂ h ℬ₁ ℬ₂ Z : _}
      (p : Assembly K X₁ Y₁ C₁ D₁ Z₁ h ℬ₁)
      (q : Assembly K X₂ Y₂ C₂ D₂ Z₂ h ℬ₂)
      (m : Fit h (X₁ ∪ X₂) (Y₁ ∪ Y₂)) (i : X₁ ∩ X₂ ⊆ Z₁ ∩ Z₂)
      (z : Z ⊆ Z₁ ∪ Z₂) :
      Assembly K (X₁ ∪ X₂) (Y₁ ∪ Y₂) (C₁ ∪ C₂) (D₁ ∪ D₂) Z h (ℬ₁ ∪ ℬ₂)

namespace Assembly

theorem fit (s : Assembly K X Y C D Z h ℬ) : Fit h X Y := by
  cases s with
  | active p => exact p.total
  | frozen _ p => exact p
  | join _ _ m _ _ => exact m

theorem closed (s : Assembly K X Y C D Z h ℬ) : IsClosed X := by
  induction s with
  | active => exact isClosed_closure
  | frozen c => exact c
  | join _ _ _ _ _ a b => exact a.union b

theorem fixed (s : Assembly K X Y C D Z h ℬ) : Z ⊆ X := by
  induction s with
  | active p => exact p.cell.split.left.limit
  | frozen => exact Subset.rfl
  | join _ _ _ _ z a b => exact z.trans (union_subset_union a b)

theorem cover (s : Assembly K X Y C D Z h ℬ) : ⋃₀ ℬ = X := by
  induction s with
  | active => exact sUnion_singleton _
  | frozen => ext; simp
  | join _ _ _ _ _ a b => rw [sUnion_union,a,b]

theorem sub (s : Assembly K X Y C D Z h ℬ) (U) (i : U ∈ ℬ) : U ⊆ X :=
  (subset_sUnion_of_mem i).trans s.cover.subset

theorem congr (s : Assembly K X Y C D Z h ℬ) (e : EqOn h j X) : Assembly K X Y C D Z j ℬ := by
  induction s with
  | active p => exact active (p.congr e)
  | frozen c p => exact frozen c (p.congr e)
  | join _ _ m i z a b =>
    exact join (a (e.mono subset_union_left)) (b (e.mono subset_union_right)) (m.congr e) i z

theorem visits (s : Assembly K X Y C D Z h ℬ) :
    (∀ x ∈ C, ∃ U ∈ ℬ, x ∈ U ∧ (D ∩ h '' U).Nonempty) ∧
    (∀ y ∈ D, ∃ U ∈ ℬ, y ∈ h '' U ∧ (C ∩ U).Nonempty) := by
  induction s with
  | @active H S I O a b g h p =>
    have i : onK K a ∈ arc K a b := mem_image_of_mem _ (left_mem_Icc.mpr p.cell.lt.le)
    have j : g (ax (-1)) ∈ g '' axis :=
      mem_image_of_mem _ (mem_image_of_mem _ (by norm_num [spanI]))
    have c := p.cell.closed_arc.image_subset
    have d : g '' axis ⊆ h '' closure I := by
      rw [p.total.image]
      exact image_mono axis_sub
    exact ⟨fun _ m => ⟨_,rfl,c m,_,j,d j⟩,fun _ m => ⟨_,rfl,d m,_,i,c i⟩⟩
  | frozen => simp
  | join _ _ _ _ _ a b =>
    constructor
    · rintro x (i|i)
      · obtain ⟨U,u,m,y,j,k⟩ := a.1 x i
        exact ⟨U,Or.inl u,m,y,Or.inl j,k⟩
      obtain ⟨U,u,m,y,j,k⟩ := b.1 x i
      exact ⟨U,Or.inr u,m,y,Or.inr j,k⟩
    rintro y (i|i)
    · obtain ⟨U,u,m,x,j,k⟩ := a.2 y i
      exact ⟨U,Or.inl u,m,x,Or.inl j,k⟩
    obtain ⟨U,u,m,x,j,k⟩ := b.2 y i
    exact ⟨U,Or.inr u,m,x,Or.inr j,k⟩

end Assembly
end
end Tame.Matching

end
