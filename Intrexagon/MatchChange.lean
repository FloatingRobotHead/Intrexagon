module

public import Intrexagon.MatchAssembly

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Matching
open Function hiding extend
open Set Topology Filter Metric WeakSakuma Banks Poly Subdivision
open Double (Sphere)
open scoped OnePoint
noncomputable section
variable {K : Knot} {a b u v r ε : ℝ} {X Y : Set Sphere} {e f : Plane → R3} {g : R3 → Sphere}
  {h j : Sphere → Sphere} {x y : R3} {z : Plane}
open Tame.Cut
variable {D : Set Sphere}
attribute [local instance] Double.metric
variable {C U V Z X₁ X₂ Y₁ Y₂ Z₁ Z₂ C₁ C₂ D₁ D₂ : Set Sphere}
variable {𝒜 ℬ ℬ₁ ℬ₂ : Set (Set Sphere)} {j₁ j₂ : Sphere → Sphere}

def Fine (h : Sphere → Sphere) (ℬ : Set (Set Sphere)) (ε : ℝ) :=
  ∀ U ∈ ℬ, Tiny ε U ∧ Tiny ε (h '' U)

theorem Fine.points (h : Sphere → Sphere) (X : Set Sphere) (v : 0 < ε) :
    Fine h ((fun x => {x}) '' X) ε := by
  rintro _ ⟨x,_,rfl⟩
  simp [Tiny,v]

structure Change (Z : Set Sphere) (h : Sphere → Sphere) (𝒜 : Set (Set Sphere))
    (ε : ℝ) (j : Sphere → Sphere) (ℬ : Set (Set Sphere)) : Prop where
  keep : EqOn j h Z
  small : Fine j ℬ ε
  sub : ∀ U ∈ ℬ, ∃ V ∈ 𝒜, U ⊆ V ∧ j '' U ⊆ h '' V

def Refine (K : Knot) (X Y C D Z : Set Sphere) (h : Sphere → Sphere)
    (ℬ : Set (Set Sphere)) (ε : ℝ) :=
  ∃ j 𝒜, Assembly K X Y C D Z j 𝒜 ∧ Change Z h ℬ ε j 𝒜

theorem refine_one (p : Fit h X Y) (q : Assembly K X Y C D Z j 𝒜)
    (e : EqOn j h Z) (f : Fine j 𝒜 ε) : Refine K X Y C D Z h {X} ε := by
  have m : MapsTo j X (h '' X) := p.image.symm ▸ q.fit.maps
  exact ⟨j,𝒜,q,e,f,
    fun _ u => ⟨_,rfl,q.sub _ u,image_subset_iff.mpr (m.mono_left (q.sub _ u))⟩⟩

theorem Change.congr (p : Change Z h 𝒜 ε j ℬ)
    (q : Assembly K X Y C D Z j ℬ) (e : EqOn j j₁ X) : Change Z h 𝒜 ε j₁ ℬ := by
  refine ⟨(e.mono q.fixed).symm.trans p.keep,?_,?_⟩
  · intro U i
    rw [← (e.mono (q.sub _ i)).image_eq]
    exact p.small _ i
  intro U i
  rw [← (e.mono (q.sub _ i)).image_eq]
  exact p.sub _ i

theorem Change.join {𝒜₁ 𝒜₂ : Set (Set Sphere)}
    (p : Change Z₁ h 𝒜₁ ε j ℬ₁) (q : Change Z₂ h 𝒜₂ ε j ℬ₂)
    (z : Z ⊆ Z₁ ∪ Z₂) : Change Z h (𝒜₁ ∪ 𝒜₂) ε j (ℬ₁ ∪ ℬ₂) := by
  refine ⟨(p.keep.union q.keep).mono z,?_,?_⟩
  · exact fun U i => i.elim (p.small U) (q.small U)
  rintro U (i|i)
  · obtain ⟨V,v,a,b⟩ := p.sub U i
    exact ⟨V,Or.inl v,a,b⟩
  obtain ⟨V,v,a,b⟩ := q.sub U i
  exact ⟨V,Or.inr v,a,b⟩

theorem Refine.join (p : Assembly K X₁ Y₁ C₁ D₁ Z₁ h ℬ₁)
    (q : Assembly K X₂ Y₂ C₂ D₂ Z₂ h ℬ₂)
    (m : Fit h (X₁ ∪ X₂) (Y₁ ∪ Y₂)) (i : X₁ ∩ X₂ ⊆ Z₁ ∩ Z₂)
    (z : Z ⊆ Z₁ ∪ Z₂) (r : Refine K X₁ Y₁ C₁ D₁ Z₁ h ℬ₁ ε)
    (s : Refine K X₂ Y₂ C₂ D₂ Z₂ h ℬ₂ ε) :
    Refine K (X₁ ∪ X₂) (Y₁ ∪ Y₂) (C₁ ∪ C₂) (D₁ ∪ D₂) Z h (ℬ₁ ∪ ℬ₂) ε := by
  obtain ⟨j₁,𝒜₁,a,u⟩ := r
  obtain ⟨j₂,𝒜₂,b,v⟩ := s
  have o : EqOn j₁ h (X₁ ∩ X₂) := u.keep.mono (i.trans inter_subset_left)
  have o' : EqOn j₂ h (X₁ ∩ X₂) := v.keep.mono (i.trans inter_subset_right)
  have meet : Y₁ ∩ Y₂ ⊆ j₁ '' (X₁ ∩ X₂) := by
    rw [o.image_eq,m.inj.image_inter subset_union_left subset_union_right,p.fit.image,q.fit.image]
  obtain ⟨j,c,e,f⟩ := a.fit.glue b.fit a.closed b.closed (o.trans o'.symm) meet
  exact ⟨j,_,(a.congr e.symm).join (b.congr f.symm) c i z,
    (u.congr a e.symm).join (v.congr b f.symm) z⟩

end
end Tame.Matching

end
