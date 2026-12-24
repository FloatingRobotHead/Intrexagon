module

public import Intrexagon.CutFirst

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Cut
open Set Function Filter Topology Metric WeakSakuma Sides Poly Transverse Edges
noncomputable section
variable {S T D K : Set R3} {x y : R3} {E : R3 ≃ₜ R3} {f g : R3 → ℝ} {a b d e : Plane → R3}
variable {u v z w : R3}

def BothSides (K : Set R3) (f : R3 → ℝ) (x : R3) :=
  (∃ᶠ y in 𝓝 x, y ∈ K ∧ f y = 1) ∧ (∃ᶠ y in 𝓝 x, y ∈ K ∧ f y = -1)

structure Passage (K S : Set R3) (x : R3) : Prop where
  knot : x ∈ K
  sheet : x ∈ S
  change : ∃ f, Nearby S f x ∧ BothSides K f x

structure Through (K S : Set R3) (x y : R3) : Prop where
  round : Round S
  ne : x ≠ y
  first : Passage K S x
  last : Passage K S y
  only : ∀ z ∈ S, z ∈ K → z = x ∨ z = y

def Cyclic (K : Set R3) := ∀ x ∈ K, IsPreconnected (K \ {x})

def Apart (S : Set R3) (x y : R3) := ∃ f, (∀ x, Signed S f x) ∧ f x ≠ f y

theorem Passage.transfer (p : Passage K S x) (e : SameAt S T x) : Passage K T x := by
  obtain ⟨f,q,k⟩ := p.change
  refine ⟨p.knot,e.self.mp p.sheet,f,?_,k⟩
  filter_upwards [q,e] with y a b
  unfold Signed at *
  rwa [← b]

theorem Passage.signs (p : Passage K S x) (q : Round S) (s : ∀ x, Signed S f x) :
    BothSides K f x := by
  obtain ⟨g,t,a,b⟩ := p.change
  have h := q.flat.separating q.compact.isClosed
  rcases t.unique (h.two x) (show Nearby S f x from Eventually.of_forall s) with e|e
  · exact ⟨(a.and_eventually e).mono (fun _ j => ⟨j.1.1,j.2.symm.trans j.1.2⟩),
      (b.and_eventually e).mono (fun _ j => ⟨j.1.1,j.2.symm.trans j.1.2⟩)⟩
  constructor
  · refine (b.and_eventually e).mono ?_
    rintro y ⟨⟨v,k⟩,u⟩
    rw [Pi.neg_apply] at u
    exact ⟨v,by linarith⟩
  refine (a.and_eventually e).mono ?_
  rintro y ⟨⟨v,k⟩,u⟩
  rw [Pi.neg_apply] at u
  exact ⟨v,by linarith⟩

theorem constant_away (s : ∀ x, Signed S f x) (a : IsPreconnected D)
    (m : Disjoint D S) (b : x ∈ D) (c : y ∈ D) : f x = f y :=
  Signed.constant a (fun _ t => ⟨mem_univ _,disjoint_left.mp m t⟩) (fun z _ => s z) b c

theorem Cyclic.another (c : Cyclic K) (q : Round S) (p : Passage K S x) :
    ∃ z ∈ S, z ∈ K ∧ z ≠ x := by
  obtain ⟨f,s⟩ := (q.flat.separating q.compact.isClosed).global
  obtain ⟨a,b⟩ := p.signs q s
  obtain ⟨y,t,h⟩ := a.exists
  obtain ⟨z,m,i⟩ := b.exists
  have e := ((s x).1 p.sheet).1
  have u : y ≠ x := fun j => by rw [j,e] at h; norm_num at h
  have v : z ≠ x := fun j => by rw [j,e] at i; norm_num at i
  by_contra! n
  have d : Disjoint (K \ {x}) S := disjoint_left.mpr fun _ k l => k.2 (n _ l k.1)
  have r := constant_away s (c x p.knot) d (x := y) (y := z) ⟨t,u⟩ ⟨m,v⟩
  linarith

theorem Apart.inter (h : Apart S x y) (p : IsPreconnected D) (m : x ∈ D) (n : y ∈ D) :
    (S ∩ D).Nonempty := by
  obtain ⟨f,s,i⟩ := h
  by_contra b
  exact i (constant_away s p (disjoint_left.mpr fun z j k => b ⟨z,k,j⟩) m n)

theorem Through.symm (p : Through K S x y) : Through K S y x :=
  ⟨p.round,p.ne.symm,p.last,p.first,fun z h t => (p.only z h t).symm⟩

theorem Through.preserve (p : Through K S x y) (b : PL.Both E)
    (t : ∀ x ∈ K, ∀ᶠ z in 𝓝 x, E z = z) : Through K (E '' S) x y := by
  have k (x) (m : x ∈ K) : SameAt S (E '' S) x := by
    filter_upwards [t x m] with z e
    exact ⟨fun n => ⟨z,n,e⟩,by rintro ⟨u,h,w⟩; rwa [← E.injective (w.trans e.symm)]⟩
  exact ⟨p.round.image b,p.ne,p.first.transfer (k x p.first.knot),p.last.transfer (k y p.last.knot),
    fun z h m => p.only z ((k z m).self.mpr h) m⟩

theorem Through.missing (p : Through K S x y) (t : x ∉ D) (u : y ∉ D) :
    Disjoint (S ∩ D) K := disjoint_left.mpr fun z h m =>
  (p.only z h.1 m).elim (fun e => t (e ▸ h.2)) (fun e => u (e ▸ h.2))

end
end Tame.Cut

end
