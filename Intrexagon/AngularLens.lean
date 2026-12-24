module

public import Intrexagon.AngularWeights
public import Intrexagon.AngularReturns

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Angle
open Set Filter Topology Placed Chord Support
noncomputable section

variable {J : Camera} {K : Knot} {p t a b c i j k x y z u v w r s : ℝ} {D V : Set ℝ}
  {A B T : Pt} {C : Set Pt}
open Graph

def OnCone (J : Camera) (K : Knot) (t : ℝ) (C : Set Pt) (i : ℝ) : Prop :=
  ∀ᶠ u in 𝓝 i, proj J K t u ∈ C

def Fills (J : Camera) (K : Knot) (t p : ℝ) (g : ℝ → ℝ) (V : Set ℝ) :=
  ∀ᶠ x in 𝓝 (proj J K t p).1, Over J K t V (x,g x)

structure Lens (J : Camera) (K : Knot) (t p : ℝ) (D : Set ℝ) (g : ℝ → ℝ) : Prop where
  neg : depth J K t p < 0
  atGraph : (proj J K t p).2 = g (proj J K t p).1
  lip : ∃ M, LipschitzWith M g
  viewers : ∀ V ∈ 𝓝[D] p, Fills J K t p g V
  mates : ∀ i, i = t ∨ SameAngle J K t p i → ∀ V ∈ 𝓝 i, Fills J K t p g V

def SignedSide (J : Camera) (K : Knot) (t p i : ℝ) (g : ℝ → ℝ) (σ : ℝ) :=
  ∀ᶠ u in 𝓝 i, σ * factor J K t p u *
    ((proj J K t u).2 - g (proj J K t u).1) ≤ 0

def LimitTest (J : Camera) (K : Knot) (t p i j : ℝ) (D : Set ℝ) (σ : ℝ) :=
  ∃ m ≥ 0, ∃ S ∈ 𝓝 i, ∃ T ∈ 𝓝 j, ∀ᶠ q in 𝓝[D] p, depth J K t q < 0 ∧
    ∀ x ∈ S, ∀ y ∈ T, front J K q x ∧ front J K q y ∧
      σ * ((proj J K q x).2 - (proj J K q y).2) ≤ m * |(proj J K q x).1 - (proj J K q y).1|

variable {g : ℝ → ℝ} {σ m : ℝ} {S T' : Set ℝ}

theorem GraphAt.cont (h : GraphAt C A a b g) : Continuous g :=
  h.lip.choose_spec.continuous

theorem Lens.cont (h : Lens J K t p D g) : Continuous g := h.lip.choose_spec.continuous

theorem same_look (a : ℝ) (n : b ≠ 0) :
    SameAngle (look J a b) K t p i ↔ SameAngle J K t p i := by
  simp only [SameAngle,proj_look,(undo a n).injective.eq_iff]
  rfl

theorem GraphAt.fills (h : GraphAt C (proj J K t p) a b g)
    (m : ∀ᶠ A in 𝓝[C] (proj J K t p), Over J K t V A) :
    Fills (look J a b) K t p g V := by
  unfold Fills
  rw [proj_look]
  filter_upwards [h.interval _ m] with x ⟨B,⟨u,mu,n,e⟩,f⟩
  exact ⟨u,mu,n,by rw [proj_look,e,f]⟩

theorem GraphAt.lens (h : GraphAt C (proj J K t p) a b g) (c : Coverage J K t p D C) :
    Lens (look J a b) K t p D g := by
  refine ⟨c.neg,?_,h.lip,?_,?_⟩
  · rw [proj_look]
    exact (mem_of_mem_nhdsWithin c.mem h.graph).symm
  · intro V m
    apply h.fills
    have e := (depth_ct J K t).continuousAt.eventually_ne c.neg.ne
    filter_upwards [c.see _ (inter_mem m (mem_nhdsWithin_of_mem_nhds e))] with A ⟨w,⟨u,n⟩,r⟩
      using ⟨w,u,n,r⟩
  intro i v V m
  rw [same_look a h.nz] at v
  exact h.fills (c.angles v m)

theorem GraphAt.on_cone (h : GraphAt C (proj J K t p) a b g)
    (s : SameAngle J K t p i) :
    OnCone J K t C i ↔ ∀ᶠ u in 𝓝 i,
      g (proj (look J a b) K t u).1 = (proj (look J a b) K t u).2 := by
  have c := angle_ct s.1
  have w : Tendsto (proj J K t) (𝓝 i) (𝓝 (proj J K t p)) := s.2 ▸ c
  constructor
  · intro k
    have e : Tendsto (proj J K t) (𝓝 i) (𝓝[C] (proj J K t p)) :=
      tendsto_nhdsWithin_iff.mpr ⟨w,k⟩
    simpa only [proj_look] using e.eventually h.graph
  intro r
  simp only [proj_look] at r
  have l := ((cont_shear a b).continuousAt.tendsto.comp w).fst_nhds
  filter_upwards [l.eventually (h.interval C self_mem_nhdsWithin),r] with x ⟨B,m,e⟩ q
  exact ((undo a h.nz).injective (e.trans (Prod.ext rfl q))) ▸ m

theorem Persistent.test (h : Persistent J K t p i j D m S T') :
    LimitTest J K t p i j D 1 := by
  refine ⟨m,h.nonneg,S,h.left,T',h.right,?_⟩
  filter_upwards [h.keep] with q v
  refine ⟨v.1,?_⟩
  intro x u y z
  obtain ⟨f,g,_,k⟩ := v.2 x u y z
  exact ⟨f,g,by rw [one_mul]; exact k⟩

theorem LimitTest.swap (h : LimitTest J K t p i j D σ) :
    LimitTest J K t p j i D (-σ) := by
  obtain ⟨m,n,S,l,T,r,e⟩ := h
  refine ⟨m,n,T,r,S,l,?_⟩
  filter_upwards [e] with q v
  refine ⟨v.1,?_⟩
  intro y z x u
  obtain ⟨f,g,k⟩ := v.2 x u y z
  exact ⟨g,f,by rw [abs_sub_comm,neg_mul,← mul_neg,neg_sub]; exact k⟩

end
end Tame.Angle

end
