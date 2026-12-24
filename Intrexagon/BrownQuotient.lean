module

public import Intrexagon.BrownSeparate
public import Intrexagon.BrownMatch

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Brown
open Set Metric Topology Filter Function
open scoped OnePoint
noncomputable section
open WeakSakuma WeakSakuma.Puncture
variable {A X : Type*} [TopologicalSpace A] [TopologicalSpace X]
  {g : A × I → X}
variable {Y : Type*} [TopologicalSpace Y] {a b : Y}

structure Suspension (f : A × I → Y) (a b : Y) : Prop where
  cont : Continuous f
  onto : Surjective f
  inj : InjOn f (middle A)
  bot : ∀ x, f (x,0) = a
  top : ∀ x, f (x,1) = b

variable {f : A × I → Y}

theorem Suspension.low (p : Suspension f a b) {z : A × I} (e : z.2.val ≤ 0) :
    f z = a := by
  have k : z.2 = 0 := Subtype.ext (le_antisymm e z.2.property.1)
  exact (congrArg f (Prod.ext rfl k : z = (z.1,0))).trans (p.bot _)

theorem Suspension.high (p : Suspension f a b) {z : A × I} (e : 1 ≤ z.2.val) :
    f z = b := by
  have k : z.2 = 1 := Subtype.ext (le_antisymm z.2.property.2 e)
  exact (congrArg f (Prod.ext rfl k : z = (z.1,1))).trans (p.top _)

theorem Collar.quotient [ConnectedSpace A] (k : Collar g) (h : Heights X)
    (p : Suspension f a b) : ∃ F : X → Y, DoubleMap F a b ∧ ∀ z, F (g z) = f z := by
  classical
  obtain ⟨t,c,e,o⟩ := k.separate h
  let F (x) := if m : x ∈ range g then f m.choose else if t x ≤ 0 then a else b
  have eq (z) : F (g z) = f z := by
    have m := mem_range_self (f := g) z
    simp only [F,dite_eq_left m,k.emb.injective m.choose_spec]
  have left (x) (m : t x ≤ 0) : F x = a := by
    by_cases u : x ∈ range g
    · obtain ⟨z,rfl⟩ := u
      rw [eq]
      exact p.low (by rwa [e] at m)
    simp only [F,dite_eq_right u,ite_eq_left m]
  have right (x) (m : 1 ≤ t x) : F x = b := by
    by_cases u : x ∈ range g
    · obtain ⟨z,rfl⟩ := u
      rw [eq]
      exact p.high (by rwa [e] at m)
    simp only [F,dite_eq_right u,ite_eq_right (not_le.mpr (zero_lt_one.trans_le m))]
  have all : range g ∪ {x | t x ≤ 0} ∪ {x | 1 ≤ t x} = univ := by
    apply eq_univ_of_forall
    intro x
    by_cases j : x ∈ g '' middle A
    · exact .inl (.inl (image_subset_range _ _ j))
    exact (o x j).imp_left fun m => .inr m
  have reg (x) (u : F x ≠ a) (v : F x ≠ b) : x ∈ g '' middle A := by
    by_contra n
    exact (o x n).elim (fun z => u (left _ z)) (fun z => v (right _ z))
  refine ⟨F,⟨?_,?_,?_⟩,eq⟩
  · rw [← continuousOn_univ,← all]
    have q : ContinuousOn F (range g) := on_image k.emb.isEmbedding
      (p.cont.congr fun z => (eq z).symm)
    have l : ContinuousOn F {x | t x ≤ 0} := continuousOn_const.congr left
    have r : ContinuousOn F {x | 1 ≤ t x} := continuousOn_const.congr right
    have s := isClosed_le c (continuous_const (y := (0:ℝ)))
    exact (q.union_of_isClosed l k.emb.isClosed_range s).union_of_isClosed r
      (k.emb.isClosed_range.union s) (isClosed_le continuous_const c)
  · intro y
    obtain ⟨z,rfl⟩ := p.onto y
    exact ⟨g z,eq z⟩
  intro y u v x w l r
  obtain ⟨z,m,rfl⟩ := reg x (l ▸ u) (l ▸ v)
  obtain ⟨z',m',rfl⟩ := reg w (r ▸ u) (r ▸ v)
  rw [eq] at l r
  exact congrArg g (p.inj m m' (l.trans r.symm))

theorem Collar.patch {F : X → Y} (k : Collar g) (act : ∀ z, F (g z) = f z)
    {z : A × I} (m : z ∈ middle A) (E : X ≃ₜ Y)
    (agree : ∀ᶠ t in 𝓝 z, E (g t) = f t) :
    ∀ᶠ y in 𝓝 (f z), F (E.symm y) = y := by
  have near : ∀ᶠ x in 𝓝 (g z), F x = E x := by
    have t : range g ∈ 𝓝 (g z) := mem_of_superset
      (k.op.mem_nhds (mem_image_of_mem _ m)) (image_subset_range _ _)
    rw [← nhdsWithin_eq_nhds.mpr t,← k.emb.isEmbedding.map_nhds_eq,eventually_map]
    exact agree.mono fun x e => (act x).trans e.symm
  have q : Tendsto E.symm (𝓝 (f z)) (𝓝 (g z)) :=
    (E.symm_apply_eq.mpr agree.self_of_nhds.symm) ▸ E.symm.continuous.tendsto (f z)
  filter_upwards [q.eventually near] with y h
  exact h.trans (E.apply_symm_apply _)

end
end Tame.Brown

end
