module

public import Intrexagon.EdgeElbow

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Edges
open Set Function Filter Topology Metric WeakSakuma NormedSpace Poly Transverse
noncomputable section
variable {K M : Set R3} {x y z u v a b p : R3}

def Wire (K : Set R3) := ∀ x ∈ K, ∃ a b, Elbow K x a b

def line (t : ℝ) : R3 := (0,0,t)

theorem wire {S D : Set R3} (h : Cross S D) : Wire (S ∩ D) := by
  intro x m
  obtain ⟨E,p,z,q⟩ := (h x m).chart
  have c : Continuous line := by unfold line; fun_prop
  have w : PL.Pieces line := by
    intro A _
    have t := Writes.const A (id : ℝ → ℝ) (0:ℝ)
    exact t.prod (t.prod (Writes.ident A id))
  have e : (E.symm ∘ line) 0 = x := E.symm_apply_eq.mpr z.symm
  have t := E.symm.continuous.comp c
  refine elbow_of_param t (E.symm.injective.comp (fun a b k => congrArg (fun z : R3 => z.2.2) k))
    (p.2.comp w c) e ?_ ?_
  · have a := t.tendsto 0
    rw [e] at a
    filter_upwards [a.eventually q] with y k
    rw [mem_inter_iff,k.1,k.2,comp_apply,E.apply_symm_apply]
    exact ⟨rfl,rfl⟩
  intro U r
  have a : Tendsto (fun y => (E y).2.2) (𝓝 x) (𝓝 0) := by
    have j := E.continuous.snd.snd.tendsto x
    rw [z] at j
    exact j
  filter_upwards [self_mem_nhdsWithin,q.filter_mono nhdsWithin_le_nhds,
    mem_nhdsWithin_of_mem_nhds (a r)] with y b k i
  have e : line (E y).2.2 = E y := Prod.ext (k.1.mp b.1).symm (Prod.ext (k.2.mp b.2).symm rfl)
  exact ⟨_,i,by rw [comp_apply,e,E.symm_apply_apply]⟩

structure Marked (K M : Set R3) : Prop where
  finite : M.Finite
  wire : Wire K
  cover : ∀ x ∈ K, ∃ a ∈ M, ∃ b ∈ M, a ≠ b ∧ segment ℝ a b ⊆ K ∧ x ∈ segment ℝ a b

theorem Wire.marked (h : Wire K) (c : IsCompact K) : ∃ M, Marked K M := by
  have g (x : K) : ∃ a b U, Elbow K x.val a b ∧ IsOpen U ∧ x.val ∈ U ∧
      U ∩ K ⊆ segment ℝ x.val a ∪ segment ℝ x.val b := by
    obtain ⟨a,b,q⟩ := h x.val x.property
    obtain ⟨V,v,r⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp q.cover
    obtain ⟨U,t,o,m⟩ := _root_.mem_nhds_iff.mp v
    exact ⟨a,b,U,q,o,m,fun y l => r ⟨t l.1,l.2⟩⟩
  choose f g U l o t w using g
  obtain ⟨s,v⟩ := c.elim_finite_subcover U o
    (fun x k => mem_iUnion.mpr ⟨⟨x,k⟩,t _⟩)
  let A := (s : Set K)
  have b : A.Finite := s.finite_toSet
  refine ⟨Subtype.val '' A ∪ (f '' A ∪ g '' A),⟨(b.image _).union ((b.image _).union (b.image _)),h,?_⟩⟩
  intro x k
  obtain ⟨i,j,u⟩ := mem_iUnion₂.mp (v k)
  have a : i ∈ A := j
  refine ⟨i.val,Or.inl (mem_image_of_mem _ a),?_⟩
  rcases w _ ⟨u,k⟩ with m|m
  · exact ⟨f i,Or.inr (Or.inl (mem_image_of_mem _ a)),(l _).left.symm,(l _).l,m⟩
  exact ⟨g i,Or.inr (Or.inr (mem_image_of_mem _ a)),(l _).right.symm,(l _).r,m⟩

end
end Tame.Edges

end
