module

public import Intrexagon.TightGraph

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Engulf
open Set Filter Topology Metric Flow Turn Stack
noncomputable section

structure Side (U : Set Z) (u : Z) : Prop where
  op : IsOpen U
  touch : u ∈ closure U
  close : ∀ D ∈ 𝓝 u, ∃ S, IsPathConnected S ∧ S ⊆ D ∩ U ∧
    ∀ᶠ x in 𝓝 u, x ∈ U → x ∈ S

def Overlap (U V : Set Z) (u : Z) := u ∈ closure (U ∩ V)

variable {U V S D : Set Z} {u : Z} {J : Z ≃ₜ Z}

theorem Side.pull (h : Side U (J u)) : Side (J ⁻¹' U) u := by
  refine ⟨h.op.preimage J.continuous,by rw [← J.preimage_closure]; exact h.touch,?_⟩
  intro D n
  have o : J.symm ⁻¹' D ∈ 𝓝 (J u) :=
    J.symm.continuous.continuousAt.preimage_mem_nhds (by simpa using n)
  obtain ⟨S,c,a,e⟩ := h.close _ o
  refine ⟨J.symm '' S,c.image J.symm.continuous,?_,?_⟩
  · rintro _ ⟨x,m,rfl⟩
    exact ⟨(a m).1,by simpa only [mem_preimage,J.apply_symm_apply] using (a m).2⟩
  filter_upwards [J.continuous.continuousAt.eventually e] with x t using fun z =>
    ⟨J x,t z,J.symm_apply_apply x⟩

def above : Set Z := {x | 0 < x.2}
def below : Set Z := {x | x.2 < 0}

theorem closure_above : closure above = belowᶜ := by
  change closure (Prod.snd ⁻¹' Ioi (0:ℝ) : Set Z) = _
  rw [← isOpenMap_snd.preimage_closure_eq_closure_preimage continuous_snd,closure_Ioi]
  ext; simp [below]

theorem closure_below : closure below = aboveᶜ := by
  change closure (Prod.snd ⁻¹' Iio (0:ℝ) : Set Z) = _
  rw [← isOpenMap_snd.preimage_closure_eq_closure_preimage continuous_snd,closure_Iio]
  ext; simp [above]

theorem side_convex (c : Convex ℝ U) (o : IsOpen U) (m : u ∈ closure U) : Side U u := by
  refine ⟨o,m,?_⟩
  intro D n
  obtain ⟨r,p,a⟩ := Metric.mem_nhds_iff.mp n
  exact ⟨ball u r ∩ U,((convex_ball u r).inter c).isPathConnected
    (mem_closure_iff.mp m _ isOpen_ball (mem_ball_self p)),inter_subset_inter a Subset.rfl,
    by filter_upwards [ball_mem_nhds u p] with _ x using fun y => ⟨x,y⟩⟩

theorem up_side (z : u.2 = 0) : Side above u :=
  side_convex (convex_halfSpace_gt (LinearMap.snd ℝ ℝ ℝ).isLinear 0)
    (isOpen_lt continuous_const continuous_snd)
    (by rw [closure_above]; simp [below,z])

theorem down_side (z : u.2 = 0) : Side below u :=
  side_convex (convex_halfSpace_lt (LinearMap.snd ℝ ℝ ℝ).isLinear 0)
    (isOpen_lt continuous_snd continuous_const)
    (by rw [closure_below]; simp [above,z])

theorem Side.port (a : Side U u) : Port U (closure U) u := by
  intro D n
  obtain ⟨S,c,q,e⟩ := a.close _ n
  obtain ⟨O,r,o,i⟩ := _root_.mem_nhds_iff.mp (show {x | x ∈ U → x ∈ S} ∈ 𝓝 u from e)
  have sub : O ∩ U ⊆ S := fun _ x => r x.1 x.2
  have t {x} (mx : x ∈ O) (z : x ∈ closure U) : x ∈ closure S :=
    closure_mono sub (o.inter_closure ⟨mx,z⟩)
  exact ⟨S,c,q,t i a.touch,by filter_upwards [o.mem_nhds i] with x m using t m⟩

theorem Side.star {s : Set (Set Z)} (fin : s.Finite) (sides : ∀ V ∈ s, Side V u)
    (root : U ∈ s) (links : ∀ V ∈ s, Overlap U V u) : Side (⋃₀ s) u := by
  have a := sides _ root
  refine ⟨isOpen_sUnion (fun V v => (sides V v).op),
    closure_mono (subset_sUnion_of_mem root) a.touch,?_⟩
  intro D n
  obtain ⟨S,c,b,e⟩ := a.close _ n
  obtain ⟨p,m⟩ := c.nonempty
  have sub : S ⊆ D ∩ ⋃₀ s := b.trans (inter_subset_inter Subset.rfl (subset_sUnion_of_mem root))
  let C := pathComponentIn (D ∩ ⋃₀ s) p
  refine ⟨C,isPathConnected_pathComponentIn (sub m),pathComponentIn_subset,?_⟩
  have all : ∀ᶠ x in 𝓝 u, ∀ V ∈ s, x ∈ V → x ∈ C := by
    apply (eventually_all_finite fin).mpr
    intro V v
    obtain ⟨T,d,f,g⟩ := (sides V v).close _ n
    obtain ⟨z,⟨l,h⟩,w,k⟩ := mem_closure_iff_nhds.mp (links _ v)
      {x | (x ∈ U → x ∈ S) ∧ (x ∈ V → x ∈ T)} (e.and g)
    have q : T ⊆ D ∩ ⋃₀ s := f.trans (inter_subset_inter Subset.rfl (subset_sUnion_of_mem v))
    have both := c.union d ⟨z,l w,h k⟩
    have r : S ∪ T ⊆ C := both.subset_pathComponentIn (Or.inl m) (union_subset sub q)
    exact g.mono fun _ t x => r (Or.inr (t x))
  filter_upwards [all] with x h
  rintro ⟨V,v,z⟩
  exact h V v z

end
end Tame.Engulf

end
