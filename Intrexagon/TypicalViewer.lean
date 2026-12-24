module

public import Intrexagon.RationalFrame

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Graph
open Set Filter Topology Placed Chord Support
open scoped NNReal
noncomputable section

variable {J : Camera} {K : Knot} {p i j a b : ℝ} {S T D : Set ℝ}
  {Y : Type} [MetricSpace Y] {ξ : Y → ℝ} {r : Y}

theorem common_look (J : Camera) (K : Knot) (p a : ℝ) (S T : Set ℝ) (nz : b ≠ 0) :
    common (look J a b) K p S T = shear a b '' common J K p S T := by
  have e : pairs (look J a b) K p S T = pairs J K p S T := by
    ext w
    simp only [pairs,mem_inter_iff,mem_ofPred_eq,proj_look,(undo a nz).injective.eq_iff]
  simp only [common,e,image_image,proj_look]

theorem unframe (nz : b ≠ 0)
    (c : IsCompact (common (look J a b) K p S T))
    (d : IsTotallyDisconnected (common (look J a b) K p S T)) :
    IsCompact (common J K p S T) ∧ IsTotallyDisconnected (common J K p S T) := by
  rw [common_look J K p a S T nz] at c d
  refine ⟨?_,isTotallyDisconnected_of_image (cont_shear _ _).continuousOn (undo a nz).injective d⟩
  have cc := c.image (show Continuous (unshear a b) by unfold unshear; fun_prop)
  simpa only [image_image,undo a nz _,image_id'] using cc

theorem patch_inside (hi : front J K p i) (hj : front J K p j)
    (ne : alt J K p i ≠ alt J K p j) (md : D ∈ 𝓝 i) {n : ℕ}
    (bd : ∀ᶠ w : Marks in 𝓝 (i,j), ConeBound J K p n w.1 w.2) :
    ∃ A B : BoxCode, times A ∈ 𝓝 i ∧ times B ∈ 𝓝 j ∧ times A ⊆ D ∧
      Patch J K p n (times A) (times B) := by
  obtain ⟨l,x,_⟩ := hi.near tendsto_const_nhds (continuous_fst.tendsto (i,j))
  obtain ⟨r,y,_⟩ := hj.near tendsto_const_nhds (continuous_snd.tendsto (i,j))
  have e : ∀ᶠ w : Marks in 𝓝 (i,j), w.1 ∈ D ∧ front J K p w.1 ∧ front J K p w.2 ∧
      alt J K p w.1 ≠ alt J K p w.2 ∧ ConeBound J K p n w.1 w.2 := by
    filter_upwards [(continuous_fst.tendsto (i,j)).eventually md,l,r,
      (x.sub y).eventually_ne (sub_ne_zero.mpr ne),bd] with w d u v z t
    exact ⟨d,u,v,sub_ne_zero.mp z,t⟩
  obtain ⟨U,mu,V,mv,good⟩ := mem_nhds_prod_iff.mp e
  obtain ⟨A,ia,sa⟩ := inner_box mu
  obtain ⟨B,jb,sb⟩ := inner_box mv
  have ma := mem_of_mem_nhds ia
  have mb := mem_of_mem_nhds jb
  have su := sa.trans interior_subset
  have sv := sb.trans interior_subset
  have g (x) (u : x ∈ U) (y) (v : y ∈ V) := good (show (x,y) ∈ U ×ˢ V from ⟨u,v⟩)
  refine ⟨A,B,ia,jb,fun _ m => (g _ (su m) _ (sv mb)).1,
    isCompact_Icc,isCompact_Icc,fun _ m => (g _ (su m) _ (sv mb)).2.1,
    fun _ m => (g _ (su ma) _ (sv m)).2.2.1,fun _ m _ k => (g _ (su m) _ (sv k)).2.2.2.1,?_,?_⟩
  · intro x m
    filter_upwards [mem_interior_iff_mem_nhds.mp (sa m)] with u f y k
    simpa using (g _ f _ (sv k)).2.2.2.2
  intro y m
  filter_upwards [mem_interior_iff_mem_nhds.mp (sb m)] with v f x k
  simpa using (g _ (su k) _ f).2.2.2.2

structure Typical (J : Camera) (K : Knot) (ξ : Y → ℝ) (r : Y) : Prop where
  move : TwoSecants (K.curve ∘ ξ) r
  plane : Stays K (K.curve ∘ ξ) r
  cone : ∀ a b : ℚ, regular (look J a b) K ξ r

theorem typical [SecondCountableTopology Y] (J : Camera) (c : Continuous ξ)
    (l : EscapesLines (K.curve ∘ ξ)) : ∀ᶠ r in residual Y, Typical J K ξ r := by
  have R : ∀ᶠ r in residual Y, ∀ a b : ℚ, regular (look J a b) K ξ r :=
    eventually_countable_forall.mpr fun a => eventually_countable_forall.mpr fun b =>
      regular_generic _ _ c
  filter_upwards [two_secants l (K.continuous.comp c),stays K (K.continuous.comp c),R]
    with r u v w
  exact ⟨u,v,w⟩

theorem Typical.box (h : Typical J K ξ r) (f : Faithful J) (c : Continuous ξ)
    (hi : front J K (ξ r) i) (hj : front J K (ξ r) j)
    (same : proj J K (ξ r) i = proj J K (ξ r) j) (ne : alt J K (ξ r) i ≠ alt J K (ξ r) j)
    (weak : ¬ OrdinaryFull J K (ξ r) i j)
    (md : D ∈ 𝓝 i) (away : ∀ a b : ℚ, (b:ℝ) ≠ 0 → ∀ S ⊆ D, Avoids (look J a b) K (ξ r) S) :
    ∃ A B : BoxCode, let Q := common J K (ξ r) (times A) (times B)
                     proj J K (ξ r) i ∈ Q ∧ IsCompact Q ∧ IsTotallyDisconnected Q := by
  obtain ⟨a,b,n,nz,bd⟩ := rational_test hi hj same weak
  obtain ⟨A,B,ia,jb,sa,p⟩ := patch_inside (J := look J a b) hi hj ne md bd
  exact ⟨A,B,⟨(i,j),⟨⟨mem_of_mem_nhds ia,mem_of_mem_nhds jb⟩,same⟩,rfl⟩,unframe (J := J) nz p.common_compact
    (p.disconnected (faithful_look f a nz) h.move c (h.cone a b n A B p) (away a b nz _ sa))⟩

end
end Tame.Graph

end
