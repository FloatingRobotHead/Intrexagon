module

public import Intrexagon.AngularFace

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Angle
open Set Filter Topology Placed Chord Support
noncomputable section

variable {J : Camera} {K : Knot} {p t a b c d i j k x y z u v w r s L : ℝ} {D E F V : Set ℝ}
  {A B : Pt} {C H : Set Pt}
open Graph Level

variable {q : D} {w₀ : ThreeTimes} {X : Set ℝ}

theorem shadow_set (sp : SparsePlane J K p) (cv : Convex ℝ H) (n : (interior H).Nonempty)
    (wi : w₀.2.2 ∈ X)
    (zone : ∀ᶠ z in 𝓝 w₀, z.2.2 ∈ X → Obstructed J K p H z) :
    ∃ S ⊆ H \ interior H, IsCompact S ∧ IsTotallyDisconnected S ∧
      ∀ᶠ z in 𝓝 w₀, proj J K p z.2.1 = proj J K p z.1 → proj J K p z.1 ∈ S := by
  obtain ⟨A,a,B,b,u⟩ := mem_nhds_prod_iff.mp zone
  obtain ⟨E,e,F,m,d⟩ := mem_nhds_prod_iff.mp b
  have ok (i) (hi : i ∈ A) (j) (hj : j ∈ E) : Obstructed J K p H (i,j,w₀.2.2) :=
    u ⟨hi,d ⟨hj,mem_of_mem_nhds m⟩⟩ wi
  obtain ⟨l,r,_,c,s⟩ := exists_Icc_mem_subset_of_mem_nhds
    (isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr a))
  obtain ⟨y,z,_,g,h⟩ := exists_Icc_mem_subset_of_mem_nhds
    (isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr e))
  let P := proj J K p
  have i₀ := mem_of_mem_nhds a
  have j₀ := mem_of_mem_nhds e
  have ch : ContinuousOn P (Icc l r) :=
    fun i mi => (view_ct (ok i (interior_subset (s mi)) _ j₀).1.first).continuousWithinAt
  have ce : ContinuousOn P (Icc y z) :=
    fun j mj => (view_ct (ok _ i₀ j (interior_subset (h mj))).1.mid).continuousWithinAt
  let S := (P '' Icc l r) ∩ (P '' Icc y z)
  have part : S ⊆ (H \ interior H) ∩ weak J K p (ordinary J K p) := by
    rintro _ ⟨⟨i,mi,rfl⟩,j,mj,k⟩
    obtain ⟨t,w,b⟩ := ok i (interior_subset (s mi)) j (interior_subset (h mj))
    have bd : Bond J K p j i := ⟨t.mid,t.first,k,w⟩
    have bad : ¬ OrdinaryFull J K p j i := by
      intro all
      have high : ∀ᶠ x in 𝓝 i, proj J K p x ∈ H := by
        filter_upwards [mem_interior_iff_mem_nhds.mp (s mi)] with x q using (ok _ q _ j₀).1.in₁
      obtain ⟨x,q,o⟩ := ((full_entry all t.first cv n high).and_eventually
        (eventually_mem_set.mpr (mem_interior_iff_mem_nhds.mp (h mj)))).exists
      exact (ok _ i₀ x o).2.2 q
    exact ⟨⟨t.in₁,fun x => b (show P j ∈ interior H from k.symm ▸ x)⟩,j,t.ord',i,bd,bad,k⟩
  refine ⟨S,part.trans inter_subset_left,(isCompact_Icc.image_of_continuousOn ch).inter
    (isCompact_Icc.image_of_continuousOn ce),fun _ v => Thin.disconnected sp _
      (v.trans (part.trans inter_subset_right)),?_⟩
  filter_upwards [(continuous_fst.tendsto w₀).eventually (eventually_mem_set.mpr c),
    ((continuous_fst.comp continuous_snd).tendsto w₀).eventually (eventually_mem_set.mpr g)]
    with z x y eq using ⟨mem_image_of_mem _ x,_,y,eq⟩

theorem Viewing.variable (v : Viewing J K t D C) (u : Unconfined K D) (pD : p ∈ D)
    (sp : SparsePlane J K p) (cv : Convex ℝ H) (n : (interior H).Nonempty)
    (rt : Generic.Retest (Repeated K (Subtype.val : D → ℝ) X) q)
    (yes : Repeated K (Subtype.val : D → ℝ) X q w₀) (ne : K.curve q ≠ K.curve p)
    (zone : ∀ᶠ z in 𝓝 w₀, z.2.2 ∈ X → Obstructed J K p H z) : False := by
  obtain ⟨S,s,k,d,a⟩ := shadow_set sp cv n yes.1.2 zone
  obtain ⟨V,b,o,m⟩ := mem_nhds_iff.mp (zone.and a)
  have r (i : D) (w : ThreeTimes) (mw : w ∈ V) (z : Repeated K (Subtype.val : D → ℝ) X i w)
      (e : K.curve i ≠ K.curve p) :
      J.L (ray K p i) ≠ 0 ∧ proj J K p i ∈ S := by
    have diff := collapses (p := p) continuous_subtype_val (u.constrained v.faithful) cv n z (by
      filter_upwards [o.mem_nhds mw] with j h x
      have l := (b h).1 x
      exact ⟨l.1,l.2.2⟩)
    obtain ⟨y,g⟩ := coincide v.faithful z.1.1 ((b mw).1 z.1.2).1 diff
    exact ⟨(g e).1,(g e).2.symm ▸ (b mw).2 y⟩
  let M := {i : D | J.L (ray K p i) ≠ 0 → proj J K p i ∈ S}
  have c : Continuous (fun i : D => J.L (ray K p i)) :=
    (depth_ct J K p).comp continuous_subtype_val
  have cl : IsClosed M := by
    rw [← isOpen_compl_iff,isOpen_iff_mem_nhds]
    intro i mi
    obtain ⟨l,y⟩ := not_imp.mp mi
    have t := (proj_ct l).comp (continuous_subtype_val.continuousAt (x := i))
    filter_upwards [c.continuousAt.eventually_ne l,t (k.isClosed.isOpen_compl.mem_nhds y)]
      with j hj x using fun z => x (z hj)
  have l := rt w₀ yes _ (o.mem_nhds m) M cl fun i w mw y z => (r i w mw y (by
    intro e
    simp [ray,e] at z)).2
  exact v.no_shadow (q := q) pD cv n s k d
    (((eventually_mem_set.mpr l).and (c.continuousAt.eventually_ne (r q w₀ m yes ne).1)).mono
      fun _ g => ⟨g.2,g.1 g.2⟩)

end
end Tame.Angle

end
