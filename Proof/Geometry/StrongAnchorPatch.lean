module

public import StrongAnchorPatchDef

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box
open Set Topology Split Lift Model Metric
noncomputable section
variable {K : Knot} {D : ConeTest K} {P I : Set Space}

theorem Marked.plane_neighborhood (h : Marked D) (hp : P ∈ Support.planes K) :
    ∃ N : Set FourPoints, IsOpen N ∧ InPlane P ⊆ N ∧
      ∀ v ∈ D.B ∩ N, v ∈ InSection K P := by
  obtain ⟨L,fin,sub,all⟩ := h.strongPlanes
  let C := ⋃ Q ∈ L \ {P}, D.B ∩ InPlane Q
  have cl : IsClosed C := by
    apply fin.diff.isClosed_biUnion
    intro Q hq
    apply D.bcompact.isClosed.inter
    rw [InPlane,ofPred_forall]
    exact isClosed_iInter fun i => (listed_closed (sub hq.1)).preimage (continuous_apply i)
  refine ⟨Cᶜ,cl.isOpen_compl,?_,?_⟩
  · intro v pv bad
    obtain ⟨Q,⟨hq,ne⟩,hv,qv⟩ := mem_iUnion₂.mp bad
    exact ne (h.unique_plane (sub hq) hp hv qv pv)
  rintro v ⟨hv,out⟩
  obtain ⟨Q,hq,qv⟩ := covered_iff.mp (h.covered hv)
  have eq : Q = P := by_contra fun ne =>
    out (mem_iUnion₂.mpr ⟨Q,⟨all Q hq v hv qv,ne⟩,hv,qv⟩)
  subst Q
  obtain ⟨x,_,rfl⟩ := hv
  exact fun i => ⟨vertices_mem _ _ _ _,qv i⟩

private theorem cuts_constant {V : Set Space} (op : IsOpen V)
    (bd : ∀ y ∈ closure V, y ∈ range K.curve → y ∉ V → y ∉ P)
    {C : Set FourPoints} (sub : C ⊆ InSection K P) (conn : IsConnected C)
    {v : FourPoints} (hc : v ∈ C) (mem : ∀ j, v j ∈ V) :
    ∀ w ∈ C, ∀ j, w j ∈ V := by
  intro w hw j
  let Y := (fun v : FourPoints => v j) '' C
  have pc : IsPreconnected Y := conn.2.image _ (continuous_apply j).continuousOn
  by_contra bad
  have cover : Y ⊆ closure V ∪ Vᶜ := fun y _ =>
    (em (y ∈ V)).imp_left fun hy => subset_closure hy
  obtain ⟨y,⟨x,hx,rfl⟩,cl,out⟩ := isPreconnected_closed_iff.mp pc _ _ isClosed_closure
    op.isClosed_compl cover ⟨v j,mem_image_of_mem _ hc,subset_closure (mem j)⟩
      ⟨w j,mem_image_of_mem _ hw,bad⟩
  exact bd _ cl (sub hx j).1 out (sub hx j).2

theorem Marked.patch (h : Marked D) (hp : P ∈ Support.planes K) (hi : SectionInterval K P I)
    {U O F : Set FourPoints} (op : IsOpen U) (inc : sectionBox I ⊆ U)
    (oo : IsOpen O) (cf : IsCompact F) (fo : F ⊆ O) (base : D.B ∩ sectionBox I ⊆ interior F) :
    ∃ S : Set Space, IsOpen S ∧ I ⊆ S ∧ ∀ V : Set Space, IsOpen V → I ⊆ V → closure V ⊆ S →
      (∀ y ∈ closure V, y ∈ range K.curve → y ∉ V → y ∉ P) →
        ∃ Z α, AnchorPatch D P I V (interior F) (U ∩ O) Z α := by
  obtain ⟨N,oN,pn,plane⟩ := h.plane_neighborhood hp
  have w := (op.inter oN).inter (isOpen_interior (s := F) |>.union D.bcompact.isClosed.isOpen_compl)
  obtain ⟨δ,pos,near⟩ := (sectionBox_compact hi (listed_closed hp)).exists_thickening_subset_open
    w fun v hv => ⟨⟨inc hv,pn (fun j => hi.on_plane (hv j))⟩,
      or_iff_not_imp_right.mpr fun h => base ⟨not_not.mp h,hv⟩⟩
  refine ⟨thickening δ I,isOpen_thickening,self_subset_thickening pos I,?_⟩
  intro V ov iv vs bd
  have close (v : FourPoints) (m : ∀ j, v j ∈ closure V) : v ∈ (U ∩ N) ∩ (interior F ∪ D.Bᶜ) := by
    choose y hy sm using fun j => mem_thickening_iff.mp (vs (m j))
    exact near (mem_thickening_iff.mpr ⟨y,hy,(dist_pi_lt_iff pos).mpr sm⟩)
  let T := F ∩ sectionBox (closure V)
  have ct : IsCompact T := by
    apply cf.inter_right
    rw [sectionBox,ofPred_forall]
    exact isClosed_iInter fun i => isClosed_closure.preimage (continuous_apply i)
  let B := (range K.curve ∩ P) \ V
  have closed : IsClosed B := ((knot_compact K).isClosed.inter (listed_closed hp)).sdiff ov
  let R := (⋃ j : Fin 4, (fun v : FourPoints => v j) ⁻¹' B)ᶜ
  have oR : IsOpen R :=
    (isClosed_iUnion_of_finite fun j => closed.preimage (continuous_apply j)).isOpen_compl
  have sub : T ⊆ ((U ∩ N) ∩ O) ∩ R := by
    intro v hv
    refine ⟨⟨(close v hv.2).1,fo hv.1⟩,?_⟩
    intro bad
    obtain ⟨j,⟨hy,hp'⟩,out⟩ := mem_iUnion.mp bad
    exact bd _ (hv.2 j) hy out hp'
  obtain ⟨Z,cZ,tZ,zsub⟩ := exists_compact_between ct (((op.inter oN).inter oo).inter oR) sub
  obtain ⟨α,zα,oα,unit⟩ := exists_continuous_zero_one_of_isClosed
    (isOpen_interior (s := Z)).isClosed_compl ct.isClosed
    (disjoint_left.mpr fun _ out ht => out (tZ ht))
  have inside (v : FourPoints) (m : v ∈ D.B) (mem : ∀ j, v j ∈ V) : v ∈ interior Z := by
    have keep : ∀ j, v j ∈ closure V := fun j => subset_closure (mem j)
    exact tZ ⟨interior_subset ((close v keep).2.resolve_right (fun h => h m)),keep⟩
  have clear (v) (hz : v ∈ Z) (j) (rng : v j ∈ range K.curve) (out : v j ∉ V) (pl : v j ∈ P) :
      False := (zsub hz).2 (mem_iUnion.mpr ⟨j,⟨rng,pl⟩,out⟩)
  have on {v} (hv : v ∈ D.B ∩ Z) : v ∈ InSection K P :=
    plane v ⟨hv.1,(zsub hv.2).1.1.2⟩
  have good {v} (hv : v ∈ D.B ∩ Z) (j) : v j ∈ V :=
    by_contra fun out => clear v hv.2 j (on hv j).1 out (on hv j).2
  refine ⟨Z,α,cZ,fun _ hz => ⟨(zsub hz).1.1.1,(zsub hz).1.2⟩,α.continuous,unit,
    fun _ out => zα (fun hi => out (interior_subset hi)),?_,clear,?_,?_⟩
  · exact fun _ hv m => oα ⟨interior_subset hv,fun j => subset_closure (m j)⟩
  · exact fun v hv => inside v hv.1 (fun j => iv (hv.2 j))
  rintro Q hQ C sub conn ⟨v,hc,hv⟩
  have eq := h.unique_plane hQ hp hv.1 (fun j => (sub hc j).2) (fun j => (on hv j).2)
  subst Q
  exact disjoint_left.mpr fun w hw h' => h'.2 <|
    interior_subset (inside w h'.1 (cuts_constant ov bd sub conn hc (good hv) w hw))

end
end Tame.Ray.Box

end
