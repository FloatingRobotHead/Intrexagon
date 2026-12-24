module

public import StrongAnchorCover
public import StrongCombine
public import StrongGridVisit

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box
open Set Topology Split Filter
noncomputable section
variable {K : Knot} {T : ℕ → PairLevel} {R : ℕ → ConeTest K}

theorem Series.obstruction (series : Series T R) (tiny : ArbitrarilySmall T)
    (adj : FixedCharts T R)
    (same : ∀ P I J b, PinnedCone T R P I J b → I = J)
    (remove : ∀ P I b, PinnedCone T R P I I b →
      ∃ a : ℝ, 0 < a ∧ ∀ m, (∀ j, T m j < a) →
        ∀ O : Set FourPoints, IsOpen O → (R m).B ∩ sectionBox I ⊆ O →
          ∃ Z, (R m).Removed Z ∧ (R m).B ∩ sectionBox I ⊆ interior Z ∧ Z ⊆ O) :
    False := by
  classical
  let s : Set (Set Space) := {I | ∃ P b, PinnedCone T R P I I b}
  have fin : s.Finite := by
    apply (series.marked 0).sections_finite.subset
    rintro I ⟨P,b,pin⟩
    obtain ⟨l,r,p,q⟩ := pin.ends 0 _ mem_connectedComponent
    exact ⟨P,pin.listed,pin.left,(b 0).val,(b 0).property,fun i => by
      fin_cases i <;> first | exact l | exact r | exact p | exact q⟩
  letI : Finite s := fin.to_subtype
  choose P b pin using fun i : s => i.property
  choose a ha loc using fun i : s => remove _ _ _ (pin i)
  have small : ∀ᶠ e : ℝ in 𝓝 0, ∀ i, e < a i := eventually_all.mpr (fun i => gt_mem_nhds (ha i))
  obtain ⟨e,pos,le⟩ := (eventually_mem_nhdsWithin.and
    (small.filter_mono (nhdsWithin_le_nhds (s := Ioi (0:ℝ))))).exists
  obtain ⟨m,low⟩ := tiny e pos
  let C (i : s) := (R m).B ∩ sectionBox i.val
  have cc (i) : IsCompact (C i) := (R m).bcompact.inter_right
    (sectionBox_compact (pin i).left (listed_closed (pin i).listed)).isClosed
  have dis : Pairwise (fun i j => Disjoint (C i) (C j)) := by
    intro i j ne
    apply disjoint_left.mpr
    rintro v ⟨hv,hi⟩ ⟨_,hj⟩
    have eq : P i = P j := (series.marked m).unique_plane (pin i).listed (pin j).listed hv
      (fun k => (pin i).left.on_plane (hi k)) (fun k => (pin j).left.on_plane (hj k))
    have right : SectionInterval K (P i) j.val := eq.symm ▸ (pin j).left
    exact (pin i).left.outside right (Subtype.val_injective.ne ne) (hi 0) (hj 0)
  obtain ⟨Z,cut,all⟩ := ConeTest.Removed.combine (R m) C cc dis
    (fun i => loc i m (fun j => (low j).trans (le i)))
  obtain ⟨L,fin,list,anchor⟩ := (series.marked m).strongPlanes
  letI : Finite L := fin.to_subtype
  have often : ∃ᶠ t : Finset ℕ in atTop, ∃ p : L, ∃ V ⊆ InSection K p.val,
      IsConnected V ∧ (V ∩ ((R m).B \ Z)).Nonempty ∧
        ∀ n ∈ t, (V ∩ (R n).winners).Nonempty := by
    refine Frequently.of_forall fun t => ?_
    obtain ⟨P,hp,V,sv,conn,visit,x,hx,hb,away⟩ :=
      strong_grid_visit series (insert m t) (Finset.mem_insert_self ..) adj cut
    exact ⟨⟨P,anchor P hp x hb (fun j => (sv hx j).2)⟩,V,sv,conn,⟨x,hx,hb,away⟩,
      fun n hn => visit n (Finset.mem_insert_of_mem hn)⟩
  obtain ⟨p,recur⟩ := frequently_exists.mp often
  let X := InSection K p.val
  letI : CompactSpace X := isCompact_iff_compactSpace.mp (section_compact (list p.property))
  let Q (H : Set FourPoints) := ConnectedComponents.mk '' ((Subtype.val : ↥X → _) ⁻¹' H)
  have compact {H} (h : IsClosed H) : IsCompact (Q H) :=
    (h.preimage continuous_subtype_val).isCompact.image ConnectedComponents.continuous_coe
  have meet (t : Finset ℕ) :
      (Q ((R m).B \ Z) ∩ ⋂ n ∈ t, Q ((R n).winners)).Nonempty := by
    obtain ⟨_,⟨V,sv,conn,⟨x,hx,hb⟩,visit⟩,large⟩ :=
      (recur.and_eventually (eventually_ge_atTop t)).exists
    refine ⟨_,⟨⟨x,sv hx⟩,hb,rfl⟩,mem_iInter₂.mpr ?_⟩
    intro n hn
    obtain ⟨y,hy,w⟩ := visit n (large hn)
    have inc := conn.2.subset_connectedComponentIn hx sv hy
    rw [connectedComponentIn_eq_image (sv hx)] at inc
    obtain ⟨z,hz,rfl⟩ := inc
    exact ⟨z,w,ConnectedComponents.coe_eq_coe'.mpr hz⟩
  obtain ⟨_,⟨x,⟨hb,away⟩,rfl⟩,hits⟩ := (compact cut.closed).inter_iInter_nonempty
    (fun n => Q ((R n).winners))
    (fun n => (compact (R n).winners_closed).isClosed) meet
  obtain ⟨I,J,b,pin,l,r,u,v⟩ := series.pin_witness tiny (list p.property) x.property (by
    intro n
    obtain ⟨z,hz,e⟩ := mem_iInter.mp hits n
    rw [connectedComponentIn_eq_image x.property]
    exact ⟨z.val,mem_image_of_mem _ (ConnectedComponents.coe_eq_coe'.mp e),hz⟩)
  obtain rfl := same _ _ _ _ pin
  exact away (interior_subset (all ⟨I,p.val,b,pin⟩ ⟨hb,fun i => by
    fin_cases i <;> first | exact l | exact r | exact u | exact v⟩))

end
end Tame.Ray.Box

end
