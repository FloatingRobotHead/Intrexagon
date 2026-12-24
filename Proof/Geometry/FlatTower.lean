module
public import FlatDescent

@[expose] public section
namespace WeakSakuma
open Set Topology Tower Function Radial
noncomputable section

namespace Presentation
variable {F : Domain → R3} {m : ℤ} {f : StandardDisk → R3} {R : ℝ}

set_option maxHeartbeats 2000000 in
theorem flat_tower_of_lines (P : Presentation F R) (cf : Continuous F)
    (poly : FlatCover (range (slope F m)) 1) (h : ProperMap F m f)
    (em : IsClosedEmbedding (slope F m)) (sub : range f ⊆ exterior F R)
    (top : ∀ H : P.Rise f, FlatSpan (P.e ∘ H.r.q) H.curve H.interiorSet) :
    FlatSpan id (slope F m) (F '' Tube)ᶜ := by
  obtain ⟨g,cg,down⟩ := P.coordinates h.cont sub
  obtain ⟨n,⟨L⟩⟩ := StarGraph.exists_of_three (K := P.K) (a := 1/8) cg
    (by norm_num) (by norm_num) P.dim
  let _ : CompactSpace ↥L.block := isCompact_iff_compactSpace.mp L.compact
  let _ : ContractibleSpace ↥L.block := L.contractible cg
  let l := L.graph ∘ diskBoundary
  have base (s) : P.e (L.stage.f (l s)) = slope F m s := (down _).trans (h.boundary s)
  have inj : Injective (L.stage.f ∘ l) := fun {s t} e =>
    em.injective ((base s).symm.trans ((congrArg P.e e).trans (base t)))
  have out (s) : L.stage.f (l s) ∉ P.openPart := by
    intro e
    exact e.2 ((base s).symm ▸ slope_in F m s)
  let C := coincidences (imageStage L.stage) L.cell
  have conn : ∀ i, IsPreconnected (C i) := L.cell_coincidences L.inter_preconnected
  have disk (B : Stage ↥L.block) (full : Full B) (tr : Tracks C B) (r : Projection L.stage B) :
      FlatSpan (P.e ∘ r.q) (B.f ∘ l) (regularPart r.q P.openPart) := by
    induction count : (alive C B).card using Nat.strong_induction_on generalizing B with
    | ind k ih =>
      by_cases next : ∃ p : ConnectedCover B.X, p.Two
      case neg =>
        exact top ⟨g,cg,down,n,L,B,⟨full,fun p two => next ⟨p,two⟩,tr⟩,r⟩
      obtain ⟨p,two⟩ := next
      obtain ⟨w,cw,proj⟩ := contractible_lift p.cov p.onto B.f B.cf
      let W : Stage ↥L.block := { X := p.E, f := w, cf := cw }
      let A := imageStage W
      let rise : Ascent B A :=
        ⟨p,Subtype.val,continuous_subtype_val,Subtype.val_injective,proj,full⟩
      let v : A.X → B.X := p.q ∘ Subtype.val
      have cv : Continuous v := p.cov.continuous.comp continuous_subtype_val
      let s : Projection L.stage A := ⟨r.q ∘ v,r.cont.comp cv,
        fun x => (congrArg r.q (proj x)).trans (r.proj x)⟩
      obtain ⟨d,ed,bd,od,fd⟩ := ih _ ((tr.decrease conn rise).trans_eq count) A
        (imageStage_full W) (tr.up conn rise) s rfl
      have li := L.locally_injective full tr r
      have reg := regularPart_down r.cont li cv P.openPart
      have eu : IsClosedEmbedding (Subtype.val : A.X → p.E) :=
        (isCompact_range cw).isClosed.isClosedEmbedding_subtypeVal
      let up : Upstairs p (B.f ∘ l) (regularPart r.q P.openPart) := {
        d := Subtype.val ∘ d
        emb := eu.comp ed
        edge := fun z => (congrArg v (bd z)).trans (proj _)
        inside := fun z hz => reg (od z hz) }
      obtain ⟨ia,oa⟩ := rim_at_level r l P.openPart inj out
      have rim : (P.e ∘ r.q) ∘ (B.f ∘ l) = slope F m := funext fun z =>
        (congrArg P.e (r.proj (l z))).trans (base z)
      have loc : IsLocalHomeomorphOn (P.e ∘ r.q) (regularPart r.q P.openPart) :=
        (P.euclidean cf).comp (fun _ h => h.2) (fun _ h => h.1)
      exact flat_step (q := P.e ∘ r.q) up two (P.emb.continuous.comp r.cont)
        (li.comp_left P.emb.injective) loc (regularPart_open r.cont (P.op cf)) ia oa
        (by rw [rim]; exact poly) fd
  let r : Projection L.stage (imageStage L.stage) :=
    ⟨Subtype.val,continuous_subtype_val,fun _ => rfl⟩
  obtain ⟨d,ed,bd,od,fd⟩ := disk _ (imageStage_full _) (tracks_initial _ _ L.cell_cover) r
  have eg : IsEmbedding (P.e ∘ r.q) := P.emb.comp IsEmbedding.subtypeVal
  refine ⟨P.e ∘ r.q ∘ d,(eg.comp ed.isEmbedding).continuous.isClosedEmbedding
    (eg.injective.comp ed.injective),?_,fun z hz => (od z hz).1.2,fd⟩
  intro s
  exact (congrArg (P.e ∘ r.q) (bd s)).trans (base s)

end Presentation
end
end WeakSakuma
end
