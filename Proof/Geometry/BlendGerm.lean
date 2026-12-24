module
public import BlendField
public import FlatLocal
public import FieldExist

@[expose] public section
namespace WeakSakuma.Position
open Set Function Topology Tower Filter
noncomputable section
variable {V X : Type} [Fintype V] [TopologicalSpace X] [T2Space X] {K : Tower.Complex V}
  {U : Set X} {q : X → R3} {f : StandardDisk → X} {v : V → R3}
  {e : StandardDisk ≃ₜ ↥K.points} {W : Set V} {u : Orientation V}
  {D : Decomposition K v W (doubleCoords e f)} {G : Coords V → Coords V}

omit [T2Space X] in
theorem Decomposition.Field.flat_germ (h : D.Field u G) (inj : u.Coherent K)
    (lin : ∀ z, q (f z) = affine v (e z))
    {γ η : T → StandardDisk} (C : CappedPair f U γ η) :
    ∃ g : ProjectedGerm q f γ η, FlatAxes g.k := by
  letI : Fintype (Pieces K (doubleCoords e f)) := Fintype.ofFinite _
  obtain ⟨L,cL,zero,paste⟩ := paste_blend D.a D.b D.cover D.ne D.meet G
  have law : D.Blended G L := paste
  obtain ⟨δ,small,near⟩ := ((h.shift law).and (blend_local D.a D.b D.cover D.meet
    (fun x => combine v x.1) (fun x => combine v (G x).1) (fun x => combine v (G x).2)
    h.mixed (h.turn inj))).exists
  have local' := near (clippedTube v δ L) (law.form δ)
  let r := signedLevel
  have cr : Continuous r := continuous_subtype_val.sub continuous_const
  have ir : Injective r := fun _ _ h => Subtype.ext (sub_left_inj.mp h)
  have rh : r halfLevel = 0 := sub_self _
  let x (s) := pairCoords e (γ s,η s)
  have cx : Continuous x := (e.continuous.comp C.emb.continuous).subtype_val.prodMk
    (e.continuous.comp C.cont).subtype_val
  have ix : Injective x := fun s t h =>
    C.emb.injective (e.injective (Subtype.ext (congrArg Prod.fst h)))
  have mem (s) : x s ∈ doubleCoords e f :=
    ⟨(γ s,η s),⟨fun h => disjoint_left.mp C.dis (mem_range_self s) ⟨s,h.symm⟩,(C.agree s).symm⟩,rfl⟩
  have cg : Continuous (L ∘ Prod.map x r) :=
    cL.comp_continuous (cx.prodMap cr) (fun p => ⟨mem p.1,signedLevel_mem p.2⟩)
  let A (p : T × I) : ↥K.points :=
    ⟨(x p.1).1 + δ • (L (x p.1,r p.2)).1,(small _ (mem p.1) _ (signedLevel_mem p.2)).1⟩
  let B (p : T × I) : ↥K.points :=
    ⟨(x p.1).2 + δ • (L (x p.1,r p.2)).2,(small _ (mem p.1) _ (signedLevel_mem p.2)).2⟩
  have ca : Continuous A := ((cx.fst.comp continuous_fst).add
    ((continuous_const_smul δ).comp cg.fst)).subtype_mk _
  have cb : Continuous B := ((cx.snd.comp continuous_fst).add
    ((continuous_const_smul δ).comp cg.snd)).subtype_mk _
  have left (s) : (e.symm ∘ A) (s,halfLevel) = γ s := by
    apply e.injective
    rw [comp_apply,e.apply_symm_apply]
    exact Subtype.ext (by simp only [A,rh,zero _ (mem s),Prod.fst_zero,smul_zero,add_zero]; rfl)
  have right (s) : (e.symm ∘ B) (s,halfLevel) = η s := by
    apply e.injective
    rw [comp_apply,e.apply_symm_apply]
    exact Subtype.ext (by simp only [B,rh,zero _ (mem s),Prod.snd_zero,smul_zero,add_zero]; rfl)
  let w := Prod.map x (Prod.map r r)
  have cw : Continuous w := cx.prodMap (cr.prodMap cr)
  have iw : Injective w := ix.prodMap (ir.prodMap ir)
  have cv : Continuous (combine v) :=
    continuous_finsetSum _ (fun i _ => (continuous_apply i).smul continuous_const)
  have ck : Continuous (clippedTube v δ L ∘ w) :=
    ((cv.comp (cx.fst.comp continuous_fst)).add
      ((continuous_const_smul δ).comp (cv.comp (cg.fst.comp (continuous_fst.prodMk continuous_snd.fst))))).add
      ((continuous_const_smul δ).comp (cv.comp (cg.snd.comp (continuous_fst.prodMk continuous_snd.snd))))
  have cz : combine v (0 : V → ℝ) = 0 := by simp [combine]
  refine ⟨⟨e.symm ∘ A,e.symm ∘ B,e.symm.continuous.comp ca,e.symm.continuous.comp cb,
    left,right,
    clippedTube v δ L ∘ w,ck,?_,?_,?_⟩,law.flat_axes δ x mem⟩
  · intro s t
    simp only [comp_apply,lin,e.apply_symm_apply]
    change combine v (x s).1 + δ • combine v (L (x s,r t)).1 + δ •
      combine v (L (x s,r halfLevel)).2 = combine v ((x s).1 + δ • (L (x s,r t)).1)
    rw [rh,zero _ (mem s),Prod.snd_zero,cz,smul_zero,add_zero,motion_combine]
  · intro s t
    have eq : combine v (x s).1 = combine v (x s).2 :=
      (lin (γ s)).symm.trans ((congrArg q (C.agree s).symm).trans (lin (η s)))
    simp only [comp_apply,lin,e.apply_symm_apply]
    change combine v (x s).1 + δ • combine v (L (x s,r halfLevel)).1 + δ •
      combine v (L (x s,r t)).2 = combine v ((x s).2 + δ • (L (x s,r t)).2)
    rw [rh,zero _ (mem s),Prod.fst_zero,cz,smul_zero,add_zero,eq,motion_combine]
  intro s
  obtain ⟨O,ho,inj⟩ := local' _ (mem s)
  have hh : w (s,halfLevel,halfLevel) = (x s,0,0) := by
    change (x s,r halfLevel,r halfLevel) = _
    rw [rh]
  rw [← hh] at ho
  refine ⟨w ⁻¹' O,cw.continuousAt.preimage_mem_nhds ho,?_⟩
  exact fun a ha b hb h => iw (inj (show w a ∈ _ from ⟨ha,mem a.1⟩)
    (show w b ∈ _ from ⟨hb,mem b.1⟩) h)

end
end WeakSakuma.Position
end
