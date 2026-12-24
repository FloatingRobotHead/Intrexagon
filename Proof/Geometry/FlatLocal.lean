module

public import AffineLift
public import ThinBand
public import PatchAvoid

@[expose] public section
namespace WeakSakuma
open Set Function Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] [T2Space X] {f : StandardDisk → X} {q : X → R3}
    {γ η : T → StandardDisk} {U : Set X}

private theorem lift_axis (loc : IsLocallyInjective q) (cf : Continuous f)
    {b : T × I → StandardDisk} (cb : Continuous b)
    {a : T × I → X} (ea : IsEmbedding a)
    (agree : a (0,halfLevel) = f (b (0,halfLevel)))
    (proj : ∀ s t, q (a (s,t)) = q (f (b (s,t)))) :
    IsEmbedding b ∧ ∀ s t, a (s,t) = f (b (s,t)) := by
  have e : a = f ∘ b := (T2Space.isSeparatedMap q).eq_of_comp_eq loc
    ea.continuous (cf.comp cb) (funext fun z => proj z.1 z.2) _ agree
  have inj : Injective b := fun x y h => ea.injective (by rw [e,comp_apply,comp_apply,h])
  exact ⟨(cb.isClosedEmbedding inj).isEmbedding,fun s t => congrFun e (s,t)⟩

open ThinBand in
private theorem thin_affine {γ : T → StandardDisk} {b : T × I → StandardDisk}
    (eb : IsEmbedding b) (center : range (fun s => b (s,halfLevel)) = range γ)
    (cap : ∃ d : StandardDisk → StandardDisk, IsClosedEmbedding d ∧
      ∀ s, d (diskBoundary s) = γ s) :
    ∃ (B : OneBand γ) (r : I → I), IsEmbedding r ∧ r halfLevel = halfLevel ∧
      AffineLevel r ∧ (∀ s t, B.band (s,t) = b (s,r t)) := by
  obtain ⟨d,ed,bd⟩ := cap
  have seam : range (fun s => b (s,halfLevel)) = range (d ∘ diskBoundary) := by
    rw [show d ∘ diskBoundary = γ from funext bd,center]
  rcases band_side eb ed.isEmbedding seam with left|right
  · obtain ⟨B,h⟩ := ThinBand.directed eb center ed.isEmbedding bd left
    exact ⟨B,mid,mid_emb,mid_center,squeeze_affine _,h⟩
  let a : T × I → StandardDisk := b ∘ Prod.map id unitInterval.symm
  have flip : IsEmbedding unitInterval.symm := unitInterval.symmHomeomorph.isEmbedding
  have ea : IsEmbedding a := eb.comp (IsEmbedding.id.prodMap flip)
  have fix : unitInterval.symm halfLevel = halfLevel := by
    ext
    norm_num [unitInterval.coe_symm_eq,halfLevel]
  have ca : range (fun s => a (s,halfLevel)) = range γ := by
    change range (fun s => b (s,unitInterval.symm halfLevel)) = _
    rw [fix,center]
  have off (s : T) (t : I) (h : t < halfLevel) : a (s,t) ∉ range d := by
    have lt := unitInterval.strictAnti_symm h
    rw [fix] at lt
    exact right _ _ lt
  obtain ⟨B,h⟩ := ThinBand.directed ea ca ed.isEmbedding bd off
  refine ⟨B,unitInterval.symm ∘ mid,flip.comp mid_emb,?_,?_,h⟩
  · rw [comp_apply,mid_center,fix]
  have a : AffineLevel unitInterval.symm :=
    ⟨1,-1,fun t => by simp [unitInterval.coe_symm_eq,sub_eq_add_neg]⟩
  exact a.comp (squeeze_affine _)

private theorem thin_axis {γ : T → StandardDisk} {b : T × I → StandardDisk}
    (eb : IsEmbedding b) (center : range (fun s => b (s,halfLevel)) = range γ)
    (cap : ∃ d : StandardDisk → StandardDisk, IsClosedEmbedding d ∧
      ∀ s, d (diskBoundary s) = γ s)
    {r : I → I} (er : IsEmbedding r) (fix : r halfLevel = halfLevel) :
    ∃ (B : OneBand γ) (p : I → I), IsEmbedding p ∧ AffineLevel p ∧ p halfLevel = halfLevel ∧
      ∀ s t, B.band (s,t) = b (s,r (p t)) := by
  have e : IsEmbedding (b ∘ Prod.map id r) := eb.comp (IsEmbedding.id.prodMap er)
  have c : range (fun s => (b ∘ Prod.map id r) (s,halfLevel)) = range γ := by
    change range (fun s => b (s,r halfLevel)) = _
    rw [fix,center]
  obtain ⟨B,p,ep,hp,ap,eq⟩ := thin_affine e c cap
  exact ⟨B,p,ep,ap,hp,eq⟩

theorem ProjectedGerm.flat_local (G : ProjectedGerm q f γ η) (flat : FlatAxes G.k)
    (home : IsLocalHomeomorphOn q U) (op : IsOpen U) (loc : IsLocallyInjective q)
    (cf : Continuous f) (two : AtMostTwo f) (pair : CappedPair f U γ η)
    (W : Set X) (ow : IsOpen W) (sw : range (f ∘ γ) ⊆ W) :
    ∃ g : LocalCrossing f U γ η, range g.chart ⊆ W ∧
      ∀ b : Bool, FlatCover (range (fun p : T × I =>
        q (g.box b (p.1,Crossing.lo p.2,Crossing.hi p.2)))) 2 := by
  obtain ⟨w,J,ew,aw,wh,ej,mid,proj⟩ := G.affine_lift home op pair.projected pair.inside
  let A := G.A ∘ Prod.map (id : T → T) w
  let B := G.B ∘ Prod.map (id : T → T) w
  have ca (s) : A (s,halfLevel) = γ s := by
    change G.A (s,w halfLevel) = _
    rw [wh,G.start]
  have cb (s) : B (s,halfLevel) = η s := by
    change G.B (s,w halfLevel) = _
    rw [wh,G.other]
  have cw := continuous_id (X:=T) |>.prodMap ew.continuous
  obtain ⟨ea,hor⟩ := lift_axis loc cf (b:=A) (G.ca.comp cw)
    (ej.comp (IsEmbedding.id.prodMap (isEmbedding_prodMkLeft halfLevel)))
    ((mid 0).trans (congrArg f (ca 0).symm))
    (fun s u => by change q (J (s,u,halfLevel)) = _; rw [proj,wh,G.hor]; rfl)
  obtain ⟨eb,vert⟩ := lift_axis loc cf (b:=B) (G.cb.comp cw)
    (ej.comp (IsEmbedding.id.prodMap (isEmbedding_prodMkRight halfLevel)))
    ((mid 0).trans ((pair.agree 0).symm.trans (congrArg f (cb 0).symm)))
    (fun s v => by change q (J (s,halfLevel,v)) = _; rw [proj,wh,G.vert]; rfl)
  obtain ⟨V,ov,sv,axes⟩ := pair.clear_axes cf two ej ea eb ca cb hor vert
  have center (s) : (s,halfLevel,halfLevel) ∈ J ⁻¹' (V ∩ U ∩ W) := by
    have m : J (s,halfLevel,halfLevel) ∈ range (f ∘ γ) := ⟨s,(mid s).symm⟩
    exact ⟨⟨sv m,pair.inside m⟩,sw m⟩
  obtain ⟨r,er,ar,fix,small⟩ := shrink_affine (((ov.inter op).inter ow).preimage ej.continuous) center
  obtain ⟨L,p,ep,ap,hp,l⟩ := thin_axis ea (congrArg range (funext ca)) pair.cap er fix
  obtain ⟨R,d,ed,ad,hd,k⟩ := thin_axis eb (congrArg range (funext cb)) pair.other er fix
  let j := J ∘ Prod.map id (Prod.map (r ∘ p) (r ∘ d))
  have emb : IsEmbedding j := ej.comp (IsEmbedding.id.prodMap ((er.comp ep).prodMap (er.comp ed)))
  have h (s u) : j (s,u,halfLevel) = f (L.band (s,u)) := by
    change J (s,r (p u),r (d halfLevel)) = _
    rw [hd,fix,l]
    exact hor s _
  have v (s t) : j (s,halfLevel,t) = f (R.band (s,t)) := by
    change J (s,r (p halfLevel),r (d t)) = _
    rw [hp,fix,k]
    exact vert s _
  have sub (s u v) : j (s,u,v) ∈ V ∩ U ∩ W := small s (p u) (d v)
  have axis (s u v) (h : j (s,u,v) ∈ range f) : u = halfLevel ∨ v = halfLevel := by
    rcases axes s (r (p u)) (r (d v)) (sub s u v).1.1 h with x|y
    · exact Or.inl (ep.injective (er.injective (by rw [x,hp,fix])))
    exact Or.inr (ed.injective (er.injective (by rw [y,hd,fix])))
  let g : LocalCrossing f U γ η := ⟨L,R,j,emb,h,v,fun s u v _ _ _ _ => axis s u v,
    range_subset_iff.mpr fun z => (sub z.1 z.2.1 z.2.2).1.2⟩
  refine ⟨g,range_subset_iff.mpr (fun z => (sub z.1 z.2.1 z.2.2).2),FlatAxes.strips g ?_⟩
  have eq : q ∘ g.chart = fun z : T × I × I =>
      G.k (z.1,w (r (p z.2.1)),w (r (d z.2.2))) := funext fun z => proj z.1 _ _
  rw [eq]
  exact flat.restrict (aw.comp (ar.comp ap)) (aw.comp (ar.comp ad))

end
end WeakSakuma
end
