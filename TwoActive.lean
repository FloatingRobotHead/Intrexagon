module

public import Tame.SupportPlanes
public import PhysicalKey
public import Mathlib.Topology.Separation.CompletelyRegular

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box.Rear
open Set Topology
noncomputable section
variable (K : Knot) {τ : ℝ}

def qWindow (n : Bool → ℤ) : Set (FrameBase τ × LineParam) :=
  {x | ∀ b, lineCoordinate K.curve (through K x.2) (start x.1 b) ∈
    Icc ((n b : ℝ)/2) ((n b : ℝ)/2 + 1/2)}

theorem qWindow_closed (n : Bool → ℤ) : IsClosed (qWindow (τ := τ) K n) := by
  unfold qWindow
  rw [setOf_forall]
  exact isClosed_iInter fun b => isClosed_Icc.preimage
    ((line_normalization K).comp (continuous_snd.prodMk ((start_continuous b).comp continuous_fst)))

theorem qWindow_cover (x : FrameBase τ × LineParam) : ∃ n, x ∈ qWindow K n := by
  let q (b : Bool) := lineCoordinate K.curve (through K x.2) (start x.1 b)
  refine ⟨fun b => ⌊2 * q b⌋, fun b => ?_⟩
  change (⌊2 * q b⌋ : ℝ)/2 ≤ q b ∧ q b ≤ (⌊2 * q b⌋ : ℝ)/2 + 1/2
  constructor
  · linarith [Int.floor_le (2 * q b)]
  · linarith [Int.lt_floor_add_one (2 * q b)]

theorem clock_eq_of_key {n : Bool → ℤ} {x y : FrameBase τ × LineParam}
    (hx : x ∈ qWindow K n) (hy : y ∈ qWindow K n)
    (e : freeKey K x = freeKey K y) (i : Fin 4) :
    lineCoordinate K.curve (through K x.2) (clock 0 x.1 i) =
    lineCoordinate K.curve (through K x.2) (clock 0 y.1 i) := by
  have line : through K x.2 = through K y.2 :=
    lineCode_injective (axisLine_closed _ _) (axisLine_nonempty _ _)
      (axisLine_closed _ _) (axisLine_nonempty _ _) (Prod.mk.inj e).1
  let q := lineCoordinate K.curve (through K x.2)
  have same (b : Bool) : q (start x.1 b) = q (start y.1 b) ∧
      q (start x.1 b + gap 0 x.1 b) = q (start y.1 b + gap 0 y.1 b) := by
    have p : freePair K x b = freePair K y b := by
      cases b
      · exact congrArg (fun z : Data => z.2.2.1) e
      · exact congrArg (fun z : Data => z.2.2.2) e
    unfold freePair increase at p
    rw [← line] at p
    obtain ⟨a,d⟩ := Prod.mk.inj p
    have xx := hx b
    have yy := hy b
    rw [← line] at yy
    have eq : q (start x.1 b) = q (start y.1 b) := by
      refine within K id strictMono_id (fun _ => rfl) (a := q (start x.1 b)) (b := q (start y.1 b)) ?_ ?_ a
      · unfold q; linarith [xx.2,yy.1]
      · unfold q; linarith [yy.2,xx.1]
    refine ⟨eq,?_⟩
    simp only [gap, mul_zero, sub_zero, one_mul, zero_add]
    change q (start x.1 b + (x.1.2 b).val) - q (start x.1 b) =
        q (start y.1 b + (y.1.2 b).val) - q (start y.1 b) at d
    rw [eq] at d
    exact sub_left_inj.mp d
  fin_cases i
  · exact (same false).1
  · exact (same false).2
  · exact (same true).1
  · exact (same true).2

theorem clock_interval {A : Set (FrameBase τ × LineParam)} {n : Bool → ℤ} {P : Set Space}
    (hc : IsCompact A) (conn : IsPreconnected (freeKey K '' A)) (win : A ⊆ qWindow K n)
    (lines : ∀ x ∈ A, through K x.2 ⊆ P)
    (i : Fin 4) (hit : ∀ x ∈ A, vertices K 0 x.1 i ∈ P)
    {u v} (hu : u ∈ A) (hv : v ∈ A) :
    Icc (clock 0 u.1 i) (clock 0 v.1 i) ⊆ K.curve ⁻¹' P := by
  let f := fun x : FrameBase τ × LineParam => clock 0 x.1 i
  have cf : Continuous f := (clock_continuous 0 i).comp continuous_fst
  intro r hr
  let U := freeKey K '' {x ∈ A | f x ≤ r}
  let V := freeKey K '' {x ∈ A | r ≤ f x}
  have cU : IsClosed U := ((hc.inter_right (isClosed_le cf continuous_const)).image
    (freeKey_cont K)).isClosed
  have cV : IsClosed V := ((hc.inter_right (isClosed_le continuous_const cf)).image
    (freeKey_cont K)).isClosed
  have cov : freeKey K '' A ⊆ U ∪ V := by
    rintro _ ⟨x,hx,rfl⟩
    rcases le_total (f x) r with h|h
    · exact Or.inl ⟨x,⟨hx,h⟩,rfl⟩
    exact Or.inr ⟨x,⟨hx,h⟩,rfl⟩
  obtain ⟨_,_,⟨x,⟨hx,l⟩,ex⟩,⟨y,⟨hy,h⟩,ey⟩⟩ :=
    isPreconnected_closed_iff.mp conn U V cU cV cov
      ⟨_,mem_image_of_mem _ hu,u,⟨hu,hr.1⟩,rfl⟩
      ⟨_,mem_image_of_mem _ hv,v,⟨hv,hr.2⟩,rfl⟩
  rcases l.eq_or_lt with e|lt
  · rw [← e]
    change K.curve (clock 0 x.1 i) ∈ P
    rw [clock_vertices]
    exact hit x hx
  have q := clock_eq_of_key K (win hx) (win hy) (ex.trans ey.symm) i
  have lift := (lineCoordinate_properties (L := through K x.2) K.continuous
    (axisLine_closed _ _) (axisLine_nonempty _ _)
    (off_axis K _ _ (unit_dir x.2))).2.2.2
  exact lines x hx ((lift (f x) (f y) (lt.trans_le h)).mp q r ⟨l,h⟩)

theorem active_clock_ends {A : Set (FrameBase τ × LineParam)} {n : Bool → ℤ} {P : Set Space}
    (hc : IsCompact A) (hne : A.Nonempty) (conn : IsPreconnected (freeKey K '' A))
    (win : A ⊆ qWindow K n) (cp : IsClosed P)
    (lines : ∀ x ∈ A, through K x.2 ⊆ P)
    (i : Fin 4) (act : ∀ x ∈ A, vertices K 0 x.1 i ∈ K.activeImage P) :
    ∃ a b : ℝ, ∀ x ∈ A, clock 0 x.1 i ∈ ({a,b} : Set ℝ) := by
  let f := fun x : FrameBase τ × LineParam => clock 0 x.1 i
  have cf : Continuous f := (clock_continuous 0 i).comp continuous_fst
  obtain ⟨u,hu,low⟩ := hc.exists_isMinOn hne cf.continuousOn
  obtain ⟨v,hv,high⟩ := hc.exists_isMaxOn hne cf.continuousOn
  have ac (z) (hz : z ∈ A) : K.curve (f z) ∈ P ∧ f z ∉ interior (K.curve ⁻¹' P) := by
    change f z ∈ (K.curve ⁻¹' P) \ interior (K.curve ⁻¹' P)
    rw [← K.activeTimes_eq cp,← K.curve_mem_activeImage_iff]
    unfold f
    rw [clock_vertices]
    exact act z hz
  have sub := clock_interval K hc conn win lines i
    (fun z hz => K.activeImage_subset cp (act z hz)) hu hv
  refine ⟨f u,f v,fun x hx => ?_⟩
  rcases (show f u ≤ f x from low hx).eq_or_lt with e|l
  · exact Or.inl e.symm
  rcases (show f x ≤ f v from high hx).eq_or_lt with e|h
  · exact Or.inr e
  exact ((ac x hx).2 (interior_maximal (Ioo_subset_Icc_self.trans sub) isOpen_Ioo ⟨l,h⟩)).elim

theorem small_of_countable_lines {S : Set (FrameBase τ × LineParam)} {n : Bool → ℤ}
    (cs : IsCompact S) (win : S ⊆ qWindow K n)
    (on : ∀ x ∈ S, (∀ k, vertices K 0 x.1 k ∈ through K x.2))
    (few : ∀ A ⊆ S, IsCompact A → A.Nonempty → IsPreconnected (freeKey K '' A) →
      (Prod.fst '' (freeKey K '' A)).Countable) :
    IsTotallyDisconnected (freeKey K '' S) := by
  intro T sub conn x hx y hy
  have ck := freeKey_cont (τ := τ) K
  have c : closure T ⊆ freeKey K '' S := closure_minimal sub (cs.image ck).isClosed
  let A := S ∩ freeKey K ⁻¹' closure T
  have ca : IsCompact A := cs.inter_right (isClosed_closure.preimage ck)
  have im : freeKey K '' A = closure T := by
    unfold A
    rw [image_inter_preimage, inter_eq_self_of_subset_right c]
  have co : IsPreconnected (freeKey K '' A) := im.symm ▸ conn.closure
  have count := few A inter_subset_left ca
    (image_nonempty.mp (im.symm ▸ (show (closure T).Nonempty from ⟨x,subset_closure hx⟩))) co
  have unique := Set.Countable.isTotallyDisconnected count _ Subset.rfl (co.image _ continuous_fst.continuousOn)
  have same {u v} (hu : u ∈ A) (hv : v ∈ A) : through K u.2 = through K v.2 :=
    lineCode_injective (axisLine_closed _ _) (axisLine_nonempty _ _)
      (axisLine_closed _ _) (axisLine_nonempty _ _) (unique
        (mem_image_of_mem _ (mem_image_of_mem _ hu)) (mem_image_of_mem _ (mem_image_of_mem _ hv)))
  obtain ⟨u,hu,rfl⟩ := im.symm.subset (subset_closure hx)
  obtain ⟨v,hv,rfl⟩ := im.symm.subset (subset_closure hy)
  let q := lineCoordinate K.curve (through K u.2)
  have lines (z) (hz : z ∈ A) := (same hz hu).subset
  have fixed (i) : q (clock 0 u.1 i) = q (clock 0 v.1 i) := by
    have all {r s} (hr : r ∈ A) (hs : s ∈ A) := clock_interval K ca co (inter_subset_left.trans win) lines i
      (fun z hz => lines z hz (on z hz.1 i)) hr hs
    have eq := (lineCoordinate_properties (L := through K u.2) K.continuous
      (axisLine_closed _ _) (axisLine_nonempty _ _) (off_axis K _ _ (unit_dir u.2))).2.2.2
    rcases lt_trichotomy (clock 0 u.1 i) (clock 0 v.1 i) with lt|e|lt
    · exact (eq _ _ lt).mpr (all hu hv)
    · exact congrArg q e
    exact ((eq _ _ lt).mpr (all hv hu)).symm
  have pair (b : Bool) : freePair K u b = freePair K v b := by
    have read : q (start u.1 b) = q (start v.1 b) ∧
        q (start u.1 b + gap 0 u.1 b) = q (start v.1 b + gap 0 v.1 b) := by
      cases b
      · exact ⟨fixed 0,fixed 1⟩
      exact ⟨fixed 2,fixed 3⟩
    simp only [gap,mul_zero,sub_zero,one_mul,zero_add] at read
    unfold freePair increase
    rw [same hv hu]
    exact Prod.ext (congrArg K.curve read.1) (congrArg₂ (· - ·) read.2 read.1)
  simp only [freeKey,(freeMark_zero K u).mpr (on u hu.1),(freeMark_zero K v).mpr (on v hv.1),
    zero_smul,pair,same hv hu]

theorem listed_lines_cover {L : Set (Set Space)} (cl : L.Countable) :
    ∃ E : Set (Set Data), E.Countable ∧ (∀ U ∈ E, IsCompact U ∧ IsTotallyDisconnected U) ∧
      ∀ x : FrameBase τ × LineParam, (∀ k, vertices K 0 x.1 k ∈ through K x.2) →
        through K x.2 ∈ L → freeKey K x ∈ ⋃₀ E := by
  let : Countable L := cl.to_subtype
  let : CompactSpace (Metric.sphere (0 : Space) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let S (p : L × (Bool → ℤ)) := qWindow (τ := τ) K p.2 ∩ {x | freeMark K x = 0} ∩
    {x | (freeKey K x).1 = lineCode p.1.val}
  let f (p) := freeKey K '' S p
  refine ⟨range f,countable_range _,?_,?_⟩
  · rintro _ ⟨p,rfl⟩
    have h := freeKey_cont (τ := τ) K
    have c : IsCompact (S p) := (((qWindow_closed K p.2).inter
      (isClosed_eq h.snd.fst.fst continuous_const)).inter (isClosed_eq h.fst continuous_const)).isCompact
    refine ⟨c.image h,small_of_countable_lines K c (n := p.2) (fun _ z => z.1.1)
      (fun x z => (freeMark_zero K x).mp z.1.2) ?_⟩
    intro A sub _ _ _
    apply (countable_singleton (lineCode p.1.val)).mono
    rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact (sub hx).2
  intro x on line
  obtain ⟨n,hx⟩ := qWindow_cover K x
  exact mem_sUnion.mpr ⟨f (⟨_,line⟩,n),mem_range_self _,x,⟨⟨hx,(freeMark_zero K x).mpr on⟩,rfl⟩,rfl⟩

theorem in_plane {P : Set Space} (hp : ∃ (H : Space →ₗ[ℝ] ℝ) (d : ℝ), P = {x | H x = d})
    {X Y : Space} (hx : X ∈ P) (hy : Y ∈ P) : axisLine X (Y-X) ⊆ P := by
  obtain ⟨H,d,rfl⟩ := hp
  change H X = d at hx
  change H Y = d at hy
  intro Z hz
  obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp hz
  change H Z = d
  have e : H Z - H X = 0 := by
    rw [← map_sub,← hr,map_smul,map_sub,hx,hy,sub_self,smul_zero]
  exact (sub_eq_zero.mp e).trans hx

end
end Tame.Ray.Box.Rear

end
