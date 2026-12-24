module

public import RearDefs

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box.Rear
open Set Topology Metric
noncomputable section
variable (K : Knot) {τ w : ℝ} (hw : 0 < w) (hs : w < 1/2)

abbrev Data := (Space → ℝ) × (ℝ × (Fin 4 → Space)) × (Space × ℝ) × (Space × ℝ)

def freeMark (z : FrameBase τ × LineParam) : ℝ :=
  ∑ j, lineCode (through K z.2) (vertices K 0 z.1 j)

def freePair (z : FrameBase τ × LineParam) (i : Bool) :=
  (K.curve (lineCoordinate K.curve (through K z.2) (start z.1 i)),
    increase K z.2 (start z.1 i) (z.1.2 i).val)

def freeKey (z : FrameBase τ × LineParam) : Data :=
  (lineCode (through K z.2),
    (freeMark K z, freeMark K z •
      vertices K 0 z.1),
    freePair K z false, freePair K z true)

theorem freeKey_cont : Continuous (freeKey K (τ := τ)) := by
  have ca : Continuous (fun z : FrameBase τ × LineParam => K.curve z.2.1.val) :=
    K.continuous.comp continuous_snd.fst.subtype_val
  have cv : Continuous (fun z : FrameBase τ × LineParam => z.2.2.val) :=
    continuous_snd.snd.subtype_val
  have nz (z : FrameBase τ × LineParam) : z.2.2.val ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [unit_dir]; exact one_ne_zero)
  have cl := lineCode_continuous ca cv nz
  have cm : Continuous (freeMark K (τ := τ)) := by
    unfold freeMark
    apply continuous_finsetSum
    intro j _
    exact lineCode_eval_continuous ca cv nz
      ((continuous_apply j).comp ((vertices_continuous K 0).comp continuous_fst))
  have cp (i : Bool) : Continuous (fun z : FrameBase τ × LineParam => freePair K z i) := by
    have st : Continuous (fun z : FrameBase τ × LineParam => start z.1 i) :=
      (start_continuous i).comp continuous_fst
    have g : Continuous (fun z : FrameBase τ × LineParam => (z.1.2 i).val) :=
      ((continuous_apply i).comp continuous_fst.snd).subtype_val
    have q := (line_normalization K)
    have a := q.comp (continuous_snd.prodMk st)
    exact (K.continuous.comp a).prodMk ((q.comp (continuous_snd.prodMk (st.add g))).sub a)
  exact cl.prodMk ((cm.prodMk (cm.smul ((vertices_continuous K 0).comp continuous_fst))).prodMk
    ((cp false).prodMk (cp true)))

theorem freeMark_zero (z : FrameBase τ × LineParam) :
    freeMark K z = 0 ↔ ∀ j, vertices K 0 z.1 j ∈ through K z.2 := by
  have hn (j) : 0 ≤ lineCode (through K z.2) (vertices K 0 z.1 j) := Metric.infDist_nonneg
  unfold freeMark
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hn j)]
  simp only [Finset.mem_univ,true_implies,lineCode,
    (axisLine_closed _ _).mem_iff_infDist_zero (axisLine_nonempty _ _),through]

def physicalFrame (hw : 0 < w) (hs : w < 1/2) (x : FrameBase τ) : FrameBase τ :=
  (x.1,fun i => ⟨gap w x i, hw.le.trans (gap_mem hs x i).1,
    (gap_mem hs x i).2.trans (sub_le_self _ hw.le)⟩)

theorem physical_vertices (hw : 0 < w) (hs : w < 1/2) (x : FrameBase τ) :
    vertices K 0 (physicalFrame hw hs x) = vertices K w x := by
  simp [vertices,gap,physicalFrame]

def key (x : FrameBase τ) : Data :=
  freeKey K (physicalFrame hw hs x,wz K hw hs x)

def mark (x : FrameBase τ) := (key K hw hs x).2.1.1

theorem key_cont : Continuous (key K hw hs (τ := τ)) := by
  let g := fun q : FrameBase τ × Time =>
    freeKey K (physicalFrame hw hs q.1,q.2,unitChord K hw hs q.1)
  apply continuous_wrap (g := g) (start_continuous true)
  · have cf : Continuous (physicalFrame hw hs (τ := τ)) := continuous_fst.prodMk
      (continuous_pi fun i => (gap_continuous w i).subtype_mk _)
    exact (freeKey_cont K).comp ((cf.comp continuous_fst).prodMk
      (continuous_snd.prodMk ((unitChord_continuous K hw hs).comp continuous_fst)))
  intro x
  have e : K.curve 0 = K.curve 1 := by simpa using (K.periodic 0).symm
  simp [g,freeKey,freeMark,freePair,increase,through,e]

theorem mark_cont : Continuous (mark K hw hs (τ := τ)) :=
  (key_cont K hw hs).snd.fst.fst

theorem mark_zero (x : FrameBase τ) :
    mark K hw hs x = 0 ↔ ∀ j, vertices K w x j ∈ through K (wz K hw hs x) := by
  rw [← physical_vertices K hw hs x]
  exact freeMark_zero K _

theorem key_seam (d : Icc τ (1-τ)) (u : Bool → Time) :
    key K hw hs (topEdge d,u) = key K hw hs (bottom d,u) := by
  have cp (i) : freePair K (physicalFrame hw hs (topEdge d,u),wz K hw hs (topEdge d,u)) i =
      freePair K (physicalFrame hw hs (bottom d,u),wz K hw hs (bottom d,u)) i := by
    apply Prod.ext
    · change K.curve (lineCoordinate K.curve (through K (wz K hw hs (topEdge d,u))) (start (topEdge d,u) i)) = _
      rw [wz_seam,start_seam,line_add_one,K.periodic]
      rfl
    exact growth_seam K hw hs d u i
  simp only [key,freeKey,cp]
  simp only [freeMark,physical_vertices,vertices_seam,wz_seam]

def half (τ : ℝ) (i : Bool) : Set (FrameBase τ) :=
  if i then {x | x.1.1.val ≤ 1/2} else {x | 1/2 ≤ x.1.1.val}

theorem closedHalf (τ : ℝ) (i : Bool) : IsClosed (half τ i) := by
  cases i
  · exact isClosed_le continuous_const continuous_fst.fst.subtype_val
  · exact isClosed_le continuous_fst.fst.subtype_val continuous_const

theorem thin_half_image {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    {A : Set (FrameBase τ)} {f : FrameBase τ → Y} (b : Bool)
    (c : IsCompact A) (t : IsTotallyDisconnected A)
    (cf : Continuous f) (inj : InjOn f (A ∩ half τ b)) :
    IsCompact (f '' (A ∩ half τ b)) ∧ IsTotallyDisconnected (f '' (A ∩ half τ b)) := by
  let E := A ∩ half τ b
  have ce : IsCompact E := c.inter_right (closedHalf τ b)
  letI : CompactSpace E := isCompact_iff_compactSpace.mp ce
  have cE : Continuous (E.domRestrict f) := cf.comp continuous_subtype_val
  have emb := cE.isClosedEmbedding (fun x y e => Subtype.ext (inj x.property y.property e))
  refine ⟨ce.image cf,?_⟩
  rw [← range_domRestrict,emb.isEmbedding.isTotallyDisconnected_range,
    totallyDisconnectedSpace_subtype_iff]
  exact fun _ sub => t _ (sub.trans inter_subset_left)

theorem strictQ (l : LineParam) (good : through K l ∉ rationalLines K) :
    StrictMono (lineCoordinate K.curve (through K l)) := by
  obtain ⟨_,_,mono,eq⟩ := lineCoordinate_properties K.continuous
    (axisLine_closed (K.curve l.1) l.2) (axisLine_nonempty _ _) (off_axis K _ _ (unit_dir l))
  intro a b ab
  exact (mono ab.le).lt_of_ne (fun e => good (rational_of_arc K l ab ((eq a b ab).mp e)))

theorem within (f : ℝ → ℝ) (hf : StrictMono f) (shift : ∀ t, f (t+1) = f t + 1)
    {a b : ℝ} (ab : a < b+1) (ba : b < a+1) (e : K.curve (f a) = K.curve (f b)) : a = b := by
  exact hf.injective (knot_eq_of_close K e ((shift b) ▸ hf ab) ((shift a) ▸ hf ba))

theorem half_cover (x : FrameBase τ) : ∃ b, x ∈ half τ b :=
  (le_total x.1.1.val (1/2)).elim (fun h => ⟨true,h⟩) (fun h => ⟨false,h⟩)

private theorem frame_eq (ht : 0 < τ) {i : Bool} {x y : FrameBase τ}
    (hx : x ∈ half τ i) (hy : y ∈ half τ i)
    (f : ℝ → ℝ) (hf : StrictMono f) (shift : ∀ t, f (t+1) = f t + 1)
    (same : ∀ b, K.curve (f (start x b)) = K.curve (f (start y b)) ∧
      (start x b = start y b →
        K.curve (f (start x b + gap w x b)) = K.curve (f (start y b + gap w y b))))
    (hw : 0 < w) (hs : w < 1/2) : x = y := by
  have near : x.1.1.val < y.1.1.val + 1 ∧ y.1.1.val < x.1.1.val + 1 := by
    cases i <;> simp only [half, Bool.false_eq_true,if_false,if_true,mem_setOf_eq] at hx hy <;>
      constructor <;> linarith [x.1.1.property.1,x.1.1.property.2,y.1.1.property.1,y.1.1.property.2]
  have u : x.1.1.val = y.1.1.val := within K f hf shift near.1 near.2 (same false).1
  have v : x.1.1.val + x.1.2.val = y.1.1.val + y.1.2.val :=
    within K f hf shift (by linarith [x.1.2.property.2,y.1.2.property.1])
      (by linarith [y.1.2.property.2,x.1.2.property.1]) (same true).1
  refine Prod.ext (Prod.ext (Subtype.ext u) (Subtype.ext (by linarith))) ?_
  funext j
  have base : start x j = start y j := by cases j; exact u; exact v
  have tip := (same j).2 base
  rw [base] at tip
  have eq := within K f hf shift (by linarith [(gap_mem hs x j).2,(gap_mem hs y j).1])
    (by linarith [(gap_mem hs y j).2,(gap_mem hs x j).1]) tip
  have g : gap w x j = gap w y j := add_left_cancel eq
  exact Subtype.ext (mul_left_cancel₀ (show 1-2*w ≠ 0 by linarith) (add_left_cancel g))

theorem vertices_inj_half (ht : 0 < τ) (hw : 0 < w) (hs : w < 1/2) (b : Bool) :
    InjOn (vertices K w) (half τ b) := by
  intro x hx y hy eq
  refine frame_eq K ht hx hy id strictMono_id (fun _ => rfl) ?_ hw hs
  intro j
  cases j
  · exact ⟨congrFun eq 0,fun _ => congrFun eq 1⟩
  exact ⟨congrFun eq 2,fun _ => congrFun eq 3⟩

theorem recover (ht : 0 < τ) (i : Bool) {x y : FrameBase τ} (hx : x ∈ half τ i)
    (hy : y ∈ half τ i) (good : GoodRear K hw hs x)
    (eq : key K hw hs x = key K hw hs y) : x = y := by
  obtain ⟨line,eq'⟩ := Prod.mk.inj eq
  obtain ⟨me,pe⟩ := Prod.mk.inj eq'
  obtain ⟨m,raw⟩ := Prod.mk.inj me
  by_cases zero : mark K hw hs x = 0
  · have same := lineCode_injective (axisLine_closed _ _) (axisLine_nonempty _ _)
      (axisLine_closed _ _) (axisLine_nonempty _ _) line
    let f := lineCoordinate K.curve (through K (wz K hw hs x))
    have mono : StrictMono f := strictQ K _ (good ((mark_zero K hw hs x).mp zero))
    have fe (b : Bool) : K.curve (f (start x b)) = K.curve (f (start y b)) ∧
        f (start x b + gap w x b) - f (start x b) =
        f (start y b + gap w y b) - f (start y b) := by
      have p : freePair K (physicalFrame hw hs x,wz K hw hs x) b =
          freePair K (physicalFrame hw hs y,wz K hw hs y) b := by
        cases b
        · exact (Prod.mk.inj pe).1
        · exact (Prod.mk.inj pe).2
      simp only [freePair,increase] at p
      rw [← show through K (wz K hw hs x) = through K (wz K hw hs y) from same] at p
      exact Prod.mk.inj p
    refine frame_eq K ht hx hy f mono (line_add_one K _) ?_ hw hs
    intro i
    have h := (fe i).2
    refine ⟨(fe i).1,?_⟩
    intro st
    rw [st] at h ⊢
    exact congrArg K.curve (sub_left_inj.mp h)
  simp only [← m,physical_vertices] at raw
  exact vertices_inj_half K ht hw hs i hx hy (smul_right_injective _ zero raw)

end
end Tame.Ray.Box.Rear

end
