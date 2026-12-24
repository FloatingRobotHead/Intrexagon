module

public import PinnedCone
public import TripleArray

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box
open Set Topology Filter Split Metric
noncomputable section
variable {K : Knot} {R : ℕ → ConeTest K} {T : ℕ → PairLevel}

def castFrame {τ τ' : ℝ} (e : τ = τ') (x : FrameBase τ) : FrameBase τ' := e ▸ x

private theorem castFrame_eq {τ τ' : ℝ} (e : τ = τ') (x : FrameBase τ) (l : LineParam) :
    (castFrame e x).2 = x.2 ∧ vertices K 0 (castFrame e x) = vertices K 0 x ∧
      Rear.freeKey K (castFrame e x,l) = Rear.freeKey K (x,l) := by
  subst τ'
  exact ⟨rfl,rfl,rfl⟩

def atZero (s : Series T R) (j : ℕ) (z : (R j).S) : FrameBase (R 0).τ :=
  castFrame (s.common j).1 (Rear.physicalFrame (R j).hw (R j).hs z.val.1)

theorem atZero_gap (s : Series T R) (j : ℕ) (z : (R j).S) (i : Bool) :
    ((atZero s j z).2 i).val = gap (R j).w z.val.1 i := by
  unfold atZero
  rw [(castFrame_eq (K := K) (s.common j).1 _ (wz K (R j).hw (R j).hs z.val.1)).1]
  rfl

theorem atZero_vertices (s : Series T R) (j : ℕ) (z : (R j).S) :
    vertices K 0 (atZero s j z) = vertices K (R j).w z.val.1 := by
  unfold atZero
  rw [(castFrame_eq (K := K) (s.common j).1 _ (wz K (R j).hw (R j).hs z.val.1)).2.1]
  simp [vertices,gap,Rear.physicalFrame]

private theorem atZero_key (s : Series T R) (j : ℕ) (z : (R j).S) :
    Rear.key K (R j).hw (R j).hs z.val.1 =
      Rear.freeKey K (atZero s j z,wz K (R j).hw (R j).hs z.val.1) := by
  exact (castFrame_eq (K := K) (s.common j).1 _ _).2.2.symm

def physicalTest (s : Series T R) (j : ℕ) (z : (R j).S) : TestPoint (R 0).τ :=
  (atZero s j z,z.val.2)

def physicalTimes {τ : ℝ} (y : TestPoint τ) :=
  six y.1.1 y.2.1 y.2.2.1 (y.1.2 false) (y.1.2 true)

theorem physical_times (s : Series T R) (j : ℕ) (z : (R j).S) :
    physicalTimes (physicalTest s j z) = timesOf (R j).hw (R j).hs z.val := by
  have cast {τ τ' : ℝ} (e : τ = τ') (x : FrameBase τ) (y : Time × Time × ℝ × ℝ) :
      physicalTimes (castFrame e x,y) = physicalTimes (x,y) := by subst τ'; rfl
  exact cast (s.common j).1 (Rear.physicalFrame (R j).hw (R j).hs z.val.1) z.val.2

private theorem row_incidence_closed (K : Knot) (τ : ℝ) (i : Fin 4) :
    IsClosed {y : FrameBase τ × LineParam | vertices K 0 y.1 i ∈ through K y.2} := by
  have ca : Continuous (fun y : FrameBase τ × LineParam => K.curve y.2.1.val) :=
    K.continuous.comp continuous_snd.fst.subtype_val
  have cv : Continuous (fun y : FrameBase τ × LineParam => y.2.2.val) :=
    continuous_snd.snd.subtype_val
  have nz (y : FrameBase τ × LineParam) : y.2.2.val ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [unit_dir]; exact one_ne_zero)
  simp_rw [through,(axisLine_closed _ _).mem_iff_infDist_zero (axisLine_nonempty _ _)]
  exact isClosed_eq (lineCode_eval_continuous ca cv nz
    ((continuous_apply i).comp ((vertices_continuous K 0).comp continuous_fst))) continuous_const

variable {budget : ℕ → ℝ} {L : Set (Set Space)} {H : ℝ}

private theorem row_rear (h : Controlled (tripleLevels H) R budget L)
    (pos : 0 < H) (small : H < 3/4) (m : ℕ) (n : ℕ → ℕ)
    (z : ∀ k, (R (Nat.pair m (n k))).S) :
    ∃ r : ℝ, 0 < r ∧ ∀ k, ((atZero h.toSeries (Nat.pair m (n k)) (z k)).2 true).val ∈ Icc r (1-r) := by
  obtain ⟨r,hr,_,face⟩ := gap_faces K (rate_pos pos m) small
  refine ⟨r,hr,?_⟩
  intro k
  let j := Nat.pair m (n k)
  let D := R j
  let y := (z k).val.1
  have eq : growth K D.hw D.hs y true * D.C true y = rate H m :=
    ((z k).property.1 true).trans ((congrFun (h.levels j) true).trans (arrayLevels_second _ _ _))
  have le : rate H m ≤ H := div_le_self pos.le (le_add_of_nonneg_left (Nat.cast_nonneg _))
  have b := face (wz K D.hw D.hs y) _ (start_mem D.ht y true)
    (gap D.w y true) ((Rear.physicalFrame D.hw D.hs y).2 true).property _ ((h.marked j).bc true y)
  rw [atZero_gap]
  refine ⟨(lt_of_not_ge (fun a => (b.1 a).ne eq)).le,?_⟩
  exact (lt_of_not_ge (fun a => (b.2 a).not_ge (eq.le.trans le))).le

theorem Controlled.array_limit (h : Controlled (tripleLevels H) R budget L)
    (pos : 0 < H) (small : H < 3/4) (m : ℕ) (n : ℕ → ℕ) (hn : Tendsto n atTop atTop)
    (z : ∀ k, (R (Nat.pair m (n k))).S) :
    ∃ (φ : ℕ → ℕ) (y : TestPoint (R 0).τ) (l : LineParam),
      StrictMono φ ∧
      Tendsto (fun j => physicalTest h.toSeries (Nat.pair m (n (φ j))) (z (φ j))) atTop (𝓝 y) ∧
      (y.1.2 false).val = 0 ∧ (y.1.2 true).val ∈ Ioo (0:ℝ) 1 ∧
      vertices K 0 y.1 2 ∈ through K l ∧ vertices K 0 y.1 3 ∈ through K l ∧
      ((∀ i, vertices K 0 y.1 i ∈ through K l) → Rear.BoundaryStraddling K L y.1 l) := by
  let a (k) := Nat.pair m (n k)
  let u (k) := (z k).val.1
  let v (k) := atZero h.toSeries (a k) (z k)
  let w (k) := wz K (R (a k)).hw (R (a k)).hs (u k)
  let seq (k) := (v k,w k)
  let : CompactSpace (sphere (0 : Space) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let record (j) := (physicalTest h.toSeries (a j) (z j), w j)
  have window (j) : record j ∈ testWindow K (R 0).τ ×ˢ (univ : Set LineParam) :=
    ⟨⟨trivial,trivial,trivial,(z j).property.2.2.2.1,(z j).property.2.2.2.2.1⟩,trivial⟩
  obtain ⟨⟨y,l⟩,_,φ,mono,all⟩ :=
    ((compact_testWindow K _).prod isCompact_univ).tendsto_subseq window
  let x := y.1
  have con : Tendsto (seq ∘ φ) atTop (𝓝 (x,l)) :=
    all.fst_nhds.fst_nhds.prodMk_nhds all.snd_nhds
  have cv (i : Bool) : Continuous (fun y : FrameBase (R 0).τ => (y.2 i).val) :=
    ((continuous_apply i).comp continuous_snd).subtype_val
  obtain ⟨r,hr,keep⟩ := row_rear h pos small m n z
  have b : (x.2 true).val ∈ Icc r (1-r) :=
    isClosed_Icc.mem_of_tendsto (((cv true).tendsto x).comp con.fst_nhds)
      (Eventually.of_forall (fun j => keep (φ j)))
  have rear : (x.2 true).val ∈ Ioo (0:ℝ) 1 := ⟨hr.trans_le b.1,by linarith [b.2]⟩
  have w2 : vertices K 0 x 2 ∈ through K l := by
    apply (row_incidence_closed K (R 0).τ 2).mem_of_tendsto con
    apply Eventually.of_forall
    intro j
    change vertices K 0 (v (φ j)) 2 ∈ through K (w (φ j))
    unfold v w
    rw [atZero_vertices,wz_line]
    change K.curve (start (u (φ j)) true) - K.curve (start (u (φ j)) true) ∈
      Submodule.span ℝ {chord K (R (a (φ j))).w (u (φ j))}
    rw [sub_self]
    exact Submodule.zero_mem _
  have w3 : vertices K 0 x 3 ∈ through K l := by
    apply (row_incidence_closed K (R 0).τ 3).mem_of_tendsto con
    apply Eventually.of_forall
    intro j
    change vertices K 0 (v (φ j)) 3 ∈ through K (w (φ j))
    unfold v w
    rw [atZero_vertices,wz_line]
    change chord K (R (a (φ j))).w (u (φ j)) ∈
      Submodule.span ℝ {chord K (R (a (φ j))).w (u (φ j))}
    exact Submodule.subset_span (mem_singleton _)
  have lim := ((Rear.freeKey_cont K).tendsto (x,l)).comp con
  have safe (on : ∀ i, vertices K 0 x i ∈ through K l) : Rear.BoundaryStraddling K L x l := by
    apply h.boundary (a 0) x l on
    apply mem_closure_of_tendsto lim
    apply Eventually.of_forall
    intro j
    refine ⟨a (φ j),u (φ j),?_,atZero_key h.toSeries _ (z (φ j))⟩
    exact ((z (φ j)).property.1 true).trans ((congrFun (h.levels _) true).trans (by simp [a,tripleLevels]))
  refine ⟨φ,y,l,mono,all.fst_nhds,?_,rear,w2,w3,safe⟩

  have zero : increase K l (start x false) (x.2 false).val = 0 := by
    refine tendsto_nhds_unique lim.snd_nhds.snd_nhds.fst_nhds.snd_nhds ?_
    apply Metric.tendsto_nhds.mpr
    intro ε he
    filter_upwards [(((rate_tendsto H).comp hn).comp mono.tendsto_atTop).eventually
      (gt_mem_nhds (half_pos he))] with j small
    let i := φ j
    change dist (Rear.freeKey K (seq i)).2.2.1.2 0 < ε
    rw [Real.dist_eq,sub_zero]
    have eq := atZero_key h.toSeries _ (z i)
    change Rear.key K (R (a i)).hw (R (a i)).hs (u i) = Rear.freeKey K (seq i) at eq
    rw [← eq]
    exact small_increase (((z i).property.1 false).trans
      ((congrFun (h.levels _) false).trans (arrayLevels_first _ _ _)))
      ((h.marked _).bc _ _) (rate_pos pos _) (le_of_lt small)
  apply le_antisymm _ (x.2 false).property.1
  by_contra! hpos
  have arc := arc_of_zero hpos zero
  have lt := lt_add_of_pos_right (start x false) hpos
  have all : ∀ i, vertices K 0 x i ∈ through K l := by
    intro i
    fin_cases i
    · exact arc _ (left_mem_Icc.mpr lt.le)
    · simpa [vertices,gap,start] using arc _ (right_mem_Icc.mpr lt.le)
    · exact w2
    exact w3
  exact (safe all).good (rational_of_arc K _ lt arc)

end
end Tame.Ray.Box

end
