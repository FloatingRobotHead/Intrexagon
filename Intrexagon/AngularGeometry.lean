import Intrexagon.LocalGeometry
import Mathlib.Analysis.BoundedVariation
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.MeasureTheory.Covering.DensityTheorem
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

@[expose] public section

/-! ## Intrexagon.SoloReserve -/
section

/-! # Middle bands protected by a common open side -/
namespace Tame.Clear
open Set Filter Topology Metric Flow Turn Stack Engulf
noncomputable section

variable {f : ℝ → Strip} {I B : Set ℝ} {R : ℝ → ℝ → Prop} {F : Set Strip} {T U : Set Z}
  {u : Z} {s t δ : ℝ} {M : Strip ≃ₜ Strip}
variable {P Q : Set ℝ} {z : ℝ}

structure Solo (f : ℝ → Strip) (I P Q B : Set ℝ) (z : ℝ) (u : Z) (U T : Set Z) : Prop where
  side : Side U u
  sparse : Graph.Thin T
  core : ∀ x ∈ visits f I u,
    ∀ᶠ t in 𝓝[I] x, (f t).1 < z → t ∈ Q → (f t).2 ∈ closure U
  edge : ∀ s ∈ visits f I u, s ∈ B →
    ∀ᶠ t in 𝓝[I] s, t ∈ P ∧ (f t).1 < z ∧ (f t).2 ∉ U ∧
      ((f t).2 ∈ closure U → (f t).2 ∈ T)


end
end Tame.Clear
end

/-! ## Intrexagon.SoloExhaust -/
section

/-! # Clear each conflicting visit using its own opposing witness -/
namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear
variable {J : Camera} {K : Knot} {p t a b c d i j k x y z L l r R : ℝ} {f g : ℝ → Strip}
  {D B V : Set ℝ} {F : Set Strip} {δ ε : ℝ} {M N : Strip ≃ₜ Strip} {u v : Z} {H : Set Z}

theorem solo_available {P Q X : Set ℝ} {T : Set Z}
    (a : Clear.Solo f (Icc L R) P Q B z (f b).2 H T) (cl : IsClosed B)
    (dis : Disjoint P Q) (lr : L < R) (cont : ContinuousOn f (Icc L R)) (inj : InjOn f (Icc L R))
    (small : Graph.Thin (bad f (Icc L R) (adverse f P Q)))
    (pin : b ∈ X) (st : ∀ i ∈ X, i ∈ Icc L R ∧ i ∉ P ∧ (f i).2 = (f b).2)
    (φ : ℝ → ℝ) (cφ : Continuous φ) (agrees : ∀ i ∈ Icc L R, φ (f i).1 = (f i).1)
    (outside : ∀ y ∉ F, φ y.1 = y.1) (base : ∀ y ∈ F, φ y.1 = (f b).1) :
    ReservedAt f (Icc L R) P Q b X F B := by
  have uniform : UniformAt f (Icc L R) (withinBands (adverse f P Q) P) (f b).2 :=
    fun _ _ _ _ => Or.inl (Eventually.of_forall fun _ w => disjoint_left.mp dis w.1 w.2.2.1)
  intro M G D e kept
  refine reserve_bands uniform lr cont inj small a.side a.sparse cl
    {x ∈ P | (f x).1 < z} (sep_subset _ _) ?_ ?_ pin st φ cφ agrees outside base e kept
  · intro x m b
    exact (a.edge x m b).mono fun _ h => ⟨⟨h.1,h.2.1⟩,h.2.2⟩
  intro x m
  right; left
  filter_upwards [a.core x m] with y k w h t
  rcases t with t|t
  · exact (disjoint_left.mp dis h.1 t.1).elim
  exact k (t.2.2.trans h.2) t.1

/-- The neighborhood of each visit may be chosen using a different
opposing point. No minimum height or closure of the opposite arc is needed. -/
theorem solo_repair {P Q X : Set ℝ} (tk : Pieces f (Icc L R) P Q)
    (weak : WeakErrors f (Icc L R) P Q) (thin : ∀ x, Thin f (Icc L R) x)
    (sub : b ∈ X ∧ X ⊆ Icc L R) (p : 0 < δ)
    (core : ∀ {i j}, i ∈ P → j ∈ Q → (f j).1 < (f i).1 → i ∈ Ioo l r)
    (w : ∀ i ∈ Ioo l r, (f i).2 = (f b).2 →
      ∀ j ∈ Q, (f j).2 = (f b).2 → (f j).1 < (f i).1 →
      ∃ V ∈ 𝓝 i, ReservedAt f (Icc L R) (Ioo l r) Q b X F V) :
    ∃ M, Repair f (Icc L R) P Q b δ M ∧ EqOn M id F ∧ (∀ i ∈ X, M (f i) = f i) ∧
      RigidPairs f (Icc L R) (adverse f P Q) M := by
  let B := {i ∈ Ioo l r | ∃ j ∈ Q, (f j).2 = (f b).2 ∧ (f j).1 < (f i).1}
  have ok : ReservedCover f (Icc L R) (Ioo l r) Q b X F B := by
    rintro i ⟨mi,j,mj,e,h⟩ v
    exact w i mi v.2 j mj e h
  obtain ⟨M,g,fixed,_⟩ := reserved_clear_exhaustion tk.cont thin sub (wall_closed _ _)
    (wall_free (f b).2 p).free ok
  have full : Exhausted f (Icc L R) P Q b (wall (f b).2 δ) B M :=
    ⟨g.approx,g.height,fun _ y => g.fixed (.inl y),g.thin,g.center,g.fiber,
      fun _ mi _ mj e => g.kept _ mi _ mj ⟨e.1,core e.2.1 e.1 e.2.2,e.2.2⟩⟩
  obtain ⟨rp,k⟩ := full.repair tk weak (fun _ mi j mj lt e => ⟨core mi mj lt,j,mj,e,lt⟩)
  exact ⟨M,rp,fun _ y => g.fixed (.inr y),fixed,k⟩

theorem MiddleData.solo_low (h : MiddleData J K p L l t r R f)
    (q : (f r).2 = (f l).2)
    (w : ∀ i ∈ Ioo l r, (f i).2 = (f l).2 →
      (∃ j ∈ Icc L l ∪ Icc r R, (f j).2 = (f l).2 ∧ (f j).1 < (f i).1) →
      ∃ V ∈ 𝓝 i, ReservedAt f (Icc L R) (Ioo l r) (wings L l r R) l {l,r} ∅ V) :
    OpenLow f L l r R := by
  have sub : ({l,r} : Set ℝ) ⊆ Icc L R :=
    insert_subset h.frame.cuts.1 (singleton_subset_iff.mpr h.frame.cuts.2)
  apply OpenLow.seq
  intro ε a
  obtain ⟨δ,p,z⟩ := exists_between (half_pos a)
  obtain ⟨M,g,_,fixed,_⟩ := solo_repair (F := ∅) (b:=l) (l:=l) (r:=r) (X:={l,r})
    h.frame.pieces h.weak h.frame.thin ⟨Or.inl rfl,sub⟩ p (fun mi _ _ => mi)
    (fun i mi y j mj e lt => w i mi y ⟨j,mj.imp (fun a => Ico_subset_Icc_self a)
      (fun a => Ioc_subset_Icc_self a),e,lt⟩)
  refine ⟨M,g.approx,fun x => (wall_small g.fixed g.height p x).trans
    (show δ+δ < ε by linarith),(h.frame.moved g.thin).framed g.frame g.clear ?_⟩
  have e : ((M ∘ f) r).2 = ((M ∘ f) l).2 := by
    simp only [Function.comp_apply,fixed r (Or.inr rfl),fixed l (Or.inl rfl),q]
  rw [e]
  exact g.clear

end
end Tame.Level
end

/-! ## Intrexagon.UpperExhaust -/
section

/-! # Exhausting the inner visits without disturbing the later half -/
namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear
variable {t a b d i j k x y L r : ℝ} {f : ℝ → Strip} {B : Set ℝ} {F : Set Strip}
  {M : Strip ≃ₜ Strip} {u v : Z}

structure Ascent (f : ℝ → Strip) (L r t : ℝ) : Prop where
  cut : r ∈ Ioo L t
  cont : ContinuousOn f (Icc L t)
  inj : InjOn f (Icc L t)
  thin : ∀ v, Thin f (Icc L t) v
  small : Graph.Thin (bad f (Icc L t) (adverse f (Ioo r t) (Ico L r)))
  zero : (f t).1 = 0
  negative : ∀ i ∈ Ico L t, (f i).1 < 0

abbrev SkyAt (f : ℝ → Strip) (L r t b : ℝ) (X B : Set ℝ) :=
  ReservedAt f (Icc L t) (Ioo r t) (Ico L r) b X abovePlane B


end
end Tame.Level
end

/-! ## Intrexagon.SoloGap -/
section

/-! # From a compact family of lower opponents to a reserved neighborhood -/
namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear
variable {J : Camera} {K : Knot} {p t a b c i j k x y z L l r R : ℝ} {f : ℝ → Strip}
  {I Q V : Set ℝ} {u v : Z}
open Engulf

/-- A single compact exterior controls the visit, whether it has one wing
or two. A closed ball missing the exterior supplies a common height gap. -/
theorem solo_of_gap {S : Set ℝ} {T : Set Z} (c : ContinuousOn f I) (inj : InjOn f I)
    (inner : Ioo l r ⊆ I) (ext : S ⊆ I) (ks : IsCompact S) (wing : Q ⊆ S)
    (k : Graph.Thin T) (m : i ∈ Ioo l r) (outside : i ∉ S) (y : (f i).2 = u)
    (o : ∃ j ∈ S, (f j).2 = u ∧ (f j).1 < (f i).1)
    (wall : ∀ E : Set ℝ, IsCompact E → E.Nonempty →
      (∀ j ∈ E, j ∈ S ∧ (f j).2 = u ∧ (f j).1 < (f i).1) →
      ∃ U, Side U u ∧ (∀ j ∈ E, ∀ᶠ x in 𝓝[I] j, (f x).2 ∈ closure U) ∧
        ∀ᶠ x in 𝓝 i, (f x).2 ∉ U ∧ ((f x).2 ∈ closure U → (f x).2 ∈ T)) :
    ∃ V ∈ 𝓝 i, IsClosed V ∧ ∃ z U, Clear.Solo f I (Ioo l r) Q V z u U T := by
  have out : f i ∉ f '' S := by
    rintro ⟨j,mj,e⟩
    exact outside (inj (ext mj) (inner m) e ▸ mj)
  obtain ⟨ρ,q,a⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((ks.image_of_continuousOn (c.mono ext)).isClosed.isOpen_compl.mem_nhds out)
  let z := (f i).1 + ρ
  have zi : (f i).1 < z := lt_add_of_pos_right _ q
  let E := visits f S u ∩ (fun x => (f x).1) ⁻¹' Iic z
  have kv := visits_compact ks (c.mono ext) u
  have ke : IsCompact E := kv.of_isClosed_subset
    ((c.fst.mono (t := visits f S u) (fun _ v => ext v.1)).preimage_isClosed_of_isClosed
      kv.isClosed isClosed_Iic) inter_subset_left
  have gap (j) (h : j ∈ E) : j ∈ S ∧ (f j).2 = u ∧ (f j).1 < (f i).1 := by
    refine ⟨h.1.1,h.1.2,?_⟩
    by_contra! no
    have upper : (f j).1 ≤ (f i).1 + ρ := h.2
    apply a _ (mem_image_of_mem f h.1.1)
    rw [mem_closedBall,Prod.dist_eq,h.1.2,y,dist_self,max_le_iff,Real.dist_eq,
      abs_of_nonneg (sub_nonneg.mpr no)]
    exact ⟨by linarith,q.le⟩
  obtain ⟨j,mj,eq,lt⟩ := o
  obtain ⟨U,side,arm,tip⟩ := wall E ke ⟨j,⟨mj,eq⟩,(lt.trans zi).le⟩ gap
  have openI := isOpen_Ioo.mem_nhds m
  have ci := (c.fst i (inner m)).continuousAt (mem_of_superset openI inner)
  have e := (eventually_mem_set.mpr openI).and ((ci.eventually (gt_mem_nhds zi)).and tip)
  obtain ⟨V,v,cl,sub⟩ := exists_mem_nhds_isClosed_subset
    (eventually_iff.mp (eventually_eventually_nhds.mpr e))
  refine ⟨V,v,cl,z,U,side,k,?_,?_⟩
  · intro x mx
    by_cases s : x ∈ S
    · by_cases b : (f x).1 ≤ z
      · exact (arm x ⟨⟨s,mx.2⟩,b⟩).mono fun _ h _ _ => h
      filter_upwards [(c.fst x mx.1).eventually (lt_mem_nhds (not_le.mp b))]
        with _ h a using (h.not_gt a).elim
    filter_upwards [(eventually_mem_set.mpr (ks.isClosed.isOpen_compl.mem_nhds s :
      Sᶜ ∈ 𝓝 x)).filter_mono nhdsWithin_le_nhds] with _ h _ b using (h (wing b)).elim
  intro x _ hx
  exact Filter.Eventually.filter_mono nhdsWithin_le_nhds (sub hx)

theorem MiddleData.solo_gap {T : Set Z} (h : MiddleData J K p L l t r R f)
    (q : (f r).2 = (f l).2) (k : Graph.Thin T)
    (m : i ∈ Ioo l r) (y : (f i).2 = (f l).2)
    (o : ∃ j ∈ Icc L l ∪ Icc r R, (f j).2 = (f l).2 ∧ (f j).1 < (f i).1)
    (wall : ∀ E : Set ℝ, IsCompact E → E.Nonempty →
      (∀ j ∈ E, j ∈ Icc L l ∪ Icc r R ∧ (f j).2 = (f l).2 ∧ (f j).1 < (f i).1) →
      ∃ U, Side U (f l).2 ∧ (∀ j ∈ E, ∀ᶠ x in 𝓝 j, (f x).2 ∈ closure U) ∧
        ∀ᶠ x in 𝓝 i, (f x).2 ∉ U ∧ ((f x).2 ∈ closure U → (f x).2 ∈ T)) :
    ∃ V ∈ 𝓝 i, ReservedAt f (Icc L R) (Ioo l r) (wings L l r R) l {l,r} ∅ V := by
  have off : i ∉ Icc L l ∪ Icc r R :=
    fun v => v.elim (fun c => m.1.not_ge c.2) (fun c => m.2.not_ge c.1)
  obtain ⟨V,hV,cl,z,U,a⟩ := solo_of_gap (Q := wings L l r R) h.frame.cont h.frame.inj
    h.frame.pieces.first h.frame.exterior (isCompact_Icc.union isCompact_Icc)
    (union_subset_union Ico_subset_Icc_self Ioc_subset_Icc_self) k m off y o (by
      intro E ke ne sub
      obtain ⟨U,side,arm,tip⟩ := wall E ke ne sub
      exact ⟨U,side,fun j v => (arm j v).filter_mono nhdsWithin_le_nhds,tip⟩)
  have sm := h.weak.small
  rw [← adverse_bad h.frame.pieces] at sm
  refine ⟨V,hV,solo_available a cl (middle_disjoint _ _ _ _) h.frame.whole h.frame.cont
    h.frame.inj sm (Or.inl rfl) ?_ id continuous_id (fun _ _ => rfl) (fun _ _ => rfl) (by simp)⟩
  rintro _ (rfl|rfl)
  · exact ⟨h.frame.cuts.1,fun h => lt_irrefl _ h.1,rfl⟩
  exact ⟨h.frame.cuts.2,fun h => lt_irrefl _ h.2,q⟩

end
end Tame.Level
end

/-! ## Intrexagon.UpperGap -/
section

/-! # Protecting high visits on the earlier half of the arc -/
namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear
variable {t a b c i j k x y z L r : ℝ} {f g : ℝ → Strip} {Q D B V : Set ℝ} {F : Set Strip}
  {δ : ℝ} {M N : Strip ≃ₜ Strip} {v : Z} {H : Set Z}
open Engulf

theorem Ascent.inner (h : Ascent f L r t) : Ioo r t ⊆ Icc L t :=
  fun _ m => ⟨(h.cut.1.trans m.1).le,m.2.le⟩

theorem Ascent.exterior (h : Ascent f L r t) : Icc L r ⊆ Icc L t :=
  Icc_subset_Icc le_rfl h.cut.2.le

theorem Ascent.marks (h : Ascent f L r t) : t ∈ Icc L t ∧ r ∈ Icc L t :=
  ⟨right_mem_Icc.mpr (h.cut.1.trans h.cut.2).le,Ioo_subset_Icc_self h.cut⟩

theorem Ascent.nonpos (h : Ascent f L r t) : ∀ i ∈ Icc L t, (f i).1 ≤ 0 := by
  intro i m
  rcases m.2.eq_or_lt with g|g
  · subst i; exact h.zero.le
  exact (h.negative i ⟨m.1,g⟩).le

theorem Ascent.solo_gap {T : Set Z} (h : Ascent f L r t)
    (k : Graph.Thin T)
    (m : i ∈ Ioo r t) (y : (f i).2 = (f t).2)
    (o : ∃ j ∈ Icc L r, (f j).2 = (f t).2 ∧ (f j).1 < (f i).1)
    (wall : ∀ E : Set ℝ, IsCompact E → E.Nonempty →
      (∀ j ∈ E, j ∈ Icc L r ∧ (f j).2 = (f t).2 ∧ (f j).1 < (f i).1) →
      ∃ U, Side U (f t).2 ∧ (∀ j ∈ E, ∀ᶠ x in 𝓝[Icc L t] j, (f x).2 ∈ closure U) ∧
        ∀ᶠ x in 𝓝 i, (f x).2 ∉ U ∧ ((f x).2 ∈ closure U → (f x).2 ∈ T)) :
    ∃ V ∈ 𝓝 i, SkyAt f L r t t {t} V := by
  obtain ⟨V,hV,cl,z,U,a⟩ := solo_of_gap (Q := Ico L r) h.cont h.inj h.inner h.exterior
    isCompact_Icc Ico_subset_Icc_self k m (fun v => m.1.not_ge v.2) y o wall
  have dis : Disjoint (Ioo r t) (Ico L r) := disjoint_left.mpr fun _ a b => a.1.not_gt b.2
  refine ⟨V,hV,solo_available a cl dis (h.cut.1.trans h.cut.2) h.cont h.inj h.small
    rfl ?_ (min 0) (continuous_const.min continuous_id)
    (fun _ m => min_eq_right (h.nonpos _ m)) (fun _ v => min_eq_right (lt_of_not_ge v).le)
    (fun _ my => (min_eq_left my).trans h.zero.symm)⟩
  rintro _ rfl
  exact ⟨h.marks.1,fun h => lt_irrefl _ h.2,rfl⟩

end
end Tame.Level
end

/-! ## Intrexagon.GroundExhaust -/
section

/-! # Exhausting the inner visits without disturbing the earlier half -/
namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear
variable {t a b d i j k x y r R : ℝ} {f : ℝ → Strip} {B : Set ℝ} {F : Set Strip}
  {M : Strip ≃ₜ Strip} {u v : Z}

structure Landing (f : ℝ → Strip) (t r R : ℝ) : Prop where
  cut : r ∈ Ioo t R
  cont : ContinuousOn f (Icc t R)
  inj : InjOn f (Icc t R)
  thin : ∀ v, Thin f (Icc t R) v
  small : Graph.Thin (bad f (Icc t R) (adverse f (Ioo t r) (Ioc r R)))
  zero : (f t).1 = 0
  positive : ∀ i ∈ Ioc t R, 0 < (f i).1

abbrev GroundAt (f : ℝ → Strip) (t r R b : ℝ) (X B : Set ℝ) :=
  ReservedAt f (Icc t R) (Ioo t r) (Ioc r R) b X belowPlane B


end
end Tame.Level
end

/-! ## Intrexagon.GroundGap -/
section

/-! # Protecting high visits on the later half of the arc -/
namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear
variable {t a b c i j k x y z r R : ℝ} {f g : ℝ → Strip} {Q D B V : Set ℝ} {F : Set Strip}
  {δ : ℝ} {M N : Strip ≃ₜ Strip} {v : Z} {H : Set Z}
open Engulf

theorem Landing.inner (h : Landing f t r R) : Ioo t r ⊆ Icc t R :=
  fun _ m => ⟨m.1.le,(m.2.trans h.cut.2).le⟩

theorem Landing.exterior (h : Landing f t r R) : Icc r R ⊆ Icc t R :=
  Icc_subset_Icc h.cut.1.le le_rfl

theorem Landing.marks (h : Landing f t r R) : t ∈ Icc t R ∧ r ∈ Icc t R :=
  ⟨left_mem_Icc.mpr (h.cut.1.trans h.cut.2).le,Ioo_subset_Icc_self h.cut⟩

theorem Landing.nonneg (h : Landing f t r R) : ∀ i ∈ Icc t R, 0 ≤ (f i).1 := by
  intro i m
  rcases m.1.eq_or_lt with g|g
  · subst i; exact h.zero.ge
  exact (h.positive i ⟨g,m.2⟩).le

theorem Landing.solo_gap {T : Set Z} (h : Landing f t r R)
    (q : (f r).2 = (f t).2) (k : Graph.Thin T)
    (m : i ∈ Ioo t r) (y : (f i).2 = (f t).2)
    (o : ∃ j ∈ Icc r R, (f j).2 = (f t).2 ∧ (f j).1 < (f i).1)
    (wall : ∀ E : Set ℝ, IsCompact E → E.Nonempty →
      (∀ j ∈ E, j ∈ Icc r R ∧ (f j).2 = (f t).2 ∧ (f j).1 < (f i).1) →
      ∃ U, Side U (f t).2 ∧ (∀ j ∈ E, ∀ᶠ x in 𝓝[Icc t R] j, (f x).2 ∈ closure U) ∧
        ∀ᶠ x in 𝓝 i, (f x).2 ∉ U ∧ ((f x).2 ∈ closure U → (f x).2 ∈ T)) :
    ∃ V ∈ 𝓝 i, GroundAt f t r R t {t,r} V := by
  obtain ⟨V,hV,cl,z,U,a⟩ := solo_of_gap (Q := Ioc r R) h.cont h.inj h.inner h.exterior
    isCompact_Icc Ioc_subset_Icc_self k m (fun v => m.2.not_ge v.1) y o wall
  have dis : Disjoint (Ioo t r) (Ioc r R) := disjoint_left.mpr fun _ a b => a.2.not_gt b.1
  refine ⟨V,hV,solo_available a cl dis (h.cut.1.trans h.cut.2) h.cont h.inj h.small
    (Or.inl rfl) ?_ (max 0) (continuous_const.max continuous_id)
    (fun _ m => max_eq_right (h.nonneg _ m)) (fun _ v => max_eq_right (lt_of_not_ge v).le)
    (fun _ my => (max_eq_left my).trans h.zero.symm)⟩
  rintro _ (rfl|rfl)
  · exact ⟨h.marks.1,fun h => lt_irrefl _ h.1,rfl⟩
  exact ⟨h.marks.2,fun h => lt_irrefl _ h.2,q⟩

end
end Tame.Level
end

/-! ## Intrexagon.GroundMotion -/
section

/-! # Closing the later cut with the earlier side fixed -/
namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear
variable {p t a b d i j k x y z l r R : ℝ} {f g : ℝ → Strip} {V : Set ℝ} {δ ε : ℝ}
  {M N : Strip ≃ₜ Strip} {u v : Z}

theorem Landing.core (h : Landing f t r R) {i j : ℝ}
    (m : i ∈ Ico t r) (n : j ∈ Ioc r R) (k : (f j).1 < (f i).1) : i ∈ Ioo t r := by
  refine ⟨m.1.lt_of_ne ?_,m.2⟩
  rintro rfl
  exact (h.positive _ ⟨h.cut.1.trans n.1,n.2⟩).not_ge (k.le.trans h.zero.le)

theorem Landing.close (h : Landing f t r R)
    (fr : HalfFrame f t r R t (Ico t r) (Ioc r R) belowPlane)
    (q : (f r).2 = (f t).2) (weak : WeakErrors f (Icc t R) (Ico t r) (Ioc r R))
    (w : ∀ i ∈ Ioo t r, (f i).2 = (f t).2 →
      (∃ j ∈ Icc r R, (f j).2 = (f t).2 ∧ (f j).1 < (f i).1) →
      ∃ V ∈ 𝓝 i, GroundAt f t r R t {t,r} V) :
    ClosedMotion f t r R belowPlane := by
  have sub : ({t,r} : Set ℝ) ⊆ Icc t R :=
    insert_subset h.marks.1 (singleton_subset_iff.mpr h.marks.2)
  apply fr.finish Tip.repaired
  obtain ⟨η,pos,z⟩ := fr.stable
  intro ε a
  obtain ⟨δ,p,l⟩ := exists_between (half_pos (lt_min pos (half_pos a)))
  obtain ⟨M,g,fix,fixed,_⟩ := solo_repair (F := belowPlane) (b:=t) (l:=t) (r:=r) (X:={t,r})
    fr.tk weak h.thin ⟨Or.inl rfl,sub⟩ p h.core
    (fun i mi y j mj e lt => w i mi y ⟨j,Ioc_subset_Icc_self mj,e,lt⟩)
  have sm : Stack.Small M (min η (ε/2)) := fun x =>
    (wall_small g.fixed g.height p x).trans (by linarith)
  have fr' := z M (fun x => (sm x).trans_le (min_le_left _ _)) fix g.thin
  have clear : ((M ∘ f) r).2 ∉ ErrorFootprint (M ∘ f) (Ico t r) (Ioc r R) := by
    have e : ((M ∘ f) r).2 = ((M ∘ f) t).2 := by
      simp only [Function.comp_apply,fixed r (Or.inr rfl),fixed t (Or.inl rfl),q]
    rw [e]
    exact g.clear
  obtain ⟨N,a',s',fix',o,y⟩ := g.frame.open_motion fr' (fun _ => g.clear) clear _ (half_pos a)
  exact ⟨M.trans N,g.approx.trans a',small_pair (fun x => (sm x).trans_le (min_le_right _ _)) s',
    fixed_trans fix fix',o,y⟩

end
end Tame.Level
end

/-! ## Intrexagon.AngularCoordinates -/
section

/-!
# Looking at one mark from another angle

The angle is read with the origin at the target t. The same
denominator is used for all viewers and their angle charts.
-/
namespace Tame.Angle
open Set Filter Topology Placed Chord Support
noncomputable section

variable {J : Camera} {K : Knot} {p t a b c d i j k x y v s L : ℝ} {F : Set ℝ}

def depth (J : Camera) (K : Knot) (t i : ℝ) := J.L (ray K t i)

def factor (J : Camera) (K : Knot) (t p i : ℝ) := depth J K t i * alt J K p i

def reciprocal (J : Camera) (K : Knot) (t p i : ℝ) := (factor J K t p i)⁻¹

def SameAngle (J : Camera) (K : Knot) (t p i : ℝ) :=
  depth J K t i ≠ 0 ∧ proj J K t i = proj J K t p

def Central (J : Camera) (K : Knot) (t p i : ℝ) :=
  front J K p i ∧ proj J K p i = proj J K p t

theorem depth_ct (J : Camera) (K : Knot) (t : ℝ) : Continuous (depth J K t) :=
  J.L.continuous.comp (K.continuous.sub continuous_const)

theorem angle_ct (n : depth J K t i ≠ 0) : ContinuousAt (proj J K t) i := by
  have c := (depth_ct J K t).continuousAt.inv₀ n
  have cr := K.continuous.sub (continuous_const (y := K.curve t))
  exact (c.mul (J.X.continuous.comp cr).continuousAt).prodMk_nhds
    (c.mul (J.Y.continuous.comp cr).continuousAt)

@[simp] theorem depth_self (J : Camera) (K : Knot) (t : ℝ) : depth J K t t = 0 := by
  simp [depth,ray]

theorem depth_change (J : Camera) (K : Knot) (t p i : ℝ) :
    J.L (ray K p i) = depth J K t i - depth J K t p := by
  simp only [depth,ray,map_sub,sub_sub_sub_cancel_right]

theorem faces : front J K p t ↔ depth J K t p < 0 := by
  rw [front,depth_change J K t,depth_self,zero_sub,neg_pos]

theorem center (n : depth J K t p < 0) : proj J K p t = proj J K t p := by
  have e : ray K p t = -ray K t p := by simp [ray]
  simp [proj,alt,e]

theorem factor_eq (t : ℝ) (fi : J.L (ray K p i) ≠ 0) :
    factor J K t p i = 1 + depth J K t p * alt J K p i := by
  have k : J.L (ray K p i) * alt J K p i = 1 := mul_inv_cancel₀ fi
  rw [depth_change J K t,sub_mul,sub_eq_iff_eq_add] at k
  exact k

theorem factor_lt (n : depth J K t p < 0) (fi : front J K p i)
    (fj : front J K p j) (l : alt J K p i < alt J K p j) :
    factor J K t p j < factor J K t p i := by
  rw [factor_eq _ (ne_of_gt fi),factor_eq _ (ne_of_gt fj)]
  exact add_lt_add_right (mul_lt_mul_of_neg_left l n) _

theorem read_coord (F : Space →L[ℝ] ℝ) (n : depth J K t p ≠ 0) (m : depth J K t i ≠ 0)
    (f : J.L (ray K p i) ≠ 0) :
    alt J K p i * F (ray K p i) = alt J K t p * F (ray K t p) +
    factor J K t p i * (alt J K t i * F (ray K t i) - alt J K t p * F (ray K t p)) := by
  have e : ray K p i = ray K t i - ray K t p := (sub_sub_sub_cancel_right _ _ _).symm
  have hi : (factor J K t p i) * alt J K t i = alt J K p i := by
    change (depth J K t i * _) * (depth J K t i)⁻¹ = _
    rw [mul_comm (depth _ _ _ i),mul_assoc,mul_inv_cancel₀ m,mul_one]
  have hp : (factor J K t p i) * alt J K t p = alt J K t p + alt J K p i := by
    rw [factor_eq _ f,add_mul,one_mul,mul_comm (depth _ _ _ p),mul_assoc]
    change _ + _ * (depth J K t p * (depth J K t p)⁻¹) = _
    rw [mul_inv_cancel₀ n,mul_one]
  rw [e,map_sub]
  linear_combination - F (ray K t i) * hi + F (ray K t p) * hp

theorem read (n : depth J K t p ≠ 0) (m : depth J K t i ≠ 0)
    (f : front J K p i) :
    proj J K p i = proj J K t p + factor J K t p i • (proj J K t i - proj J K t p) :=
  Prod.ext (read_coord J.X n m (ne_of_gt f)) (read_coord J.Y n m (ne_of_gt f))

theorem SameAngle.central (m : SameAngle J K t p i) (n : depth J K t p < 0)
    (f : front J K p i) : Central J K t p i := by
  refine ⟨f,?_⟩
  rw [read n.ne m.1 f,m.2,sub_self,smul_zero,add_zero,center n]

theorem Central.angle (h : Central J K t p i) (f : Faithful J) (n : depth J K t p < 0)
    (s : K.curve i ≠ K.curve t) : SameAngle J K t p i := by
  have m : depth J K t i ≠ 0 := by
    intro e
    have d := depth_change J K t p i
    rw [e,zero_sub] at d
    have k : alt J K p i = alt J K p t := by
      rw [alt,alt,d,depth_change J K t p t,depth_self,zero_sub]
    have r := Graph.same_beam f (faces.mpr n) h.1 h.2.symm
    rw [k,div_self (faces.mpr n).pos.ne',one_smul] at r
    exact s (sub_left_inj.mp r)
  refine ⟨m,?_⟩
  have a := h.2
  rw [read n.ne m h.1,center n,add_eq_left] at a
  exact sub_eq_zero.mp ((smul_eq_zero.mp a).resolve_left (mul_ne_zero m h.1.pos.ne'))

end
end Tame.Angle
end

/-! ## Intrexagon.AngularPersistent -/
section

/-!
# Uniform comparisons at a central fiber
-/
namespace Tame.Angle
open Set Filter Topology Placed Chord Support
noncomputable section

variable {J : Camera} {K : Knot} {p t a b c d i j k x y z u v w r R : ℝ} {D : Set ℝ}
  {A B T : Pt}
open Graph
open scoped NNReal

/-- A cone test that applies on the same two time intervals for a neighborhood
of viewers. The order is by increasing projected height. -/
structure Persistent (J : Camera) (K : Knot) (t p i j : ℝ) (D : Set ℝ)
    (m : ℝ) (S T : Set ℝ) : Prop where
  nonneg : 0 ≤ m
  left : S ∈ 𝓝 i
  right : T ∈ 𝓝 j
  keep : ∀ᶠ q in 𝓝[D] p, depth J K t q < 0 ∧
    ∀ x ∈ S, ∀ y ∈ T, front J K q x ∧ front J K q y ∧
    alt J K q x < alt J K q y ∧ ConeBound J K q m x y

def Regular (J : Camera) (K : Knot) (D : Set ℝ) (p : ℝ) :=
  ∃ h : p ∈ D, Typical J K (Subtype.val : D → ℝ) ⟨p,h⟩

theorem persistent (g : Regular J K D p) (neg : depth J K t p < 0)
    (bond : Level.Bond J K p i j) (weak : ¬ OrdinaryFull J K p i j) :
    ∃ (a b : ℚ) (m : ℝ) (S T : Set ℝ), (b:ℝ) ≠ 0 ∧
      Persistent (look J a b) K t p i j D m S T := by
  obtain ⟨mp,h⟩ := g
  obtain ⟨a,b,n,nz,bd⟩ := rational_test bond.low bond.high bond.same weak
  obtain ⟨A,B,ia,jb,_,P⟩ := patch_inside (J := look J a b) bond.low bond.high bond.lt.ne univ_mem bd
  let w : D := ⟨p,mp⟩
  have k := h.cone a b n A B P
  have k' : ∀ᶠ q in 𝓝[D] p, BoundOn (look J a b) K q n (times A) (times B) := by
    rw [← map_nhds_subtype_val w]
    exact k
  have r : ∀ᶠ z : ℝ × Marks in 𝓝 (p,i,j), front J K z.1 z.2.1 ∧
      front J K z.1 z.2.2 ∧ alt J K z.1 z.2.1 < alt J K z.1 z.2.2 := by
    have q := continuous_fst.tendsto (p,i,j)
    have u := continuous_snd.tendsto (p,i,j)
    obtain ⟨l,x,_⟩ := bond.low.near q u.fst_nhds
    obtain ⟨r,y,_⟩ := bond.high.near q u.snd_nhds
    filter_upwards [l,r,x.eventually_lt y bond.lt] with a h₁ h₂ h₃ using ⟨h₁,h₂,h₃⟩
  obtain ⟨Q,mq,R,mr,v⟩ := mem_nhds_prod_iff.mp r
  obtain ⟨S,ms,T,mt,u⟩ := mem_nhds_prod_iff.mp mr
  refine ⟨a,b,n,times A ∩ S,times B ∩ T,nz,by positivity,inter_mem ia ms,inter_mem jb mt,?_⟩
  have nq := ((depth_ct J K t).tendsto p).eventually (gt_mem_nhds neg)
  filter_upwards [k',mem_nhdsWithin_of_mem_nhds mq,nq.filter_mono nhdsWithin_le_nhds]
    with q c m d
  refine ⟨d,?_⟩
  intro x hx y hy
  obtain ⟨f,g,l⟩ := v (show (q,x,y) ∈ Q ×ˢ R from ⟨m,u ⟨hx.2,hy.2⟩⟩)
  exact ⟨f,g,l,by simpa using c x hx.1 y hy.1⟩

end
end Tame.Angle
end

/-! ## Intrexagon.AngularExchange -/
section

/-!
# Exchanging viewing angles
-/
namespace Tame.Angle
open Set Filter Topology Placed Chord Support
noncomputable section

variable {J : Camera} {K : Knot} {p t a b c d i j k x y z u v r s : ℝ} {D V : Set ℝ} {A B : Pt}
  {C H U : Set Pt}
open Graph
open scoped NNReal

/-- Local angular coverage. The neighborhood of the viewing mark is taken
relative to the compact set of viewers. -/
structure Coverage (J : Camera) (K : Knot) (t p : ℝ) (D : Set ℝ) (C : Set Pt) : Prop where
  compact : IsCompact C
  mem : proj J K t p ∈ C
  neg : depth J K t p < 0
  see : ∀ V ∈ 𝓝[D] p, proj J K t '' V ∈ 𝓝[C] (proj J K t p)
  hit : ∀ i, SameAngle J K t p i → ∀ V ∈ 𝓝 i, proj J K t '' V ∈ 𝓝[C] (proj J K t p)
  approach : ∃ᶠ i in 𝓝 t, SameAngle J K t p i

def Wide (C : Set Pt) (A : Pt) (a b : ℝ) : Prop :=
  ∀ U ∈ 𝓝[C] A, (fun B => (shear a b B).1) '' U ∈ 𝓝 (shear a b A).1

def Over (J : Camera) (K : Knot) (t : ℝ) (V : Set ℝ) (A : Pt) : Prop :=
  ∃ i ∈ V, depth J K t i ≠ 0 ∧ proj J K t i = A

theorem Coverage.others (h : Coverage J K t p D C) (m : SameAngle J K t p i)
    (v : V ∈ 𝓝 i) : ∀ᶠ A in 𝓝[C] (proj J K t p), Over J K t V A := by
  have e := (depth_ct J K t).continuousAt.eventually_ne m.1
  filter_upwards [h.hit i m _ (inter_mem v e)] with A ⟨x,⟨u,d⟩,f⟩ using ⟨x,u,d,f⟩

theorem Coverage.angles (h : Coverage J K t p D C) (m : i = t ∨ SameAngle J K t p i)
    (v : V ∈ 𝓝 i) : ∀ᶠ A in 𝓝[C] (proj J K t p), Over J K t V A := by
  rcases m with rfl|u
  · obtain ⟨x,g,z⟩ := (h.approach.and_eventually (eventually_eventually_nhds.mpr v)).exists
    exact h.others g z
  exact h.others u v

theorem exchange_bound (n : depth J K t p < 0) (l : front J K p i)
    (r : front J K p j) (d : alt J K p i < alt J K p j)
    (s : ConeBound J K p x i j) (ni : depth J K t i ≠ 0) (nj : depth J K t j ≠ 0)
    (view : proj J K t p = A) (u : proj J K t i = B) (v : proj J K t j = B) :
    B.2 - A.2 ≤ x * |B.1 - A.1| := by
  have pos := sub_pos.mpr (factor_lt n l r d)
  have eq : proj J K p i - proj J K p j =
      (factor J K t p i - factor J K t p j) • (B-A) := by
    rw [read n.ne ni l,read n.ne nj r,view,u,v,sub_smul]
    abel
  change (proj J K p i - proj J K p j).2 ≤ x * |(proj J K p i - proj J K p j).1| at s
  rw [eq,Prod.smul_snd,Prod.smul_fst,smul_eq_mul,smul_eq_mul,abs_mul,abs_of_pos pos,
    mul_left_comm] at s
  exact le_of_mul_le_mul_left s pos

variable {m : ℝ} {S R' : Set ℝ}

theorem Persistent.exchange (h : Persistent (look J a b) K t p i j D m S R')
    (c : Coverage J K t p D C) (l : i = t ∨ SameAngle J K t p i)
    (r : j = t ∨ SameAngle J K t p j) :
    ∃ H ∈ 𝓝[C] (proj J K t p), H ⊆ C ∧ IsCompact H ∧
      Engulf.Cone (shear a b '' H) (shear a b '' H) m := by
  have meet := inter_mem (c.angles l h.left) (inter_mem (c.angles r h.right) (c.see _ h.keep))
  obtain ⟨ε,pe,sub⟩ := Metric.mem_nhdsWithin_iff.mp meet
  let H := C ∩ Metric.closedBall (proj J K t p) (ε / 2)
  have parts {A} (a : A ∈ H) := sub
    (show A ∈ Metric.ball (proj J K t p) ε ∩ C from
      ⟨Metric.mem_ball.mpr ((Metric.mem_closedBall.mp a.2).trans_lt (half_lt_self pe)),a.1⟩)
  refine ⟨H,inter_mem_nhdsWithin _ (Metric.closedBall_mem_nhds _ (half_pos pe)),
    inter_subset_left,c.compact.inter_right Metric.isClosed_closedBall,?_⟩
  rintro _ ⟨B,v,rfl⟩ _ ⟨A,u,rfl⟩
  obtain ⟨⟨x,mx,nx,ex⟩,⟨y,my,ny,ey⟩,_⟩ := parts v
  obtain ⟨q,⟨n,k⟩,e⟩ := (parts u).2.2
  obtain ⟨f,g,d,s⟩ := k x mx y my
  exact exchange_bound n f g d s nx ny (by rw [proj_look,e]) (by rw [proj_look,ex])
    (by rw [proj_look,ey])

end
end Tame.Angle
end

/-! ## Intrexagon.AngularGraph -/
section

/-!
# The full graph patch at a weak comparison
-/
namespace Tame.Angle
open Set Filter Topology Placed Chord Support
noncomputable section

variable {J : Camera} {K : Knot} {p t a b c d i j k x y u v w r s : ℝ} {D : Set ℝ} {A B T : Pt}
  {C H U : Set Pt}
open Graph
open scoped NNReal

structure GraphAt (C : Set Pt) (A : Pt) (a b : ℝ) (g : ℝ → ℝ) : Prop where
  nz : b ≠ 0
  lip : ∃ M, LipschitzWith M g
  graph : ∀ᶠ B in 𝓝[C] A, g (shear a b B).1 = (shear a b B).2
  interval : ∀ U ∈ 𝓝[C] A,
    ∀ᶠ x in 𝓝 (shear a b A).1, (x,g x) ∈ shear a b '' U

variable {m : ℝ} {S R' : Set ℝ}

theorem Persistent.graph (h : Persistent (look J a b) K t p i j D m S R')
    (n : b ≠ 0) (c : Coverage J K t p D C) (l : i = t ∨ SameAngle J K t p i)
    (r : j = t ∨ SameAngle J K t p j) (w : Wide C (proj J K t p) a b) :
    ∃ g, GraphAt C (proj J K t p) a b g := by
  obtain ⟨H,u,_,k,e⟩ := h.exchange c l r
  have kc := k.image (cont_shear a b)
  have ne : (shear a b '' H).Nonempty :=
    ⟨_,mem_image_of_mem _ (mem_of_mem_nhdsWithin c.mem u)⟩
  obtain ⟨g,q⟩ := e.tight h.nonneg (lt_add_one m) kc kc ne ne
  have eq (B) (v : B ∈ H) : g (shear a b B).1 = (shear a b B).2 :=
    le_antisymm (q.upper _ (mem_image_of_mem _ v)) (q.lower _ (mem_image_of_mem _ v))
  refine ⟨g,n,⟨⟨_,q.pos⟩,?_⟩,?_,?_⟩
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq,Real.dist_eq,abs_sub_le_iff]
    exact ⟨q.bound _ _,by rw [abs_sub_comm x y]; exact q.bound y x⟩
  · filter_upwards [u] with B v using eq B v
  intro U v
  filter_upwards [w _ (inter_mem u v)] with x ⟨B,⟨bh,bu⟩,ex⟩
  exact ⟨B,bu,Prod.ext ex (by rw [← ex]; exact (eq B bh).symm)⟩

def Broad (C : Set Pt) (A : Pt) :=
  ∀ a b : ℚ, (b:ℝ) ≠ 0 → Wide C A a b

theorem Central.either (h : Central J K t p i) (f : Faithful J) (n : depth J K t p < 0)
    (ht : t ∈ Ioo (p-1) p) (hi : i ∈ Ioo (p-1) p) :
    i = t ∨ SameAngle J K t p i := by
  by_cases s : K.curve i = K.curve t
  · have d := View.self_inj K (p-1)
    rw [sub_add_cancel] at d
    exact Or.inl (d hi ht s)
  exact Or.inr (h.angle f n s)

/-- A weak comparison of two central hits at a regular viewer admits a
rational frame, uniform inequality and a full local Lipschitz graph. -/
theorem graph_of_weak (c : Coverage J K t p D C) (w : Broad C (proj J K t p))
    (f : Faithful J) (v : Regular J K D p) (ht : t ∈ Ioo (p-1) p)
    (hi : i ∈ Ioo (p-1) p) (hj : j ∈ Ioo (p-1) p)
    (bond : Level.Bond J K p i j) (cent : proj J K p i = proj J K p t)
    (weak : ¬ OrdinaryFull J K p i j) :
    ∃ (a b : ℚ) (m : ℝ) (S T : Set ℝ) (g : ℝ → ℝ),
      Persistent (look J a b) K t p i j D m S T ∧ GraphAt C (proj J K t p) a b g := by
  obtain ⟨a,b,m,S,T,n,h⟩ := persistent v c.neg bond weak
  have l : Central J K t p i := ⟨bond.low,cent⟩
  have r : Central J K t p j := ⟨bond.high,bond.same.symm.trans cent⟩
  obtain ⟨g,q⟩ := h.graph n c (l.either f c.neg ht hi) (r.either f c.neg ht hj) (w a b n)
  exact ⟨a,b,m,S,T,g,h,q⟩

end
end Tame.Angle
end

/-! ## Intrexagon.AngularChord -/
section

/-! # Two chord tests for convexity on an interval

When the moving point is between the fixed points it suffices to pass
one interpolation test per chord. In the other case a drop on the right
must give a rise a controlled distance to the left.
-/
namespace Tame.Angle
open Set Filter Topology Placed Chord Support
noncomputable section

variable {p t a b c d j k x y z u v w r s : ℝ} {I : Set ℝ}
variable {g f : ℝ → ℝ} {M : ℝ}

open AffineMap

def Inside (I : Set ℝ) (f : ℝ → ℝ) :=
  ∀ x ∈ I, ∀ y ∈ I, x < y → f x ≤ 0 → f y ≤ 0 → ∃ z ∈ Ioo x y, f z ≤ 0

def Rise (I : Set ℝ) (f : ℝ → ℝ) (M : ℝ) :=
  ∀ x ∈ I, ∀ y ∈ I, x < y → f y < f x →
    ∃ z ∈ Icc (lineMap x y (-M)) x, f x < f z

theorem Inside.nonpos (d : Inside I f) (h : Continuous f) (u : Icc a b ⊆ I)
    (hx : x ∈ Ioo a b) (l : f a ≤ 0) (r : f b ≤ 0) : f x ≤ 0 := by
  by_contra! p
  have k := isClosed_le h (continuous_const (y := (0:ℝ)))
  obtain ⟨y,⟨m,e⟩,s⟩ := (isCompact_Icc.inter_right k).exists_isMaxOn
    ⟨_,left_mem_Icc.mpr hx.1.le,l⟩ continuous_id.continuousOn
  obtain ⟨z,⟨n,g⟩,t⟩ := (isCompact_Icc.inter_right k).exists_isMinOn
    ⟨_,right_mem_Icc.mpr hx.2.le,r⟩ continuous_id.continuousOn
  have yx := m.2.lt_of_ne (show y ≠ x from fun e' => p.not_ge (e' ▸ e))
  have xz := n.1.lt_of_ne (show x ≠ z from fun e' => p.not_ge (e'.symm ▸ g))
  obtain ⟨w,⟨j,v⟩,o⟩ := d y (u ⟨m.1,(yx.trans hx.2).le⟩)
    z (u ⟨(hx.1.trans xz).le,n.2⟩) (yx.trans xz) e g
  rcases le_total w x with q|q
  · exact j.not_ge (s (show w ∈ _ from ⟨⟨m.1.trans j.le,q⟩,o⟩))
  exact v.not_ge (t (show w ∈ _ from ⟨⟨q,v.le.trans n.2⟩,o⟩))

theorem Rise.nonpos (d : Rise I f M) (h : Continuous f) (u : Icc a b ⊆ I)
    (hx : x ∈ Ioo a b) (l : f a ≤ 0) (r : f b ≤ 0) : f x ≤ 0 := by
  by_contra! p
  obtain ⟨y,m,s⟩ := isCompact_Icc.exists_isMaxOn
    ⟨x,Ioo_subset_Icc_self hx⟩ h.continuousOn
  obtain ⟨z,⟨n,e⟩,t⟩ := (isCompact_Icc.inter_right (isClosed_eq h
    (continuous_const (y := f y)))).exists_isMaxOn ⟨y,m,rfl⟩ continuous_id.continuousOn
  change f z = f y at e
  have k : 0 < f z := e.symm ▸ p.trans_le (s (Ioo_subset_Icc_self hx))
  have az := n.1.lt_of_ne (fun f => k.not_ge (f ▸ l))
  have zb := n.2.lt_of_ne (fun f => k.not_ge (f.symm ▸ r))
  have g : ∀ᶠ w in 𝓝 z, a < lineMap z w (-M) :=
    (show Continuous (fun w => lineMap z w (-M)) by
      simp only [lineMap_apply_ring]; fun_prop).continuousAt.eventually
      (lt_mem_nhds (by simpa using az))
  obtain ⟨w,⟨q,v⟩,j⟩ := ((g.and (gt_mem_nhds zb)).filter_mono
    (nhdsWithin_le_nhds (s := Ioi z)) |>.and self_mem_nhdsWithin).exists
  change z < w at j
  change w < b at v
  have mw : w ∈ Icc a b := ⟨(az.trans j).le,v.le⟩
  have ow : f w < f z := ((s mw).trans e.ge).lt_of_ne fun ew =>
    j.not_ge (t (show w ∈ _ from ⟨mw,ew.trans e⟩))
  obtain ⟨b',m',r'⟩ := d z (u n) w (u mw) j ow
  exact r'.not_ge ((s (show b' ∈ Icc a b from ⟨q.le.trans m'.1,m'.2.trans n.2⟩)).trans e.ge)

end
end Tame.Angle
end

/-! ## Intrexagon.AngularWeights -/
section

/-! # Interpolation with a bounded nondegenerate ratio -/
namespace Tame.Angle
open Set Filter Topology Placed Chord Support
noncomputable section

variable {p a b c d k x y z u v w r s : ℝ} {I : Set ℝ} {A B : Pt}

structure Ratio (r M s : ℝ) : Prop where
  left : 0 < r*s
  right : 0 < (1-r)*(1-s)
  bound : |s| < M

open AffineMap

def Tested (I : Set ℝ) (f : ℝ → ℝ) (r M : ℝ) :=
  ∀ x ∈ I, ∀ y ∈ I, ∃ s, Ratio r M s ∧
    s*(1-s)*(f (lineMap x y s) - lineMap (f x) (f y) s) ≤ 0

variable {f : ℝ → ℝ} {M : ℝ}

theorem Tested.inner (h : Tested I f r M) (pr : 0 ≤ r) (sr : r ≤ 1) :
    Inside I f := by
  intro x hx y hy lt l q
  obtain ⟨s,u,k⟩ := h x hx y hy
  have a := pos_of_mul_pos_right u.left pr
  have b := pos_of_mul_pos_right u.right (sub_nonneg.mpr sr)
  refine ⟨_,⟨(left_lt_lineMap_iff_pos lt).mpr a,
    (lineMap_lt_right_iff_lt_one lt).mpr (sub_pos.mp b)⟩,?_⟩
  apply (sub_nonpos.mp (nonpos_of_mul_nonpos_right k (mul_pos a b))).trans
  simpa using lineMap_mono_endpoints l q a.le (sub_pos.mp b).le

theorem Tested.negative (h : Tested I f r M) (pr : r < 0) : Rise I f M := by
  intro x hx y hy lt l
  obtain ⟨s,u,k⟩ := h x hx y hy
  have a := neg_of_mul_pos_right u.left pr.le
  have b := sub_pos.mpr (a.trans zero_lt_one)
  refine ⟨_,⟨lineMap_mono lt.le (abs_lt.mp u.bound).1.le,
    (lineMap_le_left_iff_nonpos lt).mpr a.le⟩,?_⟩
  apply lt_of_lt_of_le _ (sub_nonneg.mp (nonneg_of_mul_nonpos_right k
    (mul_neg_of_neg_of_pos a b)))
  rw [lineMap_apply_ring']
  exact lt_add_of_pos_left _ (mul_pos_of_neg_of_neg a (sub_neg.mpr l))

theorem Tested.flip (h : Tested I f r M) : Tested I f (1-r) (1+M) := by
  intro x hx y hy
  obtain ⟨s,u,k⟩ := h y hy x hx
  have b : |1-s| < 1+M := (abs_sub _ _).trans_lt (by simpa using add_lt_add_right u.bound 1)
  refine ⟨1-s,⟨u.right,by simpa using u.left,b⟩,?_⟩
  rwa [lineMap_apply_one_sub,lineMap_apply_one_sub,sub_sub_cancel,mul_comm (1-s)]

/-- Subtract the chord on the unit interval. The test commutes with both
the parametrization of the chord and the subtraction of its height. -/
theorem Tested.convex (h : Tested I f r M) (c : Continuous f) (v : Convex ℝ I) :
    ConvexOn ℝ I f := by
  apply LinearOrder.convexOn_of_lt v
  intro x hx y hy _ a b ha hb ab
  let L : ℝ →ᵃ[ℝ] ℝ := lineMap x y
  let G : ℝ →ᵃ[ℝ] ℝ := lineMap (f x) (f y)
  let g := fun t => f (L t) - G t
  have e : Continuous g := by simp only [g,L,G,lineMap_apply_ring]; fun_prop
  have test : Tested (Icc 0 1) g r M := by
    intro u m w n
    obtain ⟨s,t,k⟩ := h (L u) (v.lineMap_mem hx hy m) (L w) (v.lineMap_mem hx hy n)
    refine ⟨s,t,?_⟩
    unfold g
    have d := lineMap_vsub_lineMap (f (L u)) (f (L w)) (G u) (G w) s
    simp only [vsub_eq_sub] at d
    rw [L.apply_lineMap,G.apply_lineMap,← d,sub_sub_sub_cancel_right]
    exact k
  have j : b ∈ Ioo (0:ℝ) 1 := ⟨hb,ab ▸ lt_add_of_pos_left b ha⟩
  have l : g 0 ≤ 0 := by simp [g,L,G]
  have q : g 1 ≤ 0 := by simp [g,L,G]
  have t : g b ≤ 0 := by
    rcases lt_or_ge r 0 with hr|hr
    · exact (test.negative hr).nonpos e Subset.rfl j l q
    rcases lt_or_ge 1 r with sr|sr
    · exact (test.flip.negative (sub_neg.mpr sr)).nonpos e Subset.rfl j l q
    exact (test.inner hr sr).nonpos e Subset.rfl j l q
  simpa only [L,G,lineMap_apply_module,sub_eq_of_eq_add ab.symm] using sub_nonpos.mp t

end
end Tame.Angle
end

/-! ## Intrexagon.AngularCover -/
section

/-!
# Minimal compact representatives of an angular image

Everything here works for a continuous map on a compact set. The
codomain of the restricted map is the relative space of angles.
-/
namespace Tame.Angle
open Set Filter Topology
noncomputable section

variable {X Y : Type} [TopologicalSpace X] [T2Space X] [TopologicalSpace Y] [T2Space Y]
  {f : X → Y} {A D : Set X} {C : Set Y}

structure MinimalCover (f : X → Y) (D : Set X) (C : Set Y) : Prop where
  compact : IsCompact D
  cont : ContinuousOn f D
  onto : f '' D = C
  least : ∀ E ⊆ D, IsCompact E → C ⊆ f '' E → D ⊆ E

theorem minimal_cover (k : IsCompact A) (c : ContinuousOn f A)
    (j : IsCompact C) (cover : C ⊆ f '' A) : ∃ D ⊆ A, MinimalCover f D C := by
  let S := {B | B ⊆ A ∧ IsCompact B ∧ f '' B = C}
  let B := A ∩ f ⁻¹' C
  have base : B ∈ S := by
    refine ⟨inter_subset_left,k.of_isClosed_subset
      (c.preimage_isClosed_of_isClosed k.isClosed j.isClosed) inter_subset_left,?_⟩
    apply Subset.antisymm
    · rintro _ ⟨x,m,rfl⟩
      exact m.2
    intro y hy
    obtain ⟨x,m,rfl⟩ := cover hy
    exact ⟨x,⟨m,hy⟩,rfl⟩
  have step (s : Set (Set X)) (hs : s ⊆ S) (ch : IsChain (· ⊆ ·) s) (ne : s.Nonempty) :
      ∃ B ∈ S, ∀ t ∈ s, B ⊆ t := by
    obtain ⟨b,m⟩ := ne
    have sb := sInter_subset_of_mem m
    have sub : ⋂₀ s ⊆ A := sb.trans (hs m).1
    have cl : IsClosed (⋂₀ s) := isClosed_sInter fun _ n => (hs n).2.1.isClosed
    refine ⟨_,⟨sub,k.of_isClosed_subset cl sub,?_⟩,fun _ t => sInter_subset_of_mem t⟩
    refine Subset.antisymm ((image_mono sb).trans (hs m).2.2.subset) ?_
    intro y hy
    let W (i : s) := i.val ∩ f ⁻¹' {y}
    have dir : Directed (· ⊇ ·) W := by
      intro i j
      rcases ch.total i.property j.property with l|l
      · exact ⟨i,Subset.rfl,inter_subset_inter_left _ l⟩
      exact ⟨j,inter_subset_inter_left _ l,Subset.rfl⟩
    have full (i : s) : (W i).Nonempty := by
      obtain ⟨x,a,rfl⟩ := (hs i.property).2.2.symm.subset hy
      exact ⟨x,a,rfl⟩
    have clo (i : s) : IsClosed (W i) :=
      (c.mono (hs i.property).1).preimage_isClosed_of_isClosed
        (hs i.property).2.1.isClosed isClosed_singleton
    have cp (i : s) : IsCompact (W i) :=
      (hs i.property).2.1.of_isClosed_subset (clo i) inter_subset_left
    have : Nonempty s := ⟨⟨b,m⟩⟩
    obtain ⟨x,w⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
      W dir full cp clo
    exact ⟨x,mem_sInter.mpr fun _ h => (mem_iInter.mp w ⟨_,h⟩).1,(mem_iInter.mp w ⟨b,m⟩).2⟩
  obtain ⟨D,_,h⟩ := zorn_superset_nonempty S step B base
  obtain ⟨v,a,e⟩ := h.1
  refine ⟨D,v,a,c.mono v,e,?_⟩
  intro E s k d
  exact h.2 ⟨s.trans v,k,Subset.antisymm ((image_mono s).trans e.subset) d⟩ s

variable (h : MinimalCover f D C)

def MinimalCover.map (h : MinimalCover f D C) (x : D) : C :=
  ⟨f x,h.onto.subset (mem_image_of_mem _ x.property)⟩

omit [T2Space X] [T2Space Y] in
theorem MinimalCover.continuous : Continuous h.map :=
  h.cont.domRestrict.subtype_mk _

omit [T2Space X] [T2Space Y] in
theorem MinimalCover.surj : Function.Surjective h.map := by
  intro y
  obtain ⟨x,m,e⟩ := h.onto.symm.subset y.property
  exact ⟨⟨x,m⟩,Subtype.ext e⟩

omit [T2Space X] in
theorem MinimalCover.closed : IsClosedMap h.map := by
  let _ : CompactSpace D := isCompact_iff_compactSpace.mp h.compact
  exact h.continuous.isClosedMap

omit [T2Space X] [T2Space Y] in
theorem MinimalCover.fiber_inside {U : Set D} (o : IsOpen U) (n : U.Nonempty) :
    ∃ y : C, ∀ x, h.map x = y → x ∈ U := by
  let _ : CompactSpace D := isCompact_iff_compactSpace.mp h.compact
  by_contra! k
  let E := Subtype.val '' Uᶜ
  have sub : E ⊆ D := by rintro _ ⟨x,_,rfl⟩; exact x.property
  have v := h.least E sub (o.isClosed_compl.isCompact.image continuous_subtype_val) (by
    intro y my
    obtain ⟨x,e,z⟩ := k ⟨y,my⟩
    exact ⟨x,mem_image_of_mem _ z,congrArg Subtype.val e⟩)
  obtain ⟨x,m⟩ := n
  obtain ⟨z,b,e⟩ := v x.property
  exact b ((Subtype.ext e : z = x).symm ▸ m)

theorem MinimalCover.open_part {U : Set D} (o : IsOpen U) (n : U.Nonempty) :
    ∃ V : Set C, IsOpen V ∧ V.Nonempty ∧ V ⊆ h.map '' U := by
  obtain ⟨y,p⟩ := h.fiber_inside o n
  refine ⟨(h.map '' Uᶜ)ᶜ,(h.closed _ o.isClosed_compl).isOpen_compl,⟨y,?_⟩,?_⟩
  · rintro ⟨x,u,e⟩
    exact u (p x e)
  intro v m
  obtain ⟨x,rfl⟩ := h.surj v
  exact mem_image_of_mem _ (by_contra fun a => m (mem_image_of_mem _ a))

theorem MinimalCover.nowhere {E : Set D} (k : IsNowhereDense E) :
    IsNowhereDense (h.map '' E) := by
  have a := h.closed (closure E) isClosed_closure
  have sub := closure_minimal (image_mono (subset_closure (s := E))) a
  rw [IsNowhereDense,Set.eq_empty_iff_forall_notMem]
  intro y m
  let V := interior (closure (h.map '' E))
  have op : IsOpen (h.map ⁻¹' V) := isOpen_interior.preimage h.continuous
  obtain ⟨x,rfl⟩ := h.surj y
  have n : (h.map ⁻¹' V \ closure E).Nonempty := by
    by_contra none
    have p : h.map ⁻¹' V ⊆ closure E := fun x mx => by_contra fun t => none ⟨x,mx,t⟩
    exact (show x ∈ interior (closure E) from interior_maximal p op m) |>
      fun t => notMem_empty _ (k ▸ t)
  obtain ⟨y,w⟩ := h.fiber_inside (op.sdiff isClosed_closure) n
  obtain ⟨x,e⟩ := h.surj y
  have my : y ∈ V := e ▸ (show h.map x ∈ V from (w _ e).1)
  obtain ⟨i,z,g⟩ := sub (interior_subset my)
  exact (w i g).2 z

theorem MinimalCover.meagre {E : Set D} (m : IsMeagre E) : IsMeagre (h.map '' E) := by
  obtain ⟨S,y,c,s⟩ := isMeagre_iff_countable_union_isNowhereDense.mp m
  refine (isMeagre_biUnion c (f := fun t => h.map '' t)
    (fun t mt => (h.nowhere (y t mt)).isMeagre)).mono ?_
  rintro _ ⟨x,m,rfl⟩
  obtain ⟨t,a,b⟩ := mem_sUnion.mp (s m)
  exact mem_iUnion₂.mpr ⟨t,a,mem_image_of_mem _ b⟩

theorem MinimalCover.transfer {P : D → Prop} (p : ∀ᶠ x in residual D, P x) :
    ∀ᶠ y in residual C, ∀ x, h.map x = y → P x := by
  have k : IsMeagre {x | ¬ P x} := by
    unfold IsMeagre
    filter_upwards [p] with x v using not_not.mpr v
  filter_upwards [show (h.map '' {x | ¬ P x})ᶜ ∈ residual C from h.meagre k]
    with y m x e using by_contra fun n => m ⟨x,n,e⟩

theorem compact_viewers (k : IsCompact A) (c : ContinuousOn f A)
    (j : IsCompact C) (cover : C ⊆ f '' A) :
    ∃ D ⊆ A, ∃ h : MinimalCover f D C, ∀ E : Set D, IsMeagre E → IsMeagre (h.map '' E) := by
  obtain ⟨D,s,h⟩ := minimal_cover k c j cover
  exact ⟨D,s,h,fun _ => h.meagre⟩

end
end Tame.Angle
end

/-! ## Intrexagon.AngularRich -/
section

/-!
# The angle space of a window with no planar subwindow
-/
namespace Tame.Angle
open Set Filter Topology Placed Chord Support
noncomputable section

variable {J : Camera} {K : Knot} {t a d i j k x y z u v w r s L : ℝ} {I D F V : Set ℝ}
  {C H U : Set Pt}

def Spans (J : Camera) (H : Set Pt) :=
  ∀ F : View.Form, F ≠ 0 → ∃ v : Space, J.L v = 1 ∧ (J.X v,J.Y v) ∈ H ∧ F v ≠ 0

def Rich (J : Camera) (C : Set Pt) :=
  ∀ U : Set Pt, IsOpen U → (U ∩ C).Nonempty →
    ∃ H ⊆ U ∩ C, IsPreconnected H ∧ Spans J H

def Bent (K : Knot) (t : ℝ) (I : Set ℝ) :=
  ∀ V ⊆ I, View.Window K t V → ¬ View.Planar K t V

theorem choose_at (w : View.Window K t I) (m : x ∈ I) :
    ∃ J : Camera, Faithful J ∧ depth J K t x < 0 := by
  obtain ⟨y,my,off⟩ := w.turn (ray K x t)
  have nz := View.ray_ne (w.sub m) K
  have nn := View.ray_ne (w.sub my) K
  have no : ray K x t ∉ Submodule.span ℝ {ray K t y} := by
    intro h
    obtain ⟨a,e⟩ := Submodule.mem_span_singleton.mp h
    have n : a ≠ 0 := by
      rintro rfl
      rw [zero_smul] at e
      exact nz (by unfold View.ray; rw [← neg_sub (K.curve t)]; exact neg_eq_zero.mpr e.symm)
    exact off (Submodule.mem_span_singleton.mpr ⟨a⁻¹,by rw [← e,inv_smul_smul₀ n]; rfl⟩)
  obtain ⟨Y,u,v,z⟩ := Level.normal_two (ray K x t) (ray K t y)
  obtain ⟨J,_,one,_,_,f⟩ := Level.choose_camera nn no u v z
  exact ⟨J,f,faces.mp (by rw [front,one]; exact one_pos)⟩

theorem shared_ray (n : depth J K t y ≠ 0) (e : y ∈ View.onRay K t (ray K t x)) :
    proj J K t y = proj J K t x := by
  obtain ⟨a,e⟩ := Submodule.mem_span_singleton.mp
    (show ray K t y ∈ Submodule.span ℝ {ray K t x} from e)
  have m : a ≠ 0 := by
    rintro rfl
    rw [zero_smul] at e
    exact n (by rw [depth,← e,map_zero])
  simp only [proj,alt,← e,map_smul,smul_eq_mul,mul_inv_rev,mul_assoc,
    inv_mul_cancel_left₀ m]

theorem span_of_bent (_w : View.Window K t I) (h : ¬ View.Planar K t I)
    (n : ∀ i ∈ I, depth J K t i ≠ 0) :
    Spans J (proj J K t '' I) := by
  intro F nf
  obtain ⟨i,m,s⟩ : ∃ i ∈ I, F (ray K t i) ≠ 0 :=
    by_contra fun k => h ⟨F,nf,fun i mi => by_contra fun z => k ⟨i,mi,z⟩⟩
  refine ⟨alt J K t i • ray K t i,?_,⟨i,m,?_⟩,?_⟩
  · rw [map_smul,smul_eq_mul]
    exact inv_mul_cancel₀ (n _ m)
  · simp only [proj,map_smul,smul_eq_mul]
  rw [map_smul,smul_eq_mul]
  exact mul_ne_zero (inv_ne_zero (n _ m)) s

theorem rich_closure (w : View.Window K t I) (h : Bent K t I)
    (n : ∀ i ∈ I, depth J K t i ≠ 0) :
    Rich J (closure (proj J K t '' I)) := by
  intro U op hit
  obtain ⟨z,u,m⟩ := hit
  obtain ⟨_,v,x,mx,rfl⟩ := mem_closure_iff.mp m U op u
  obtain ⟨y,⟨my,cy⟩,e⟩ := w.capture mx
  have vy : proj J K t y ∈ U := (shared_ray (n _ my) e).symm ▸ v
  obtain ⟨l,r,⟨ly,yr⟩,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (inter_mem (w.opened.mem_nhds my) ((angle_ct (n _ my)) (op.mem_nhds vy)))
  have s : Ioo l r ⊆ I := sub.trans inter_subset_left
  have j : View.Window K t (Ioo l r) := ⟨isOpen_Ioo,isPreconnected_Ioo,s.trans w.sub,
    cy _ (Ioo_mem_nhds ly yr)⟩
  refine ⟨_,?_,isPreconnected_Ioo.image _ (show ContinuousOn (proj J K t) (Ioo l r)
    from fun i mi => (angle_ct (n _ (s mi))).continuousWithinAt),
    span_of_bent j (h _ s j) (fun i mi => n _ (s mi))⟩
  rintro _ ⟨i,mi,rfl⟩
  exact ⟨(sub mi).2,subset_closure (mem_image_of_mem _ (s mi))⟩

theorem rich_angles (w : View.Window K t I) (h : Bent K t I) :
    ∃ (J : Camera) (C : Set Pt) (D : Set ℝ), Faithful J ∧ C.Nonempty ∧ IsCompact C ∧
      Rich J C ∧ D ⊆ I ∧ (∀ i ∈ D, depth J K t i < 0) ∧ MinimalCover (proj J K t) D C := by
  obtain ⟨x,m,z⟩ := w.changing_point
  obtain ⟨J,f,n⟩ := choose_at w m
  obtain ⟨l,r,_,mem,sub⟩ := exists_Icc_mem_subset_of_mem_nhds
    (inter_mem (w.opened.mem_nhds m) ((depth_ct J K t).continuousAt (gt_mem_nhds n)))
  have small : Ioo l r ⊆ Icc l r := Ioo_subset_Icc_self
  have lx := mem_interior_iff_mem_nhds.mpr mem
  rw [interior_Icc] at lx
  have s : Icc l r ⊆ I := sub.trans inter_subset_left
  have neg (i) (mi : i ∈ Icc l r) : depth J K t i < 0 := (sub mi).2
  have nj := fun i mi => (neg i (small mi)).ne
  have w' : View.Window K t (Ioo l r) :=
    ⟨isOpen_Ioo,isPreconnected_Ioo,small.trans (s.trans w.sub),z _ (isOpen_Ioo.mem_nhds lx)⟩
  have k := rich_closure w' (fun V e => h _ (e.trans (small.trans s))) nj
  have a : ContinuousOn (proj J K t) (Icc l r) :=
    fun i mi => (angle_ct (neg i mi).ne).continuousWithinAt
  have co := isCompact_Icc.image_of_continuousOn a
  have cp := co.closure_of_subset (image_mono small)
  obtain ⟨D,v,d⟩ := minimal_cover isCompact_Icc a cp
    (closure_minimal (image_mono small) co.isClosed)
  exact ⟨J,_,D,f,⟨_,subset_closure (mem_image_of_mem _ lx)⟩,cp,k,v.trans s,
    fun i mi => neg _ (v mi),d⟩

end
end Tame.Angle
end

/-! ## Intrexagon.AngularWidth -/
section

/-!
# Generic angular width in all rational frames
-/
namespace Tame.Angle
open Set Filter Topology Placed Chord Support
noncomputable section

variable {J : Camera} {p t a b c d i k x y z u v w r s L : ℝ} {F V W : Set ℝ} {A B : Pt}
  {C H U : Set Pt}
open Graph TopologicalSpace

theorem coeff_ne (f : Faithful J) (n : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    a • J.X + b • J.Y - c • J.L ≠ 0 := by
  obtain ⟨e,w⟩ := frame_equiv f
  intro h
  have k (x y z : ℝ) : a*x+b*y-c*z = 0 := by
    obtain ⟨v,u⟩ := e.surjective (-z,x,y)
    rw [w] at u
    simp only [Prod.mk.injEq,neg_inj] at u
    have m : (a • J.X + b • J.Y - c • J.L) v = 0 := by rw [h]; rfl
    simpa [u.1,u.2.1,u.2.2] using m
  rcases n with n|n|n
  · exact n (by simpa using k 1 0 0)
  · exact n (by simpa using k 0 1 0)
  exact n (by simpa using k 0 0 1)

theorem Spans.avoid (s : Spans J H) (f : Faithful J) (n : a ≠ 0 ∨ b ≠ 0) (c : ℝ) :
    ∃ A ∈ H, a*A.1 + b*A.2 ≠ c := by
  obtain ⟨x,l,m,w⟩ := s _ (coeff_ne (c := c) f (n.imp_right Or.inl))
  refine ⟨_,m,?_⟩
  change a * J.X x + b * J.Y x - c * J.L x ≠ 0 at w
  rwa [l,mul_one,sub_ne_zero] at w

theorem Spans.vary (h : Spans J H) (f : Faithful J) (a b d : ℝ) :
    ∃ B ∈ H, (shear a b B).1 ≠ d := by
  simpa only [shear,one_mul,neg_mul,← sub_eq_add_neg] using
    h.avoid f (b := -(a/b)) (Or.inl one_ne_zero) d

theorem Rich.part (h : Rich J C) {V : Set C} (op : IsOpen V) (v : V.Nonempty) :
    ∃ H ⊆ Subtype.val '' V, IsPreconnected H ∧ Spans J H := by
  obtain ⟨U,o,rfl⟩ := isOpen_induced_iff.mp op
  obtain ⟨x,m⟩ := v
  obtain ⟨H,s,k,g⟩ := h U o ⟨_,m,x.property⟩
  exact ⟨H,fun y my => ⟨⟨y,(s my).2⟩,(s my).1,rfl⟩,k,g⟩

theorem Rich.interior (h : Rich J C) (f : Faithful J) (a b : ℝ)
    {V : Set C} (op : IsOpen V) (v : V.Nonempty) :
    (interior ((fun A : C => (shear a b A).1) '' V)).Nonempty := by
  obtain ⟨H,s,k,g⟩ := h.part op v
  let F (A : Pt) := (shear a b A).1
  have img : F '' H ⊆ (fun A : C => (shear a b A).1) '' V := by
    rintro _ ⟨A,m,rfl⟩
    obtain ⟨x,u,rfl⟩ := s m
    exact ⟨x,u,rfl⟩
  have c := k.image F (continuous_fst.comp (cont_shear a b)).continuousOn
  obtain ⟨A,m,_⟩ := g.vary f a b 0
  obtain ⟨B,n,ne⟩ := g.vary f a b (F A)
  have u := mem_image_of_mem F m
  have w := mem_image_of_mem F n
  rcases ne.lt_or_gt with l|l
  · exact (nonempty_Ioo.mpr l).mono
      (interior_maximal (Ioo_subset_Icc_self.trans ((c.Icc_subset w u).trans img)) isOpen_Ioo)
  exact (nonempty_Ioo.mpr l).mono
    (interior_maximal (Ioo_subset_Icc_self.trans ((c.Icc_subset u w).trans img)) isOpen_Ioo)

theorem generic_width {X : Type} [TopologicalSpace X] [SecondCountableTopology X]
    {f : X → ℝ} (c : Continuous f)
    (v : ∀ V, IsOpen V → V.Nonempty → (interior (f '' V)).Nonempty) :
    ∀ᶠ p in residual X, ∀ V ∈ 𝓝 p, f '' V ∈ 𝓝 (f p) := by
  obtain ⟨B,k,_,b⟩ := exists_countable_basis X
  have good : ∀ᶠ p in residual X, ∀ V ∈ B, p ∈ V → f '' V ∈ 𝓝 (f p) := by
    refine (eventually_countable_ball k).mpr fun V vb => ?_
    let W := f ⁻¹' interior (f '' V)
    have o : IsOpen W := isOpen_interior.preimage c
    filter_upwards [Generic.persists o.isClosed_compl] with p h pv
    by_contra a
    have d : p ∈ Wᶜ := fun m => a (mem_interior_iff_mem_nhds.mp m)
    have r := h d
    obtain ⟨U,sub,u,m⟩ := mem_nhds_iff.mp (inter_mem ((b.isOpen vb).mem_nhds pv) r)
    obtain ⟨x,i⟩ := v U u ⟨p,m⟩
    obtain ⟨q,t,rfl⟩ := interior_subset i
    exact (sub t).2 (interior_mono (image_mono (sub.trans inter_subset_left)) i)
  filter_upwards [good] with p g U u
  obtain ⟨V,m,n,s⟩ := b.mem_nhds_iff.mp u
  exact mem_of_superset (g V m n) (image_mono s)

theorem Rich.broad (h : Rich J C) (f : Faithful J) :
    ∀ᶠ A : C in residual C, Broad C A := by
  unfold Broad
  refine eventually_countable_forall.mpr fun a =>
    eventually_countable_forall.mpr fun b => ?_
  let F (A : C) := (shear a b A).1
  have c : Continuous F := (cont_shear a b).fst.comp continuous_subtype_val
  filter_upwards [generic_width c (fun _ o n => h.interior f a b o n)] with A r _ U m
  rw [← map_nhds_subtype_val A] at m
  refine mem_of_superset (r _ (mem_map.mp m)) ?_
  rintro _ ⟨p,w,rfl⟩
  exact ⟨p,w,rfl⟩

theorem Rich.avoid_point (h : Rich J C) (f : Faithful J) (B : Pt) :
    ∀ᶠ A : C in residual C, A.val ≠ B := by
  have c : IsClosed {A : C | A.val = B} := isClosed_eq continuous_subtype_val continuous_const
  filter_upwards [Generic.persists c] with A m e
  obtain ⟨V,s,o,n⟩ := mem_nhds_iff.mp (m e)
  obtain ⟨H,t,_,k⟩ := h.part o ⟨A,n⟩
  obtain ⟨Q,u,v⟩ := k.vary f 0 1 (shear 0 1 B).1
  obtain ⟨x,mx,rfl⟩ := t u
  exact v (congrArg (fun z => (shear 0 1 z).1) (s mx))

end
end Tame.Angle
end

/-! ## Intrexagon.AngularCoverage -/
section

/-!
# Coverage near every representative of a generic angle
-/
namespace Tame.Angle
open Set Filter Topology Placed Chord Support
noncomputable section

variable {J : Camera} {K : Knot} {p t a b c d i j k x y z u v r s : ℝ} {D F V W : Set ℝ}
  {A : Pt} {C H : Set Pt}
open Graph

def Reaches (J : Camera) (K : Knot) (t : ℝ) (C : Set Pt) (D : Set ℝ) (A : Pt) :=
  ∀ i ∈ D, depth J K t i ≠ 0 → proj J K t i = A →
    ∀ V ∈ 𝓝[D] i, proj J K t '' V ∈ 𝓝[C] A

theorem reaches (J : Camera) (K : Knot) (t : ℝ) (C : Set Pt) (cl : IsClosed D) :
    ∀ᶠ A : C in residual C, Reaches J K t C D A := by
  let H := fun b : BoxCode => proj J K t '' (times b ∩ D)
  have k : ∀ᶠ A : C in residual C, ∀ b, (∀ i ∈ times b, depth J K t i ≠ 0) →
      A.val ∈ H b → H b ∈ 𝓝[C] A.val := by
    refine eventually_countable_forall.mpr fun b => ?_
    by_cases n : ∀ i ∈ times b, depth J K t i ≠ 0
    · have a : ContinuousOn (proj J K t) (times b ∩ D) :=
        fun _ m => (angle_ct (n _ m.1)).continuousWithinAt
      have p : IsCompact (H b) := (isCompact_Icc.inter_right cl).image_of_continuousOn a
      filter_upwards [Generic.persists (p.isClosed.preimage
        (continuous_subtype_val (p := fun A => A ∈ C)))] with A v _ m
      rw [← map_nhds_subtype_val A]
      exact v m
    exact Eventually.of_forall fun _ h => (n h).elim
  filter_upwards [k] with A v i m d e V u
  obtain ⟨W,r,s⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp u
  obtain ⟨b,x,y⟩ := inner_box (inter_mem r ((depth_ct J K t).continuousAt.eventually_ne d))
  have z := y.trans interior_subset
  exact mem_of_superset (v b (fun _ t => (z t).2) ⟨i,⟨mem_of_mem_nhds x,m⟩,e⟩)
    (image_mono (fun _ j => s ⟨(z j.1).1,j.2⟩))

def VariesBoth (J : Camera) (K : Knot) (t : ℝ) (C : Set Pt) (A : Pt) :=
  ∀ i, depth J K t i ≠ 0 → proj J K t i = A →
    (∃ᶠ j in 𝓝[<] i, proj J K t j ∈ C ∧ proj J K t j ≠ A) ∧
    (∃ᶠ j in 𝓝[>] i, proj J K t j ∈ C ∧ proj J K t j ≠ A)

theorem Rich.varies (h : Rich J C) (k : IsCompact C) (f : Faithful J) (K : Knot) (t : ℝ) :
    ∀ᶠ A : C in residual C, VariesBoth J K t C A := by
  let F := proj J K t
  let X := fun b : BoxCode => times b ∩ F ⁻¹' C
  have ends : ∀ᶠ A : C in residual C, ∀ b, (∀ i ∈ times b, depth J K t i ≠ 0) →
      ∀ i ∈ X b, F i = A → (∃ l ∈ X b, l < i ∧ F l ≠ A) ∧ (∃ r ∈ X b, i < r ∧ F r ≠ A) := by
    refine eventually_countable_forall.mpr fun b => ?_
    by_cases s : (∀ i ∈ times b, depth J K t i ≠ 0) ∧ (X b).Nonempty
    · have u : ContinuousOn F (times b) :=
        fun _ m => (angle_ct (s.1 _ m)).continuousWithinAt
      have c : IsCompact (X b) :=
        isCompact_Icc.of_isClosed_subset (u.preimage_isClosed_of_isClosed isClosed_Icc k.isClosed)
          inter_subset_left
      obtain ⟨l,q,a⟩ := c.exists_isMinOn s.2 continuous_id.continuousOn
      obtain ⟨r,z,d⟩ := c.exists_isMaxOn s.2 continuous_id.continuousOn
      filter_upwards [h.avoid_point f (F l),h.avoid_point f (F r)] with A x y _ i m e
      exact ⟨⟨l,q,lt_of_le_of_ne (a m) (fun eq => x (by rw [eq,e])),x.symm⟩,
        ⟨r,z,lt_of_le_of_ne (d m) (fun eq => y (by rw [← eq,e])),y.symm⟩⟩
    exact Eventually.of_forall fun _ n i m => (s ⟨n,i,m⟩).elim
  filter_upwards [ends] with A e i n d
  have local_hits (V) (m : V ∈ 𝓝 i) :
      (∃ l ∈ V, (F l ∈ C ∧ F l ≠ A) ∧ l < i) ∧ (∃ r ∈ V, (F r ∈ C ∧ F r ≠ A) ∧ i < r) := by
    obtain ⟨b,x,y⟩ := inner_box (inter_mem m ((depth_ct J K t).continuousAt.eventually_ne n))
    have g := y.trans interior_subset
    obtain ⟨⟨l,u,q,s⟩,⟨r,z,o,v⟩⟩ := e b (fun _ m => (g m).2) i
      ⟨mem_of_mem_nhds x,show proj J K t i ∈ C from d.symm ▸ A.property⟩ d
    exact ⟨⟨l,(g u.1).1,⟨u.2,s⟩,q⟩,⟨r,(g z.1).1,⟨z.2,v⟩,o⟩⟩
  rw [frequently_nhdsWithin_iff,frequently_nhdsWithin_iff]
  exact ⟨frequently_iff.mpr fun m => (local_hits _ m).1,
    frequently_iff.mpr fun m => (local_hits _ m).2⟩

end
end Tame.Angle
end

/-! ## Intrexagon.AngularViewers -/
section

/-!
# Which support planes can meet the central sight line?
-/
namespace Tame.Angle
open Set Filter Topology Placed Chord Support
noncomputable section

variable {J : Camera} {K : Knot} {p t a b c d i k x y z u v w r s L : ℝ} {I D F V : Set ℝ}
  {A : Pt} {C H : Set Pt}
open Graph

structure Viewing (J : Camera) (K : Knot) (t : ℝ) (D : Set ℝ) (C : Set Pt) : Prop where
  faithful : Faithful J
  live : D ⊆ Ioo t (t+1)
  neg : ∀ p ∈ D, depth J K t p < 0
  nonempty : C.Nonempty
  compact : IsCompact C
  rich : Rich J C
  cover : MinimalCover (proj J K t) D C

theorem first_viewers (w : View.Window K t I) (h : Bent K t I) :
    ∃ (J : Camera) (C : Set Pt) (D : Set ℝ), D ⊆ I ∧ Viewing J K t D C := by
  obtain ⟨J,C,D,f,e,k,r,s,n,c⟩ := rich_angles w h
  exact ⟨J,C,D,s,f,s.trans w.sub,n,e,k,r,c⟩

variable {F₀ : View.Form} {Q : Set D}

theorem norm_ray (f : Faithful J) (n : depth J K t i ≠ 0) {v : Space} (d : J.L v = 1)
    (e : proj J K t i = (J.X v,J.Y v)) : alt J K t i • ray K t i = v := by
  apply sub_eq_zero.mp
  apply f
  · rw [map_sub,map_smul,smul_eq_mul,d]
    exact sub_eq_zero.mpr (inv_mul_cancel₀ n)
  · rw [map_sub,map_smul,smul_eq_mul]
    exact sub_eq_zero.mpr (congrArg Prod.fst e)
  · rw [map_sub,map_smul,smul_eq_mul]
    exact sub_eq_zero.mpr (congrArg Prod.snd e)

theorem Viewing.determines (v : Viewing J K t D C) (o : IsOpen Q) (m : Q.Nonempty)
    (h : ∀ p ∈ Q, F₀ (ray K t p) = 0) : F₀ = 0 := by
  by_contra n
  obtain ⟨V,u,s,e⟩ := v.cover.open_part o m
  obtain ⟨H,b,_,f⟩ := v.rich.part u s
  obtain ⟨x,hx,z,a⟩ := f F₀ n
  obtain ⟨y,g,yx⟩ := b z
  obtain ⟨p,w,rfl⟩ := e g
  have l := norm_ray v.faithful (v.neg p p.property).ne hx
    (show proj J K t p = (J.X x,J.Y x) from yx)
  exact a (by rw [← l,map_smul,h _ w,smul_zero])

theorem Viewing.escapes (v : Viewing J K t D C) :
    EscapesLines (K.curve ∘ (Subtype.val : D → ℝ)) := by
  intro Q o m A n
  obtain ⟨F,u,z,nf⟩ := Level.normal_two (A - K.curve t) n
  by_contra! h
  apply nf
  apply v.determines o m
  intro p w
  obtain ⟨r,e⟩ := Submodule.mem_span_singleton.mp
    (show K.curve p - A ∈ Submodule.span ℝ {n} from h p w)
  have eq : ray K t p = (A - K.curve t) + r • n := by rw [e]; unfold ray; abel
  rw [eq,map_add,map_smul,u,z,smul_zero,add_zero]

end
end Tame.Angle
end

/-! ## Intrexagon.AngularGeneric -/
section

/-!
# Simultaneous genericity of angle and viewer
-/
namespace Tame.Angle
open Set Filter Topology Placed Chord Support
noncomputable section

variable {J : Camera} {K : Knot} {p t a i z u v w r s : ℝ} {D V : Set ℝ} {A : Pt} {C : Set Pt}
open Graph

def Approach (J : Camera) (K : Knot) (t : ℝ) (A : Pt) :=
  ∃ᶠ i in 𝓝 t, depth J K t i < 0 ∧ proj J K t i = A

def Recurs (J : Camera) (K : Knot) (t : ℝ) (A : Pt) :=
  ∃ᶠ i in 𝓝 t, depth J K t i ≠ 0 ∧ proj J K t i = A

structure Good (J : Camera) (K : Knot) (t : ℝ) (D : Set ℝ) (C : Set Pt) (p : ℝ) : Prop where
  view : Viewing J K t D C
  regular : Regular J K D p
  broad : Broad C (proj J K t p)
  viewers : Reaches J K t C D (proj J K t p)
  others : Reaches J K t C univ (proj J K t p)
  sides : VariesBoth J K t C (proj J K t p)

structure Selected (J : Camera) (K : Knot) (t : ℝ) (D : Set ℝ) (C : Set Pt) (p : ℝ) : Prop
    extends Good J K t D C p where
  same : Approach J K t (proj J K t p)
  dense : C ⊆ closure (C ∩ {z | Approach J K t z})

def Admissible (K : Knot) (t : ℝ) (P : Camera → Set ℝ → Set Pt → ℝ → Prop) :=
  ∀ J D C, Viewing J K t D C →
    ∀ᶠ A : C in residual C, ∀ p ∈ D, proj J K t p = A → P J D C p

theorem Good.mem (g : Good J K t D C p) : p ∈ D := g.regular.choose
theorem Good.time (g : Good J K t D C p) : t ∈ Ioo (p-1) p :=
  ⟨by linarith [(g.view.live g.mem).2],(g.view.live g.mem).1⟩
theorem Good.neg (g : Good J K t D C p) : depth J K t p < 0 := g.view.neg _ g.mem
theorem Good.angle (g : Good J K t D C p) : proj J K t p ∈ C :=
  g.view.cover.onto.subset (mem_image_of_mem _ g.mem)

theorem Good.coverage (g : Good J K t D C p) (a : Recurs J K t (proj J K t p)) :
    Coverage J K t p D C := by
  refine ⟨g.view.compact,g.angle,g.neg,g.viewers p g.mem g.neg.ne rfl,?_,a⟩
  intro i h V v
  exact g.others i (mem_univ _) h.1 h.2 V (by rwa [nhdsWithin_univ])

theorem Selected.cover (s : Selected J K t D C p) : Coverage J K t p D C :=
  s.coverage (s.same.mono fun _ h => ⟨h.1.ne,h.2⟩)

theorem generic_good (K : Knot) (t : ℝ) :
    Admissible K t (fun J D C p => Good J K t D C p) := by
  intro J D C v
  filter_upwards [v.cover.transfer (typical J continuous_subtype_val v.escapes),
    v.rich.broad v.faithful,reaches J K t C v.cover.compact.isClosed,
    reaches J K t C isClosed_univ,v.rich.varies v.compact v.faithful K t]
    with A h w r s u p m e
  refine ⟨v,⟨m,h ⟨p,m⟩ (Subtype.ext e)⟩,?_,?_,?_,?_⟩ <;> rwa [e]

end
end Tame.Angle
end

/-! ## Intrexagon.AngularRestriction -/
section

/-!
# Restriction to smaller angle patches
-/
namespace Tame.Angle
open Set Filter Topology Placed Chord Support
noncomputable section

variable {J : Camera} {K : Knot} {t a b c i k x y z u v r s : ℝ} {V : Set ℝ} {A : Pt}
  {C H U : Set Pt}
open Graph TopologicalSpace

theorem Rich.restrict (h : Rich J C) (o : IsOpen U) : Rich J (closure (U ∩ C)) := by
  rintro V v ⟨x,m,a⟩
  obtain ⟨y,g,r,c⟩ := mem_closure_iff.mp a V v m
  obtain ⟨H,s,k,b⟩ := h (V ∩ U) (v.inter o) ⟨y,⟨g,r⟩,c⟩
  exact ⟨H,fun i z => ⟨(s z).1.1,subset_closure ⟨(s z).1.2,(s z).2⟩⟩,k,b⟩

theorem Approach.hit (h : Approach J K t A) :
    ∃ i ∈ Ioo t (t+1), depth J K t i < 0 ∧ proj J K t i = A := by
  obtain ⟨i,⟨n,e⟩,u,v⟩ := (h.and_eventually
    (show ∀ᶠ i in 𝓝 t, i ∈ Ioo (t-1) (t+1) from Ioo_mem_nhds (by linarith) (by linarith))).exists
  rcases lt_trichotomy i t with l|rfl|l
  · refine ⟨i+1,⟨by linarith,by linarith⟩,?_,?_⟩
    · simpa only [depth,ray,K.periodic i] using n
    simpa only [proj,alt,ray,K.periodic i] using e
  · simp at n
  exact ⟨i,⟨l,v⟩,n,e⟩

end
end Tame.Angle
end

/-! ## Intrexagon.AngularChoice -/
section

/-!
# Same-side viewers

The side is chosen after imposing genericity on every member of a
countable family of smaller patches. This avoids any measurability
assumption on a set of returning angles.
-/
namespace Tame.Angle
open Set Filter Topology Placed Chord Support
noncomputable section

variable {J : Camera} {K : Knot} {t a i k x y v r s L : ℝ} {F : Set ℝ} {A : Pt} {C H U : Set Pt}

def invert (J : Camera) : Camera := ⟨-J.L,-J.X,-J.Y⟩

theorem inv_faithful (f : Faithful J) : Faithful (invert J) := by
  intro i l x y
  simp [invert] at l x y
  exact f i l x y

@[simp] theorem inv_proj (J : Camera) (K : Knot) (t i : ℝ) :
    proj (invert J) K t i = proj J K t i := by
  simp [proj,alt,invert]

@[simp] theorem inv_depth (J : Camera) (K : Knot) (t i : ℝ) :
    depth (invert J) K t i = -depth J K t i := by
  simp [depth,invert]

theorem Rich.invert (h : Rich J C) : Rich (invert J) C := by
  intro U o n
  obtain ⟨H,s,k,a⟩ := h U o n
  refine ⟨H,s,k,?_⟩
  intro F nf
  obtain ⟨v,l,m,e⟩ := a _ nf
  exact ⟨-v,by simp [Tame.Angle.invert,l],by simpa [Tame.Angle.invert] using m,
    by simpa using e⟩

theorem Recurs.dichotomy (r : Recurs J K t A) :
    Approach J K t A ∨ Approach (invert J) K t A := by
  unfold Approach
  apply frequently_or_distrib.mp
  apply r.mono
  intro i h
  rcases h.1.lt_or_gt with n|n
  · exact Or.inl ⟨n,h.2⟩
  exact Or.inr (by simp [n,h.2])

end
end Tame.Angle
end

/-! ## Intrexagon.AngularPart -/
section

/-!
# Restricting the viewing region to a prescribed open set
-/
namespace Tame.Angle
open Set Filter Topology Placed Chord Support
noncomputable section

variable {J : Camera} {K : Knot} {p t a b c i j k x y z u v w r s : ℝ} {D E F V W : Set ℝ}
  {A B : Pt} {C H U : Set Pt}
open Graph

def Unconfined (K : Knot) (D : Set ℝ) : Prop :=
  ∀ Q : Set D, IsOpen Q → Q.Nonempty → ∀ F : View.Form, F ≠ 0 →
    ∀ b : ℝ, ∃ q ∈ Q, F (K.curve q) ≠ b

def Aligned (J : Camera) (K : Knot) (t : ℝ) (D : Set ℝ) : Prop :=
  (∀ p ∈ D, J.Y (ray K t p) ≠ 0) ∧
    ((∀ p ∈ D, ∀ q ∈ D, J.Y (K.curve p - K.curve q) = 0) ∨ Unconfined K D)

variable {Q : Set D} {G : ℝ → Pt}

theorem enclosed (h : MinimalCover G D C) (o : IsOpen Q) (m : Q.Nonempty) :
    ∃ U : Set Pt, IsOpen U ∧ (U ∩ C).Nonempty ∧
      ∀ p : D, G p ∈ closure (U ∩ C) → p ∈ Q := by
  obtain ⟨y,g⟩ := h.fiber_inside o m
  have n : y ∉ h.map '' Qᶜ := by rintro ⟨i,v,e⟩; exact v (g i e)
  obtain ⟨V,v,e⟩ := isOpen_induced_iff.mp (h.closed _ o.isClosed_compl).isOpen_compl
  have a : y.val ∈ V := by
    change y ∈ (Subtype.val : C → Pt) ⁻¹' V
    rw [e]; exact n
  obtain ⟨r,hr,b⟩ := Metric.mem_nhds_iff.mp (v.mem_nhds a)
  let U := Metric.ball y.val (r/2)
  have k : closure U ⊆ V := (Metric.closure_ball_subset_closedBall.trans
    (Metric.closedBall_subset_ball (half_lt_self hr))).trans b
  refine ⟨U,Metric.isOpen_ball,⟨y,Metric.mem_ball_self (half_pos hr),y.property⟩,?_⟩
  intro p hp
  have c : h.map p ∈ (Subtype.val : C → Pt) ⁻¹' V :=
    k (closure_mono inter_subset_left hp)
  rw [e] at c
  exact by_contra fun z => c (mem_image_of_mem _ z)

end
end Tame.Angle
end

/-! ## Intrexagon.AngularOpen -/
section

/-!
# Generic conditions survive restriction to a closed patch with dense interior
-/
namespace Tame.Angle
open Set Filter Topology Placed Chord Support
noncomputable section

variable {J : Camera} {K : Knot} {p t a b c d i k x y z u v w r s : ℝ} {D E V : Set ℝ}
  {A B : Pt} {C H U : Set Pt}
open Graph

theorem part_residual (o : IsOpen U) (s : closure (U ∩ C) ⊆ C) :
    Tendsto (inclusion s) (residual (closure (U ∩ C))) (residual C) := by
  apply le_countableGenerate_iff_of_countableInterFilter.mpr
  rintro S ⟨a,d⟩
  apply residual_of_dense_open (a.preimage (continuous_inclusion s))
  apply dense_iff_inter_open.mpr
  rintro V v ⟨x,m⟩
  obtain ⟨B,b,rfl⟩ := isOpen_induced_iff.mp v
  obtain ⟨y,by',yu,yc⟩ := mem_closure_iff.mp x.property B b m
  have openA : IsOpen ((Subtype.val : C → Pt) ⁻¹' (B ∩ U)) :=
    (b.inter o).preimage continuous_subtype_val
  obtain ⟨z,⟨w,g⟩,n⟩ := d.inter_open_nonempty _ openA ⟨⟨y,yc⟩,by',yu⟩
  exact ⟨⟨z,subset_closure ⟨g,z.property⟩⟩,w,n⟩

def Native (J : Camera) (K : Knot) (t : ℝ) (C : Set Pt) :=
  ∀ᶠ A : C in residual C, Approach J K t A

theorem Viewing.part (v : Viewing J K t D C) {Q : Set D} (o : IsOpen Q) (m : Q.Nonempty) :
    ∃ E H, Viewing J K t E H ∧ (∀ x ∈ E, ∃ i : D, i.val = x ∧ i ∈ Q) ∧
      (Native J K t C → Native J K t H) := by
  obtain ⟨U,u,n,a⟩ := enclosed v.cover o m
  have b := closure_minimal (inter_subset_right (s := U)) v.compact.isClosed
  have k := v.compact.of_isClosed_subset isClosed_closure b
  obtain ⟨E,s,e⟩ := minimal_cover v.cover.compact v.cover.cont k (b.trans v.cover.onto.symm.subset)
  refine ⟨E,_,⟨v.faithful,s.trans v.live,fun _ w => v.neg _ (s w),n.closure,k,
    v.rich.restrict u,e⟩,?_,fun r => (part_residual u b).eventually r⟩
  intro x p
  exact ⟨⟨x,s p⟩,rfl,a _ (e.onto.subset (mem_image_of_mem _ p))⟩

theorem Viewing.avoid_Y (v : Viewing J K t D C) :
    ∃ E H, Viewing J K t E H ∧ (∀ i ∈ E, J.Y (ray K t i) ≠ 0) ∧
      (Native J K t C → Native J K t H) := by
  have ny : J.Y ≠ 0 := by
    obtain ⟨f,h⟩ := frame_equiv v.faithful
    obtain ⟨x,e⟩ := f.surjective (0,0,1)
    intro l
    rw [h,l] at e
    simp at e
  have ne : (Set.univ : Set D).Nonempty := by
    have h := v.nonempty
    rw [← v.cover.onto, image_nonempty] at h
    exact ⟨_,mem_univ (Classical.choice h.to_subtype)⟩
  obtain ⟨p,m⟩ : ∃ p : D, J.Y (ray K t p) ≠ 0 := by
    by_contra! h
    exact ny (v.determines isOpen_univ ne fun i _ => h i)
  have c : Continuous (fun x : D => J.Y (ray K t x)) := by
    unfold ray
    exact J.Y.continuous.comp ((K.continuous.comp continuous_subtype_val).sub continuous_const)
  obtain ⟨E,H,b,k,z⟩ := v.part (isOpen_ne_fun c continuous_const) ⟨p,m⟩
  refine ⟨E,H,b,?_,z⟩
  intro x mx
  obtain ⟨q,rfl,n⟩ := k x mx
  exact n

end
end Tame.Angle
end

/-! ## Intrexagon.AngularReframe -/
section

/-!
# Changing the denominator for a set of viewers

The map between angle spaces is continuous on the given compactum
and preserves the sign of the returns from the viewing side.
-/
namespace Tame.Angle
open Set Filter Topology Placed Chord Support
noncomputable section

variable {J : Camera} {K : Knot} {p t a b c d i k x y z u v w r s L : ℝ} {F V : Set ℝ} {A : Pt}
  {C H U : Set Pt}
open Turn

variable {J' : Camera} {v : Space}

def coords (J : Camera) (v : Space) : Pt :=
  ((J.L v)⁻¹ * J.X v,(J.L v)⁻¹ * J.Y v)

theorem coords_scale (J : Camera) (n : a ≠ 0) (v : Space) :
    coords J (a • v) = coords J v := by
  simp only [coords,map_smul,smul_eq_mul,mul_inv_rev,mul_assoc,inv_mul_cancel_left₀ n]

theorem coords_ct (n : J.L v ≠ 0) : ContinuousAt (coords J) v := by
  have c := J.L.continuous.continuousAt.inv₀ n
  exact (c.mul J.X.continuous.continuousAt).prodMk_nhds (c.mul J.Y.continuous.continuousAt)

structure Basis (J : Camera) where
  iso : Space ≃L[ℝ] Strip
  image : ∀ v, iso v = (-J.L v,J.X v,J.Y v)

def basis (f : Faithful J) : Basis J :=
  ⟨(frame_equiv f).choose,(frame_equiv f).choose_spec⟩

variable (e : Basis J)

def Basis.lift (e : Basis J) (A : Pt) := e.iso.symm (-1,A)
def Basis.change (e : Basis J) (J' : Camera) (A : Pt) := coords J' (e.lift A)

theorem Basis.lift_ct : Continuous e.lift := by
  unfold lift
  fun_prop

theorem Basis.normalize (n : J.L v ≠ 0) :
    e.lift (coords J v) = (J.L v)⁻¹ • v := by
  apply e.iso.injective
  rw [lift,ContinuousLinearEquiv.apply_symm_apply,e.image,map_smul,map_smul,map_smul]
  simp only [smul_eq_mul,inv_mul_cancel₀ n,coords]

theorem Basis.unit (u : J.L v = 1) : e.lift (J.X v,J.Y v) = v := by
  simpa only [coords,u,inv_one,one_mul,one_smul] using e.normalize (show J.L v ≠ 0 by rw [u]; norm_num)

theorem Basis.change_at (J' : Camera) (n : depth J K t i ≠ 0) :
    e.change J' (proj J K t i) = proj J' K t i := by
  change coords J' (e.lift (coords J (ray K t i))) = coords J' (ray K t i)
  rw [e.normalize n]
  exact coords_scale J' (inv_ne_zero n) _

theorem Basis.transfer (s : Spans J H) (n : ∀ x ∈ H, J'.L (e.lift x) ≠ 0) :
    Spans J' (e.change J' '' H) := by
  intro F nf
  obtain ⟨v,u,m,r⟩ := s _ nf
  have z := n _ m
  rw [e.unit u] at z
  refine ⟨(J'.L v)⁻¹ • v,?_,⟨_,m,?_⟩,?_⟩
  · rw [map_smul,smul_eq_mul,inv_mul_cancel₀ z]
  · rw [change,e.unit u,map_smul,map_smul]
    rfl
  rw [map_smul,smul_eq_mul]
  exact mul_ne_zero (inv_ne_zero z) r

theorem Basis.change_ct (n : ∀ x ∈ C, J'.L (e.lift x) ≠ 0) :
    ContinuousOn (e.change J') C :=
  fun _ m => ((coords_ct (n _ m)).comp e.lift_ct.continuousAt).continuousWithinAt

theorem Basis.rich (h : Rich J C) (n : ∀ x ∈ C, J'.L (e.lift x) ≠ 0) :
    Rich J' (e.change J' '' C) := by
  rintro U u ⟨_,w,x,m,rfl⟩
  have t := ((coords_ct (n _ m)).comp e.lift_ct.continuousAt) (u.mem_nhds w)
  obtain ⟨V,v,o,l⟩ := mem_nhds_iff.mp t
  obtain ⟨H,s,k,g⟩ := h V o ⟨x,l,m⟩
  refine ⟨_,?_,k.image _ ((e.change_ct n).mono (s.trans inter_subset_right)),
    e.transfer g (fun i mi => n _ (s mi).2)⟩
  rintro _ ⟨x,b,rfl⟩
  exact ⟨v (s b).1,mem_image_of_mem _ (s b).2⟩

theorem Approach.change (h : Approach J K t (proj J K t p)) (f : Faithful J)
    (n : depth J K t p < 0) (u : depth J' K t p < 0) :
    Approach J' K t (proj J' K t p) := by
  apply h.mono
  rintro i ⟨z,w⟩
  have g := (basis f).normalize (v := ray K t i) z.ne
  change (basis f).lift (proj J K t i) =
    (depth J K t i)⁻¹ • ray K t i at g
  rw [w] at g
  have g' := ((basis f).normalize (v := ray K t p) n.ne).symm.trans g
  have y := congrArg J'.L g'
  simp only [map_smul,smul_eq_mul] at y
  have d : 0 < (depth J K t i)⁻¹ * depth J' K t i :=
    (mul_pos_of_neg_of_neg (inv_lt_zero.mpr n) u).trans_eq y
  refine ⟨neg_of_mul_pos_right d (inv_lt_zero.mpr z).le,?_⟩
  rw [← (basis f).change_at J' z.ne,← (basis f).change_at J' n.ne,w]

end
end Tame.Angle
end

/-! ## Intrexagon.AngularTransport -/
section

/-!
# Transport of a compact family and of generic same-side returns
-/
namespace Tame.Angle
open Set Filter Topology Placed Chord Support
noncomputable section

variable {J : Camera} {K : Knot} {t a c i j k x y z u v r s L : ℝ} {D E F : Set ℝ} {A : Pt}
  {C H : Set Pt}
open Turn

variable {J' : Camera}

theorem Viewing.reframe (v : Viewing J K t D C) (f : Faithful J')
    (n : ∀ i ∈ D, depth J' K t i < 0) :
    ∃ H, Viewing J' K t D H ∧ (Native J K t C → Native J' K t H) := by
  let e := basis v.faithful
  let F := e.change J'
  let G := (basis f).change J
  let H := F '' C
  have id₁ (i) (m : i ∈ D) : F (proj J K t i) = proj J' K t i := e.change_at J' (v.neg i m).ne
  have id₂ (i) (m : i ∈ D) : G (proj J' K t i) = proj J K t i :=
    (basis f).change_at J (n i m).ne
  have rev (A) (m : A ∈ C) : G (F A) = A := by
    obtain ⟨i,u,rfl⟩ := v.cover.onto.symm.subset m
    rw [id₁ i u,id₂ i u]
  have eq : proj J' K t '' D = H := by
    unfold H
    rw [← v.cover.onto,image_image]
    exact image_congr (fun i m => (id₁ i m).symm)
  have z : ∀ x ∈ C, J'.L (e.lift x) ≠ 0 := by
    intro x m
    obtain ⟨i,u,rfl⟩ := v.cover.onto.symm.subset m
    change J'.L (e.lift (coords J (ray K t i))) ≠ 0
    rw [e.normalize (v.neg i u).ne,map_smul,smul_eq_mul]
    exact mul_ne_zero (inv_ne_zero (v.neg i u).ne) (n i u).ne
  have c : ContinuousOn F C := e.change_ct z
  have k := v.compact.image_of_continuousOn c
  have minimal : MinimalCover (proj J' K t) D H := by
    refine ⟨v.cover.compact,fun _ m => (angle_ct (n _ m).ne).continuousWithinAt,eq,?_⟩
    intro E s j a
    apply v.cover.least E s j
    intro x m
    obtain ⟨i,u,g⟩ := a (mem_image_of_mem _ m)
    exact ⟨i,u,by rw [← id₂ i (s u),g,rev x m]⟩
  refine ⟨H,⟨f,v.live,n,v.nonempty.image _,k,e.rich v.rich z,minimal⟩,?_⟩
  intro r
  have hf : BijOn F C H :=
    ⟨mapsTo_image _ _,fun x m y u a => by rw [← rev x m,← rev y u,a],Subset.rfl⟩
  let σ : C ≃ H := Equiv.ofBijective (fun x => ⟨F x,mem_image_of_mem _ x.property⟩)
    ⟨fun x y k => Subtype.ext (hf.injOn x.property y.property (congrArg Subtype.val k)),
      by rintro ⟨_,x,m,rfl⟩; exact ⟨⟨x,m⟩,rfl⟩⟩
  let _ := isCompact_iff_compactSpace.mp v.compact
  have u : Continuous σ := c.domRestrict.subtype_mk _
  let σ' : C ≃ₜ H := u.homeoOfEquivCompactToT2
  unfold Native
  rw [← σ'.residual_map_eq, eventually_map]
  unfold Native at r
  filter_upwards [r] with x a
  change Approach J' K t (F x)
  obtain ⟨i,m,e⟩ := v.cover.onto.symm.subset x.property
  rw [← e,id₁ i m]
  rw [← e] at a
  exact a.change v.faithful (v.neg _ m) (n i m)

end
end Tame.Angle
end

/-! ## Intrexagon.AngularWorld -/
section

/-!
# Two kinds of local viewing sets off the distinguished level

Either no plane contains an open part or the viewers lie in a single
plane. In the second case the central target lies strictly off that plane.
-/
namespace Tame.Angle
open Set Filter Topology Placed Chord Support
noncomputable section

variable {J : Camera} {K : Knot} {p t a b c d i j k x y z u v w r s L : ℝ} {D E F W : Set ℝ}
  {A B : Pt} {C H : Set Pt}

structure World (J : Camera) (K : Knot) (t : ℝ) (D : Set ℝ) (C : Set Pt) : Prop
    extends Viewing J K t D C where
  aligned : Aligned J K t D

theorem shift_L (f : Faithful J) {v : Space} (n : J.Y v ≠ 0) :
    ∃ H : Camera, Faithful H ∧ H.Y = J.Y ∧ H.L v < 0 := by
  let c := (J.L v + 1) / J.Y v
  let H : Camera := ⟨J.L - c • J.Y,J.X,J.Y⟩
  refine ⟨H,?_,rfl,?_⟩
  · intro x l a b
    apply f _ _ a b
    change J.Y x = 0 at b
    simpa [H,b] using l
  change J.L v - c * J.Y v < 0
  rw [show c * J.Y v = J.L v + 1 from div_mul_cancel₀ _ n]
  linarith

theorem Viewing.flat_basis (v : Viewing J K t D C) {Q : Set D}
    (o : IsOpen Q) (m : Q.Nonempty) {F : View.Form} (n : F ≠ 0)
    (all : ∀ i ∈ Q, F (K.curve i) = b) :
    ∃ (W : Set D) (J' : Camera), W ⊆ Q ∧ IsOpen W ∧ W.Nonempty ∧
      Faithful J' ∧ J'.Y = F ∧ b ≠ F (K.curve t) ∧ ∀ i ∈ W, depth J' K t i < 0 := by
  have nb : b ≠ F (K.curve t) := by
    intro e
    exact n (v.determines o m fun i u => by rw [ray,map_sub,all _ u,e,sub_self])
  obtain ⟨p,g⟩ := m
  obtain ⟨q,w,k⟩ := v.escapes Q o ⟨p,g⟩ (K.curve p) 0
  have d : ray K p q ≠ 0 := fun z => k
    (show ray K p q ∈ Submodule.span ℝ {(0:Space)} by rw [z]; exact Submodule.zero_mem _)
  obtain ⟨r,y,h⟩ := v.escapes Q o ⟨p,g⟩ (K.curve p) (ray K p q)
  have nv : ray K p r ∉ Submodule.span ℝ {ray K p q} := h
  have fr : F (ray K p r) = 0 := by rw [ray,map_sub,all r y,all p g,sub_self]
  have fq : F (ray K p q) = 0 := by rw [ray,map_sub,all q w,all p g,sub_self]
  obtain ⟨J₀,e,_,_,_,f⟩ := Level.choose_camera d nv fr fq n
  have a : J₀.Y (ray K t p) ≠ 0 := by rw [e,ray,map_sub,all p g]; exact sub_ne_zero.mpr nb
  obtain ⟨J',u,z,bp⟩ := shift_L f a
  have c : Continuous (fun i : D => depth J' K t i) :=
    (depth_ct J' K t).comp continuous_subtype_val
  exact ⟨Q ∩ {i : D | depth J' K t i < 0},J',inter_subset_left,
    o.inter (isOpen_lt c continuous_const),⟨p,g,bp⟩,u,z.trans e,nb,fun _ m => m.2⟩

theorem Viewing.align (v : Viewing J K t D C) :
    ∃ J' E H, World J' K t E H ∧ (Native J K t C → Native J' K t H) := by
  obtain ⟨D',C',v',off,keep⟩ := v.avoid_Y
  by_cases c : Unconfined K D'
  · exact ⟨J,D',C',⟨v',off,Or.inr c⟩,keep⟩
  unfold Unconfined at c
  push Not at c
  obtain ⟨Q,o,m,F,n,b,h⟩ := c
  obtain ⟨W,J',s,j,l,f,e,d,g⟩ := v'.flat_basis o m n h
  obtain ⟨E,H,w,k,u⟩ := v'.part j l
  have z (x) (p : x ∈ E) : depth J' K t x < 0 := by
    obtain ⟨i,rfl,a⟩ := k x p
    exact g i a
  obtain ⟨B,y,a⟩ := w.reframe f z
  have py (x) (p : x ∈ E) : J'.Y (K.curve x) = b := by
    obtain ⟨i,rfl,t⟩ := k x p
    rw [e,h i (s t)]
  refine ⟨J',E,B,⟨y,?_,Or.inl ?_⟩,fun t => a (u (keep t))⟩
  · intro x p
    rw [ray,map_sub,py _ p,e]
    exact sub_ne_zero.mpr d
  intro x p i q
  rw [map_sub,py _ p,py _ q,sub_self]

end
end Tame.Angle
end

/-! ## Intrexagon.RadialBoundary -/
section

/-!
# Radial projection of a compact disconnected part of a convex boundary

Once a line through the pole meets the interior, nearby parallel
coordinate slices split the boundary into two branches. Radial
projection is locally one-to-one on either branch.
-/
namespace Tame.Angle.Radial
open Set Filter Topology Placed Chord Support
noncomputable section

variable {O A B : Pt} {H : Set Pt} {m w x y z a b : ℝ}

def slope (O A : Pt) := (A.2-O.2)/(A.1-O.1)
def row (O : Pt) (m x : ℝ) : Pt := (x,O.2+m*(x-O.1))
def error (O : Pt) (m : ℝ) (A : Pt) := A.2 - (O.2 + m * (A.1-O.1))

theorem slope_ct (n : A.1 ≠ O.1) : ContinuousAt (slope O) A := by
  unfold slope
  have := sub_ne_zero.mpr n
  fun_prop

theorem row_slope (n : A.1 ≠ O.1) : row O (slope O A) A.1 = A := by
  simp [row,slope,div_mul_cancel₀ _ (sub_ne_zero.mpr n)]

theorem error_eq (n : A.1 ≠ O.1) :
    error O m A = (slope O A - m)*(A.1-O.1) := by
  unfold error slope
  rw [sub_mul,div_mul_cancel₀ _ (sub_ne_zero.mpr n)]
  ring

theorem interior_line (c : Convex ℝ H) (h : (interior H).Nonempty)
    (u : A ∈ H) (v : B ∈ H) (i : error O m A < 0) (j : 0 < error O m B) :
    ∃ w, row O m w ∈ interior H := by
  have f : Continuous (error O m) := by unfold error; fun_prop
  have sub : H ⊆ closure (interior H) :=
    subset_closure.trans (c.closure_interior_eq_closure_of_nonempty_interior h).symm.subset
  obtain ⟨x,l,r⟩ := mem_closure_iff.mp (sub u) _ (isOpen_lt f (continuous_const (y := 0))) i
  obtain ⟨y,k,z⟩ := mem_closure_iff.mp (sub v) _ (isOpen_lt (continuous_const (y := 0)) f) j
  obtain ⟨t,a,e⟩ := c.interior.isPreconnected.intermediate_value r z f.continuousOn
    (show (0:ℝ) ∈ Icc (error O m x) (error O m y) from
      ⟨le_of_lt l,le_of_lt k⟩)
  have r : row O m t.1 = t := Prod.ext rfl (sub_eq_zero.mp e).symm
  exact ⟨t.1,r.symm ▸ a⟩

theorem between (c : Convex ℝ H) (u : row O m x ∈ H) (k : row O m w ∈ interior H)
    (l : x < y ∧ y < w ∨ w < y ∧ y < x) : row O m y ∈ interior H := by
  have hy : y ∈ openSegment ℝ x w := by
    rcases l with h|h
    · exact Ioo_subset_openSegment h
    rw [openSegment_symm]
    exact Ioo_subset_openSegment h
  obtain ⟨a,b,ha,hb,s,rfl⟩ := hy
  apply c.openSegment_self_interior_subset_interior u k
  refine ⟨a,b,ha,hb,s,Prod.ext rfl ?_⟩
  simp only [row,Prod.snd_add,Prod.smul_snd,smul_eq_mul]
  linear_combination (O.2-m*O.1)*s

theorem same_branch (c : Convex ℝ H) (i : A ∈ H) (j : B ∈ H)
    (hi : A ∉ interior H) (hj : B ∉ interior H)
    (a : A.1 ≠ O.1) (b : B.1 ≠ O.1) (e : slope O A = slope O B)
    (k : row O (slope O A) w ∈ interior H)
    (l : (A.1 < w ∧ B.1 < w) ∨ (w < A.1 ∧ w < B.1)) : A = B := by
  have p := row_slope a
  have q := row_slope b
  rw [← e] at q
  rcases lt_trichotomy A.1 B.1 with ab|ab|ab
  · rcases l with h|h
    · exact (hj (q ▸ between c (p.symm ▸ i) k (Or.inl ⟨ab,h.2⟩))).elim
    exact (hi (p ▸ between c (q.symm ▸ j) k (Or.inr ⟨h.1,ab⟩))).elim
  · rw [ab] at p
    exact p.symm.trans q
  rcases l with h|h
  · exact (hi (p ▸ between c (q.symm ▸ j) k (Or.inl ⟨ab,h.1⟩))).elim
  exact (hj (q ▸ between c (p.symm ▸ i) k (Or.inr ⟨h.2,ab⟩))).elim

end
end Tame.Angle.Radial
end

/-! ## Intrexagon.RadialDust -/
section

/-! # A totally disconnected radial patch excludes a family with varying slopes -/
namespace Tame.Angle.Radial
open Set Filter Topology Placed Chord Support
noncomputable section

variable {O A : Pt} {S H : Set Pt} {m w x y z a b : ℝ}
open Metric

theorem restrict_image (k : IsCompact S) (d : IsTotallyDisconnected S)
    {f : Pt → ℝ} (c : ContinuousOn f S) (i : InjOn f S) :
    IsTotallyDisconnected (f '' S) := by
  let _ : CompactSpace S := isCompact_iff_compactSpace.mp k
  have e := (c.domRestrict.isClosedEmbedding (fun x y h =>
    Subtype.ext (i x.property y.property h))).isEmbedding
  have a : range (S.domRestrict f) = f '' S := by
    ext x
    exact ⟨by rintro ⟨y,rfl⟩; exact ⟨y,y.property,rfl⟩,
      by rintro ⟨y,m,rfl⟩; exact ⟨⟨y,m⟩,rfl⟩⟩
  rw [← a,e.isTotallyDisconnected_range,totallyDisconnectedSpace_subtype_iff]
  exact d

theorem local_dust (c : Convex ℝ H) (s : S ⊆ H \ interior H)
    (k : IsCompact S) (d : IsTotallyDisconnected S)
    (m : A ∈ S) (n : A.1 ≠ O.1) (z : row O (slope O A) w ∈ interior H) :
    ∃ V ∈ 𝓝 A, IsTotallyDisconnected (slope O '' (S ∩ V)) := by
  have a : A.1 ≠ w := by
    intro e
    rw [← e,row_slope n] at z
    exact (s m).2 z
  have ct : Continuous (fun y => row O y w) := by unfold row; fun_prop
  have l : ∀ᶠ X in 𝓝 A, X.1 ≠ O.1 ∧ row O (slope O X) w ∈ interior H ∧
      (A.1 < w → X.1 < w) ∧ (w < A.1 → w < X.1) := by
    have g : ∀ᶠ X : Pt in 𝓝 A, (A.1 < w → X.1 < w) ∧ (w < A.1 → w < X.1) := by
      rcases a.lt_or_gt with h|h
      · filter_upwards [continuous_fst.continuousAt (gt_mem_nhds h)]
          with X e using ⟨fun _ => e,fun w => (h.not_gt w).elim⟩
      filter_upwards [continuous_fst.continuousAt (lt_mem_nhds h)]
        with X e using ⟨fun w => (h.not_gt w).elim,fun _ => e⟩
    exact (continuous_fst.continuousAt.eventually_ne n).and
      (((ct.continuousAt.comp (slope_ct n)).eventually
        (eventually_mem_set.mpr (isOpen_interior.mem_nhds z))).and g)
  obtain ⟨ε,h,u⟩ := nhds_basis_closedBall.mem_iff.mp l
  refine ⟨_,closedBall_mem_nhds A h,restrict_image (k.inter_right isClosed_closedBall)
    (fun _ e => d _ (e.trans inter_subset_left))
    (fun _ x => (slope_ct (u x.2).1).continuousWithinAt) ?_⟩
  intro X x Y y e
  obtain ⟨nx,q,f,g⟩ := u x.2
  obtain ⟨ny,_,i,j⟩ := u y.2
  exact same_branch c (s x.1).1 (s y.1).1 (s x.1).2 (s y.1).2 nx ny e q
    (a.lt_or_gt.imp (fun l => ⟨f l,i l⟩) (fun l => ⟨g l,j l⟩))

variable {X : Type} [TopologicalSpace X] {F : X → Pt} {V : Set X}

theorem no_shadow (c : Convex ℝ H) (h : (interior H).Nonempty)
    (s : S ⊆ H \ interior H) (k : IsCompact S) (d : IsTotallyDisconnected S)
    (o : IsOpen V) (v : V.Nonempty) (f : ContinuousOn F V) (u : MapsTo F V S)
    (sign : (∀ x ∈ V, (F x).1 < O.1) ∨ (∀ x ∈ V, O.1 < (F x).1))
    (varies : ∀ W ⊆ V, IsOpen W → W.Nonempty →
      ∃ a b, a < b ∧ Icc a b ⊆ slope O '' (F '' W)) : False := by
  have nz (x) (i : x ∈ V) : (F x).1 ≠ O.1 :=
    sign.elim (fun l => (l _ i).ne) (fun l => (l _ i).ne')
  obtain ⟨a,b,l,g⟩ := varies V Subset.rfl o v
  obtain ⟨m,am,mb⟩ := exists_between l
  obtain ⟨_,⟨x,mx,rfl⟩,rfl⟩ := g (left_mem_Icc.mpr l.le)
  obtain ⟨_,⟨y,my,rfl⟩,rfl⟩ := g (right_mem_Icc.mpr l.le)
  obtain ⟨_,⟨z,mz,rfl⟩,rfl⟩ := g ⟨am.le,mb.le⟩
  have meet : ∃ w, row O (slope O (F z)) w ∈ interior H := by
    rcases sign with neg|pos
    · apply interior_line c h (s (u my)).1 (s (u mx)).1
      · rw [error_eq (nz _ my)]
        exact mul_neg_of_pos_of_neg (sub_pos.mpr mb) (sub_neg.mpr (neg _ my))
      rw [error_eq (nz _ mx)]
      exact mul_pos_of_neg_of_neg (sub_neg.mpr am) (sub_neg.mpr (neg _ mx))
    apply interior_line c h (s (u mx)).1 (s (u my)).1
    · rw [error_eq (nz _ mx)]
      exact mul_neg_of_neg_of_pos (sub_neg.mpr am) (sub_pos.mpr (pos _ mx))
    rw [error_eq (nz _ my)]
    exact mul_pos (sub_pos.mpr mb) (sub_pos.mpr (pos _ my))
  obtain ⟨w,q⟩ := meet
  obtain ⟨U,n,t⟩ := local_dust c s k d (u mz) (nz z mz) q
  obtain ⟨W,r,b,p⟩ := mem_nhds_iff.mp
    (inter_mem (o.mem_nhds mz) ((f.continuousAt (o.mem_nhds mz)) n))
  obtain ⟨i,j,e,l⟩ := varies W (r.trans inter_subset_left) b ⟨z,p⟩
  have sub : F '' W ⊆ S ∩ U := by
    rintro _ ⟨a,y,rfl⟩
    exact ⟨u (r y).1,(r y).2⟩
  exact e.ne (t _ (l.trans (image_mono sub)) isPreconnected_Icc
    (left_mem_Icc.mpr e.le) (right_mem_Icc.mpr e.le))

end
end Tame.Angle.Radial
end

/-! ## Intrexagon.AngularSlopes -/
section

/-!
# An interval of radial directions on every open set of viewers
-/
namespace Tame.Angle
open Set Filter Topology Placed Chord Support
noncomputable section

variable {J : Camera} {K : Knot} {p t a b c d i j k x y z u v w r s L : ℝ} {D V : Set ℝ}
  {A B : Pt} {C H : Set Pt}
open Radial Graph
variable {O : Pt} {Q : Set D}

theorem Spans.pair (s : Spans J H) (f : Faithful J) (O : Pt) :
    ∃ X ∈ H, ∃ Y ∈ H, det (X-O) (Y-O) ≠ 0 := by
  obtain ⟨X,x,z⟩ := s.vary f 0 1 O.1
  have u : X.1 ≠ O.1 := by simpa [shear] using z
  obtain ⟨Y,y,d⟩ := s.avoid f (a := -(X.2-O.2)) (Or.inr (sub_ne_zero.mpr u))
    (-(X.2-O.2)*O.1 + (X.1-O.1)*O.2)
  refine ⟨X,x,Y,y,?_⟩
  intro bad
  apply d
  simp only [det,Prod.fst_sub,Prod.snd_sub] at bad
  linear_combination bad

theorem Viewing.slope_changes (v : Viewing J K t D C) (o : IsOpen Q) (m : Q.Nonempty)
    (n : ∀ q ∈ Q, (proj J K t q).1 ≠ O.1) :
    ∃ a b, a < b ∧ Icc a b ⊆ slope O '' ((fun q : D => proj J K t q) '' Q) := by
  obtain ⟨V,u,r,y⟩ := v.cover.open_part o m
  obtain ⟨H,s,c,k⟩ := v.rich.part u r
  have sub : H ⊆ (fun q : D => proj J K t q) '' Q := by
    intro x mx
    obtain ⟨j,h,rfl⟩ := s mx
    obtain ⟨p,z,rfl⟩ := y h
    exact ⟨p,z,rfl⟩
  have g : ∀ x ∈ H, x.1 ≠ O.1 := by
    intro x i
    obtain ⟨j,a,rfl⟩ := sub i
    exact n j a
  obtain ⟨A,e,B,w,y⟩ := k.pair v.faithful O
  have l : slope O B ≠ slope O A := by
    intro h
    have eq := (div_eq_div_iff (sub_ne_zero.mpr (g B w)) (sub_ne_zero.mpr (g A e))).mp h
    exact y (sub_eq_zero.mpr ((mul_comm _ _).trans eq))
  have i := c.image (slope O) fun x h => (slope_ct (g x h)).continuousWithinAt
  have z := mem_image_of_mem (slope O) e
  have t := mem_image_of_mem (slope O) w
  rcases l.lt_or_gt with a|a
  · exact ⟨_,_,a,(i.Icc_subset t z).trans (image_mono sub)⟩
  exact ⟨_,_,a,(i.Icc_subset z t).trans (image_mono sub)⟩

theorem read_slope (n : depth J K t p < 0) (u : depth J K t i < 0)
    (d : J.L (ray K p i) ≠ 0) :
    ((proj J K p i).1 ≠ (proj J K t p).1 ↔ (proj J K t i).1 ≠ (proj J K t p).1) ∧
    slope (proj J K t p) (proj J K p i) = slope (proj J K t p) (proj J K t i) := by
  have h : proj J K p i = proj J K t p + factor J K t p i • (proj J K t i - proj J K t p) :=
    Prod.ext (read_coord J.X n.ne u.ne d) (read_coord J.Y n.ne u.ne d)
  have z : factor J K t p i ≠ 0 := mul_ne_zero u.ne (inv_ne_zero d)
  rw [h]
  simp only [Radial.slope,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,Prod.fst_sub,
    Prod.snd_sub,smul_eq_mul,add_sub_cancel_left,mul_div_mul_left _ _ z,ne_eq,add_eq_left,
    mul_eq_zero,z,false_or,sub_eq_zero,and_self]

end
end Tame.Angle
end

/-! ## Intrexagon.AngularShadow -/
section

/-!
# A convex boundary patch with no connected pieces cannot hide an open set of viewers
-/
namespace Tame.Angle
open Set Filter Topology Placed Chord Support
noncomputable section

variable {J : Camera} {K : Knot} {p t a b c d i j k x y z u v w r s L : ℝ} {D F V W : Set ℝ}
  {C H : Set Pt}
open Graph
variable {q : D} {S : Set Pt}

theorem proj_ct (d : J.L (ray K p i) ≠ 0) : ContinuousAt (proj J K p) i :=
  angle_ct d

theorem Viewing.no_shadow (v : Viewing J K t D C) (pD : p ∈ D)
    (c : Convex ℝ H) (h : (interior H).Nonempty)
    (s : S ⊆ H \ interior H) (k : IsCompact S) (d : IsTotallyDisconnected S)
    (all : ∀ᶠ x : D in 𝓝 q, J.L (ray K p x) ≠ 0 ∧ proj J K p x ∈ S) : False := by
  let O := proj J K t p
  let F : D → Pt := fun i => proj J K p i
  obtain ⟨V,b,o,m⟩ := mem_nhds_iff.mp all
  have ct (i : D) (a : i ∈ V) : ContinuousAt F i :=
    (proj_ct (b a).1).comp continuous_subtype_val.continuousAt
  obtain ⟨U,y,l,r⟩ := v.cover.open_part o ⟨q,m⟩
  obtain ⟨P,w,_,hP⟩ := v.rich.part y l
  obtain ⟨X,mx,off⟩ := hP.vary v.faithful 0 1 O.1
  obtain ⟨A,g,rfl⟩ := w mx
  obtain ⟨i,a,rfl⟩ := r g
  have n : (F i).1 ≠ O.1 := (read_slope (v.neg p pD) (v.neg i i.property) (b a).1).1.mpr
    (by simpa [MinimalCover.map,shear] using off)
  have side : ∃ W ⊆ V, IsOpen W ∧ W.Nonempty ∧
      ((∀ x ∈ W, (F x).1 < O.1) ∨ (∀ x ∈ W, O.1 < (F x).1)) := by
    rcases n.lt_or_gt with l|l
    · obtain ⟨W,j,t,w⟩ := mem_nhds_iff.mp (inter_mem (o.mem_nhds a)
        ((ct i a).fst (gt_mem_nhds l)))
      exact ⟨W,j.trans inter_subset_left,t,⟨i,w⟩,Or.inl (fun _ g => (j g).2)⟩
    obtain ⟨W,j,t,w⟩ := mem_nhds_iff.mp (inter_mem (o.mem_nhds a)
      ((ct i a).fst (lt_mem_nhds l)))
    exact ⟨W,j.trans inter_subset_left,t,⟨i,w⟩,Or.inr (fun _ g => (j g).2)⟩
  obtain ⟨W,r,g,y,sign⟩ := side
  refine Radial.no_shadow c h s k d g y (fun j l => (ct _ (r l)).continuousWithinAt)
    (fun _ l => (b (r l)).2) sign ?_
  intro Y z t' w
  have a (x : D) (m : x ∈ Y) :=
    read_slope (v.neg p pD) (v.neg x x.property) (b (r (z m))).1
  obtain ⟨i,j,l,ss⟩ := v.slope_changes t' w (O := O) fun x m =>
    (a x m).1.mp (sign.elim (fun j => (j x (z m)).ne) (fun j => (j x (z m)).ne'))
  refine ⟨i,j,l,ss.trans ?_⟩
  rintro _ ⟨_,⟨x,mm,rfl⟩,rfl⟩
  exact ⟨F x,mem_image_of_mem _ mm,(a x mm).2⟩

end
end Tame.Angle
end

/-! ## Intrexagon.AngularDust -/
section

/-! # Weak projections and common supports on a viewing set in no plane -/
namespace Tame.Angle
open Set Filter Topology Placed Chord Support
noncomputable section

variable {J : Camera} {K : Knot} {a b i k x y u w r s L : ℝ} {I D F : Set ℝ}
open Graph Level
variable {q : D} {F₀ : View.Form}

theorem Unconfined.off (u : Unconfined K D) (n : F₀ ≠ 0) (b : ℝ) :
    ¬ ∀ᶠ x : D in 𝓝 q, F₀ (K.curve x) = b := by
  intro e
  obtain ⟨Q,s,o,m⟩ := mem_nhds_iff.mp e
  obtain ⟨i,y,n⟩ := u Q o ⟨q,m⟩ F₀ n b
  exact n (s y)

theorem Unconfined.miss (u : Unconfined K D)
    (h : Typical J K (Subtype.val : D → ℝ) q) (P : Set Space) (m : P ∈ planes K) :
    K.curve q ∉ P := by
  intro a
  have g := h.plane _ m a
  obtain ⟨F,b,_,x,rfl,l,_⟩ := m
  have n : F ≠ 0 := by rintro rfl; simp at l
  exact u.off n b g

theorem Unconfined.sparse (u : Unconfined K D) (f : Faithful J)
    (h : Typical J K (Subtype.val : D → ℝ) q) : SparsePlane J K q := by
  apply h.small f continuous_subtype_val
  · exact fun _ _ _ _ _ _ _ a => (u.miss h _ a rfl).elim
  intro i m hi
  exact (hi.near tendsto_const_nhds tendsto_id).2.2.snd_nhds.eventually_ne m

theorem Unconfined.constrained (u : Unconfined K D) (f : Faithful J) :
    Constrained J (K.curve ∘ (Subtype.val : D → ℝ)) := by
  intro q a b c e
  by_contra! z
  have ne : a ≠ 0 ∨ c ≠ 0 := or_iff_not_imp_left.mpr fun n => z (not_not.mp n)
  let G := a • J.X + b • J.Y - c • J.L
  have n : G ≠ 0 := coeff_ne f (ne.imp_right Or.inr)
  apply u.off (q := q) n (G (K.curve q))
  filter_upwards [e] with i h
  exact sub_eq_zero.mp ((map_sub G _ _).symm.trans h)

end
end Tame.Angle
end

/-! ## Intrexagon.AngularFace -/
section

/-! # Persistence of a collinear triple forces coincidence from the original viewer -/
namespace Tame.Angle
open Set Filter Topology Placed Chord Support
noncomputable section

variable {J : Camera} {K : Knot} {p a b d i j k x y z u w s L R : ℝ} {D F V W : Set ℝ}
  {A B : Pt} {H : Set Pt}
open Graph Level
variable {q : D} {φ : Pt →L[ℝ] ℝ} {w₀ : ThreeTimes}

theorem coincide (f : Faithful J) (b : OnBeam K i w₀) (a : FrameHit J K p H w₀)
    (d : proj J K p w₀.1 = proj J K p w₀.2.2) :
    proj J K p w₀.2.1 = proj J K p w₀.1 ∧
      (K.curve i ≠ K.curve p → J.L (ray K p i) ≠ 0 ∧ proj J K p i = proj J K p w₀.1) := by
  have m := b.between a.first a.last a.mid
  rw [← d] at m
  constructor
  · obtain ⟨x,y,_,_,z,w⟩ := m
    rw [← add_smul,z,one_smul] at w
    exact w.symm
  intro n
  obtain ⟨x,y,e⟩ := b.spine p
  rw [same_beam f a.first a.last d,smul_smul,← add_smul] at e
  have k : x+y*(alt J K p w₀.1 / alt J K p w₀.2.2) ≠ 0 := by
    intro z
    rw [z,zero_smul] at e
    exact n (sub_eq_zero.mp e)
  refine ⟨by rw [e,map_smul,smul_eq_mul]; exact mul_ne_zero k (ne_of_gt a.first),?_⟩
  change coords J (ray K p i) = coords J (ray K p w₀.1)
  rw [e,coords_scale J k]

end
end Tame.Angle
end

/-! ## Intrexagon.AngularTriple -/
section

/-!
# A moving middle mark is impossible at three heights

Retest with a relation requiring that every participating viewer admits
a retest of the original collinearity relation. The resulting closed
projection constraint is imposed on an entire open set.
-/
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

/-! ## Intrexagon.AngularHeights -/
section

/-! # The three-height exclusion for viewers in no plane -/
namespace Tame.Angle
open Set Filter Topology Placed Chord Support
noncomputable section

variable {J : Camera} {K : Knot} {p t a b c i j k x z u v w r s R : ℝ} {D V : Set ℝ}
  {C H : Set Pt}
open Graph Level

theorem Viewing.three_on (v : Viewing J K t D C) (u : Unconfined K D) (X : Set ℝ) :
    ∀ᶠ r : D in residual D, ThreeOn J K r X := by
  apply three_on_of X continuous_subtype_val v.faithful v.escapes (u.constrained v.faithful)
  filter_upwards [typical J continuous_subtype_val v.escapes] with r typ
  intro H i w
  exact v.variable (X := X) u r.property (u.sparse v.faithful typ)

theorem Viewing.three (v : Viewing J K t D C) (u : Unconfined K D) :
    ∀ᶠ r : D in residual D, ThreeHeights J K r :=
  eventually_countable_forall.mpr fun _ => eventually_countable_forall.mpr fun _ =>
    v.three_on u _

theorem World.clean (v : World J K t D C) :
    ∀ᶠ r : D in residual D, CleanPlane J K r := by
  rcases v.aligned.2 with h|u
  · exact clean_plane v.faithful continuous_subtype_val v.escapes
      (fun i j => h i i.property j j.property)
  filter_upwards [typical J continuous_subtype_val v.escapes,v.three u,separate_corners continuous_subtype_val (u.constrained v.faithful)]
    with r a b c
  exact ⟨u.sparse v.faithful a,b,c,fun _ _ _ _ _ z => (u.miss a _ z rfl).elim⟩

end
end Tame.Angle
end

/-! ## Intrexagon.AngularLaws -/
section

/-! # No repeated ordinary straight trace at a generic mark -/
namespace Tame.Angle
open Set Filter Topology Placed Chord Support
noncomputable section

variable {J : Camera} {K : Knot} {t a b c i k x y z v w r s L : ℝ} {D V : Set ℝ} {C : Set Pt}
open Graph Level

/-- Non-vertical planes miss a dense set of viewers. The same condition supplies
the two line tests and the three-mark plane test used for planar arcs. -/
theorem World.misses (v : World J K t D C) (a x y w : ℝ) (nz : a ≠ 0 ∨ x ≠ 0) :
    Dense {q : D | a * J.X (K.curve q) - x * J.L (K.curve q) - y * J.Y (K.curve q) ≠ w} := by
  have g : Constrained J (K.curve ∘ (Subtype.val : D → ℝ)) := by
    rcases v.aligned.2 with flat|u
    · exact constrained_flat v.faithful v.escapes fun i j => flat i i.property j j.property
    exact u.constrained v.faithful
  intro q
  apply mem_closure_iff_frequently.mpr
  by_contra h
  have e : ∀ᶠ r : D in 𝓝 q, a * J.X (K.curve r) - x * J.L (K.curve r) - y * J.Y (K.curve r) = w :=
    (not_frequently.mp h).mono fun _ r => not_not.mp r
  have z := g q a (-y) x (by
    filter_upwards [e] with i hi
    simp only [Function.comp_apply,map_sub]
    linear_combination hi - e.self_of_nhds)
  exact nz.elim (· z.1) (· z.2)

theorem World.laws (v : World J K t D C) :
    ∀ᶠ q : D in residual D, OrdinaryLaws J K q := by
  have l := J.L.continuous.comp K.continuous
  have h := rational_generic (C := D) (J.X.continuous.comp K.continuous) l (by
    intro w
    simpa only [value,Function.comp_apply,one_mul,zero_mul,sub_zero,sub_ne_zero] using
      v.misses 1 w.1 0 w.2 (.inl one_ne_zero))
  have d := rational_generic (C := D) l (J.Y.continuous.comp K.continuous) (by
    intro w
    simpa only [value,Function.comp_apply,zero_mul,neg_one_mul,zero_sub,neg_neg,sub_ne_zero] using
      v.misses 0 (-1) w.1 w.2 (.inr (neg_ne_zero.mpr one_ne_zero)))
  have a : ∀ᶠ q : D in residual D, Avoid J K q q := avoid_generic (by
    intro x y w
    simpa only [one_mul] using v.misses 1 x y w (.inl one_ne_zero))
  filter_upwards [h,d,a] with q s u av
  exact (Listed.lines ⟨s,fun _ => u⟩ v.faithful av).ordinary

end
end Tame.Angle
end

/-! ## Intrexagon.AngularBack -/
section

/-! # Simultaneous control of the two orientations of the target -/
namespace Tame.Angle
open Set Filter Topology Placed Chord Support
noncomputable section

variable {J : Camera} {K : Knot} {p t a b c d i j k y z u v s : ℝ} {D E F : Set ℝ} {A : Pt}
  {C : Set Pt}
open Level Graph

theorem reverse_sight (K : Knot) (t i : ℝ) :
    ray K.back (backwards t) i = ray K t (-i) := by
  simp only [ray,back_point]
  rfl

theorem reverse_view (J : Camera) (K : Knot) (t i : ℝ) :
    proj J K.back (backwards t) i = proj J K t (-i) := by
  simp only [proj,alt,reverse_sight]

theorem Viewing.back (v : Viewing J K t D C) :
    Viewing J K.back (backwards t) (Neg.neg '' D) C := by
  refine ⟨v.faithful,?_,?_,v.nonempty,v.compact,v.rich,⟨v.cover.compact.image continuous_neg,
    ?_,?_,?_⟩⟩
  · rintro _ ⟨p,m,rfl⟩
    obtain ⟨a,b⟩ := v.live m
    exact ⟨back_lt_neg.mpr b,neg_lt_back_add.mpr a⟩
  · rintro _ ⟨p,m,rfl⟩
    simp only [depth,reverse_sight,neg_neg]
    exact v.neg _ m
  · have e : proj J K.back (backwards t) = proj J K t ∘ Neg.neg := funext (reverse_view _ _ _)
    rw [e]
    apply v.cover.cont.comp continuous_neg.continuousOn
    rintro _ ⟨i,m,rfl⟩
    simpa
  · rw [← image_comp,show proj J K.back (backwards t) ∘ Neg.neg = proj J K t by
      funext i; simp only [Function.comp_apply,reverse_view,neg_neg],v.cover.onto]
  intro E s k u
  have d : Neg.neg '' E ⊆ D := by
    rintro _ ⟨i,m,rfl⟩
    obtain ⟨j,z,rfl⟩ := s m
    simpa
  have e : C ⊆ proj J K t '' (Neg.neg '' E) := by
    intro A m
    obtain ⟨i,y,rfl⟩ := u m
    exact ⟨_,mem_image_of_mem _ y,(reverse_view _ _ _ _).symm⟩
  rintro _ ⟨i,m,rfl⟩
  obtain ⟨j,y,rfl⟩ := v.cover.least _ d (k.image continuous_neg) e m
  simpa

theorem World.back (v : World J K t D C) :
    World J K.back (backwards t) (Neg.neg '' D) C := by
  refine ⟨v.toViewing.back,?_,?_⟩
  · rintro _ ⟨i,m,rfl⟩
    rw [reverse_sight,neg_neg]
    exact v.aligned.1 _ m
  rcases v.aligned.2 with f|u
  · left
    rintro _ ⟨i,mi,rfl⟩ _ ⟨j,mj,rfl⟩
    change J.Y (K.curve (- -i) - K.curve (- -j)) = 0
    simpa only [neg_neg] using f _ mi _ mj
  right
  let e : D → (Neg.neg '' D : Set ℝ) := fun i => ⟨-i,mem_image_of_mem _ i.property⟩
  have c : Continuous e := (continuous_neg.comp continuous_subtype_val).subtype_mk _
  rintro Q o ⟨⟨j,⟨i,m,rfl⟩⟩,h⟩ F n b
  obtain ⟨z,k,p⟩ := u _ (o.preimage c) ⟨⟨i,m⟩,h⟩ F n b
  refine ⟨e z,k,?_⟩
  change F (K.curve (- -(z:ℝ))) ≠ b
  simpa

theorem World.geometry (v : World J K t D C) :
    ∀ᶠ A : C in residual C, ∀ q : D, v.cover.map q = A →
      OrdinaryLaws J K q ∧ CleanPlane J K q ∧ CleanPlane J K.back (-q.val) := by
  filter_upwards [v.cover.transfer (v.laws.and v.clean),v.back.cover.transfer v.back.clean]
    with A g b q m
  refine ⟨(g q m).1,(g q m).2,b ⟨-q.val,mem_image_of_mem _ q.property⟩ ?_⟩
  apply Subtype.ext
  change proj J K.back (backwards t) (-q.val) = A
  rw [reverse_view,neg_neg]
  exact congrArg Subtype.val m

end
end Tame.Angle
end

/-! ## Intrexagon.AngularResidual -/
section

/-!
# The set of angles with negative returns has the Baire property
-/
namespace Tame.Angle
open Set Filter Topology Placed Chord Support
noncomputable section

variable {J : Camera} {K : Knot} {p t a b c d i j k x y z u v w r s : ℝ} {D E V W : Set ℝ}
  {A B : Pt} {C H U : Set Pt}
open Graph TopologicalSpace

theorem approach_baire (J : Camera) (K : Knot) (t : ℝ) (C : Set Pt) :
    BaireMeasurableSet {A : C | Approach J K t A} := by
  let D (n : ℕ) := Metric.ball t (1 / (n + 1 : ℝ)) ∩ {i | depth J K t i < 0}
  have eq : {A : C | Approach J K t A} =
      ⋂ n, (Subtype.val : C → Pt) ⁻¹' (proj J K t '' D n) := by
    ext A
    change Approach J K t A ↔ _
    rw [Approach,Metric.nhds_basis_ball_inv_nat_succ.frequently_iff,mem_iInter]
    constructor
    · intro h n
      obtain ⟨i,m,d,e⟩ := h n trivial
      exact ⟨i,⟨m,d⟩,e⟩
    intro h n _
    obtain ⟨i,⟨m,d⟩,e⟩ := h n
    exact ⟨i,m,d,e⟩
  rw [eq]
  refine BaireMeasurableSet.iInter fun n => ?_
  have op : IsOpen (D n) := Metric.isOpen_ball.inter
    (isOpen_lt (depth_ct J K t) continuous_const)
  let _ := op.locallyCompactSpace
  have k : IsSigmaCompact (D n) := isSigmaCompact_iff_sigmaCompactSpace.mpr inferInstance
  have c : ContinuousOn (proj J K t) (D n) := fun _ m =>
    (angle_ct (show depth J K t _ < 0 from m.2).ne).continuousWithinAt
  obtain ⟨B,h,w⟩ := k.image_of_continuousOn c
  rw [← w,preimage_iUnion]
  exact BaireMeasurableSet.iUnion fun j => BaireMeasurableSet.of_compl
    ((h j).isClosed.preimage continuous_subtype_val).isOpen_compl.baireMeasurableSet

theorem native_piece (f : Faithful J) (h : Rich J C) (k : IsCompact C) (K : Knot) (t : ℝ) :
    ∀ᶠ A : C in residual C, Approach J K t A →
      ∃ D H, Viewing J K t D H ∧ Native J K t H := by
  obtain ⟨V,o,eq⟩ := (approach_baire J K t C).residualEq_isOpen
  rw [Filter.eventuallyEqSet_iff] at eq
  obtain ⟨W,w,rfl⟩ := isOpen_induced_iff.mp o
  filter_upwards [eq,reaches J K t C isClosed_univ] with A a v l
  obtain ⟨i,mi,n,e⟩ := l.hit
  obtain ⟨b,p,s⟩ := inner_box (inter_mem (isOpen_Ioo.mem_nhds mi)
    ((depth_ct J K t).continuousAt (gt_mem_nhds n)))
  have x := s.trans interior_subset
  have z := v i (mem_univ _) n.ne e (times b) (by rwa [nhdsWithin_univ])
  obtain ⟨B,r,u⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp z
  obtain ⟨U,y,j,m⟩ := mem_nhds_iff.mp (inter_mem r (w.mem_nhds (show A.val ∈ W from a.mp l)))
  let H := closure (U ∩ C)
  have c : ContinuousOn (proj J K t) (times b) := fun i mi =>
    (angle_ct (show depth J K t i < 0 from (x mi).2).ne).continuousWithinAt
  have co : IsCompact H := k.closure_of_subset inter_subset_right
  have hv : H ⊆ C := closure_minimal inter_subset_right k.isClosed
  have inc : U ∩ C ⊆ proj J K t '' times b := fun _ n => u ⟨(y n.1).1,n.2⟩
  obtain ⟨D,q,d⟩ := minimal_cover isCompact_Icc c co
    (closure_minimal inc (isCompact_Icc.image_of_continuousOn c).isClosed)
  refine ⟨D,H,⟨f,(q.trans x).trans inter_subset_left,fun i g => (x (q g)).2,
    ⟨A,subset_closure ⟨m,A.property⟩⟩,co,h.restrict j,d⟩,?_⟩
  have op : IsOpen ((Subtype.val : H → Pt) ⁻¹' U) := j.preimage continuous_subtype_val
  have den : Dense ((Subtype.val : H → Pt) ⁻¹' U) := by
    apply dense_iff_inter_open.mpr
    rintro V v ⟨B,i⟩
    obtain ⟨G,g,rfl⟩ := isOpen_induced_iff.mp v
    obtain ⟨z,q,r,s⟩ := mem_closure_iff.mp B.property G g i
    exact ⟨⟨z,subset_closure ⟨r,s⟩⟩,q,r⟩
  filter_upwards [residual_of_dense_open op den,(part_residual j hv).eventually eq]
    with x n u using u.mpr (y n).2

theorem Viewing.switch (v : Viewing J K t D C)
    (r : ∀ᶠ A : C in residual C, Recurs J K t A) :
    ∃ J' E H, World J' K t E H ∧ Native J' K t H := by
  let _ := isCompact_iff_compactSpace.mp v.compact
  let _ := v.nonempty.to_subtype
  have g := r.and ((native_piece v.faithful v.rich v.compact K t).and
    (native_piece (inv_faithful v.faithful) v.rich.invert v.compact K t))
  obtain ⟨A,q,a,b⟩ := (dense_of_mem_residual g).nonempty
  obtain ⟨J₀,D₀,C₀,w,z⟩ : ∃ J₀ D₀ C₀, Viewing J₀ K t D₀ C₀ ∧ Native J₀ K t C₀ :=
    q.dichotomy.elim (fun u => ⟨J,a u⟩) (fun u => ⟨invert J,b u⟩)
  obtain ⟨J',E,H,y,e⟩ := w.align
  exact ⟨J',E,H,y,e z⟩

end
end Tame.Angle
end

/-! ## Intrexagon.OrdinaryArc -/
section

/-! # Targets off the special level and closedness away from the diagonal -/
namespace Tame.Level
open Set Filter Topology Placed Chord Support
noncomputable section

variable {J : Camera} {K : Knot} {p t a b i j l x z u w L R : ℝ}

def ActivePair (J : Camera) (K : Knot) (p i j : ℝ) :=
  StraddleB J K p .plane i j ∨ StraddleF J K p .plane i j

theorem ActivePair.same (h : ActivePair J K p i j) : proj J K p i = proj J K p j :=
  h.elim (fun e => e.bond.same.symm) (fun e => e.bond.same)

theorem ActivePair.back (h : ActivePair J K p i j) :
    ActivePair J K.back (-p) (backwards j) (backwards i) :=
  h.elim (fun e => Or.inr e.back) Or.inl

structure OrdArc (J : Camera) (K : Knot) (p L t R : ℝ) : Prop extends Target J K p L t R where
  core : OrdinaryBase J K p
  off : ∀ i ∈ Icc L R, ordinate J K p i ≠ 0
  bounds : ∃ a b : ℚ, L = (a:ℝ) ∧ R = (b:ℝ)

def QuietAxis (J : Camera) (K : Knot) (p L t R : ℝ) :=
  ∀ i ∈ Icc L R, ∀ j ∈ Icc L R, i < j → ActivePair J K p i j →
    proj J K p i ≠ proj J K p t

def IsolatedAxis (J : Camera) (K : Knot) (p L t R : ℝ) :=
  ∀ i ∈ Icc L R, proj J K p i = proj J K p t → i = t

theorem IsolatedAxis.quiet (h : IsolatedAxis J K p L t R) : QuietAxis J K p L t R :=
  fun i mi j mj ij a eq => ij.ne ((h i mi eq).trans (h j mj (a.same.symm.trans eq)).symm)

theorem OrdArc.back (h : OrdArc J K p L t R) :
    OrdArc J K.back (-p) (backwards R) (backwards t) (backwards L) := by
  refine ⟨h.toTarget.back,h.core.back,?_,?_⟩
  · intro i m
    have n := h.off (backwards i) (reverse_icc m)
    simpa only [back_back] using (back_ordinate J K p (backwards i)).trans_ne n
  obtain ⟨a,b,ea,eb⟩ := h.bounds
  exact ⟨-1-b,-1-a,by simp [backwards,eb],by simp [backwards,ea]⟩

theorem QuietAxis.back (h : QuietAxis J K p L t R) :
    QuietAxis J K.back (-p) (backwards R) (backwards t) (backwards L) := by
  intro i mi j mj l u e
  have a : ActivePair J K p (backwards j) (backwards i) := by
    simpa only [back_twice,neg_neg] using u.back
  apply h _ (reverse_icc mj) _ (reverse_icc mi) (back_order l) a
  have g := u.same.symm.trans e
  rwa [proj_backwards,reverse_proj] at g

theorem OrdArc.limitB (h : OrdArc J K p L t R) (li : L ≤ i) (ij : i < j) (jr : j ≤ R)
    (m : ∃ᶠ w : ℝ × ℝ in 𝓝 (i,j), StraddleB J K p .plane w.1 w.2) :
    StraddleB J K p .plane i j := by
  have mi : i ∈ Icc L R := ⟨li,ij.le.trans jr⟩
  exact straddle_limit h.core.faithful (h.live _ mi) (h.live _ ⟨li.trans ij.le,jr⟩) ij (h.small li jr)
    (fun z => (h.off _ mi (z.resolve_right (by rintro ⟨⟩))).elim) m

theorem OrdArc.limitF (h : OrdArc J K p L t R) (li : L ≤ i) (ij : i < j) (jr : j ≤ R)
    (m : ∃ᶠ w : ℝ × ℝ in 𝓝 (i,j), StraddleF J K p .plane w.1 w.2) :
    StraddleF J K p .plane i j :=
  h.back.limitB (sub_le_sub_left jr _) (sub_lt_sub_left ij _) (sub_le_sub_left li _)
    (reverse_near.frequently m)

theorem OrdArc.limit (h : OrdArc J K p L t R) (li : L ≤ i) (ij : i < j) (jr : j ≤ R)
    (m : ∃ᶠ w : ℝ × ℝ in 𝓝 (i,j), ActivePair J K p w.1 w.2) :
    ActivePair J K p i j :=
  (frequently_or_distrib.mp m).imp (h.limitB li ij jr) (h.limitF li ij jr)

end
end Tame.Level
end

/-! ## Intrexagon.OrdinaryMax -/
section

/-! # Away from the special level the alternating expansion is nested -/
namespace Tame.Level
open Set Filter Topology Placed Chord Support
noncomputable section

variable {J : Camera} {K : Knot} {p t a b c d i j l x y z u v w s L R : ℝ}

theorem OrdArc.earlier (h : OrdArc J K p L t R) (mi : i ∈ Icc L R)
    (a : Earlier J K p .plane i j) : i ≤ j :=
  a.resolve_right fun e => h.off i mi (e.1.resolve_right (by rintro ⟨⟩))

theorem OrdArc.expand (h : OrdArc J K p L t R) {D : Set ℝ} (sub : D ⊆ Icc L R)
    (mx : x ∈ D) (my : y ∈ D) (xy : x < y) (start : ActivePair J K p x y) :
    ∃ i ∈ D, ∃ j ∈ D, i ≤ x ∧ y ≤ j ∧
      (TerminalB J K p .plane D i j ∨ TerminalF J K p .plane D i j) := by
  have stop (s : Run J K p .plane L R) : False := by
    have mb (n) : s.b n ∈ Icc L R := ⟨s.lb n,(s.B n).lt.le.trans (s.dr n)⟩
    have md (n) : s.d n ∈ Icc L R := ⟨(s.lb n).trans (s.B n).lt.le,s.dr n⟩
    exact s.nested h.toTarget h.core.faithful id
      (fun n => h.earlier (mb _) (s.down n).other.1)
      (fun n => h.earlier (md _) (s.up n).more) (fun n => (s.down n).other.2)
  obtain ⟨i,mi,j,mj,e,z⟩ := terminate stop sub mx my
    (start.imp (fun b => ⟨xy,b⟩) (fun f => ⟨sub_lt_sub_left xy _,f⟩))
  exact ⟨i,mi,j,mj,h.earlier (sub mi) e.1,h.earlier (sub my) e.2,z⟩

end
end Tame.Level
end

/-! ## Intrexagon.OrdinaryExtrema -/
section

/-! # The two extremal cuts in the absence of central active pairs -/
namespace Tame.Level
open Set Filter Topology Placed Chord Support
noncomputable section

variable {J : Camera} {K : Knot} {p t a b c d i j l r x y u w s L R : ℝ}

theorem OrdArc.Bcompact (s : OrdArc J K p L t R) (q : QuietAxis J K p L t R) (tr : t < r) :
    IsCompact (Bset J K p .plane L t r R) := by
  have sub : Bset J K p .plane L t r R ⊆ Icc L t ×ˢ Icc r R :=
    fun _ u => ⟨⟨u.1.1,u.1.2.le⟩,u.2.1⟩
  apply (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset _ sub
  apply isClosed_of_closure_subset
  rintro ⟨i,j⟩ m
  obtain ⟨⟨li,it⟩,⟨rj,jr⟩⟩ := closure_minimal sub (isClosed_Icc.prod isClosed_Icc) m
  have ij := it.trans_lt (tr.trans_le rj)
  have b := s.limitB li ij jr ((near_of_closure m).mono fun _ e => e.2.2)
  refine ⟨⟨li,it.lt_of_ne ?_⟩,⟨rj,jr⟩,b⟩
  intro e
  exact q i ⟨li,ij.le.trans jr⟩ j ⟨li.trans ij.le,jr⟩ ij (.inl b) (congrArg _ e)

theorem OrdArc.Fcompact (s : OrdArc J K p L t R) (q : QuietAxis J K p L t R) (lt : l < t) :
    IsCompact (Fset J K p .plane L l t R) := by
  exact compact_forward (s.back.Bcompact q.back (sub_lt_sub_left lt _))

end
end Tame.Level
end

/-! ## Intrexagon.OrdinaryChoose -/
section
/-! # Controlling both locations in the two-straddler construction -/
namespace Tame.Level
open Set Filter Topology Placed Chord Support
noncomputable section

variable {J : Camera} {K : Knot} {p t a b c d i j k l r x y z u v w s L R : ℝ}

theorem OrdArc.choose (s : OrdArc J K p L t R) (q : QuietAxis J K p L t R)
    (b : Across t (StraddleB J K p .plane)) (f : Across t (StraddleF J K p .plane))
    {u w : ℝ} (ut : u < t) (tw : t < w) :
    ∃ l ∈ Ioo (max L u) t, ∃ r ∈ Ioo t (min R w), Shape J K p .plane L l t r R (fun _ => False) := by
  apply s.choose_cut (fun lt => s.Fcompact q lt) (fun tr => s.Bcompact q tr) _ b f ut tw
  intro x xt
  have u : ∀ᶠ l in 𝓝 t, ∀ z ∈ Icc L x ×ˢ Icc t R,
      ¬ (StraddleB J K p .plane z.1 z.2 ∧ proj J K p z.1 = proj J K p l) := by
    apply (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually
    rintro ⟨i,j⟩ ⟨mi,mj⟩
    apply not_frequently.mp
    intro bad
    have ij := mi.2.trans_lt (xt.trans_le mj.1)
    have act := s.limitB mi.1 ij mj.2 ((continuous_snd.tendsto (t,i,j)).frequently
      (bad.mono fun _ h => h.1))
    have im : i ∈ Icc L R := ⟨mi.1,ij.le.trans mj.2⟩
    apply q i im j ⟨mi.1.trans ij.le,mj.2⟩ ij (.inl act)
    have ct := view_ct (s.live t ⟨s.lt.le,s.tr.le⟩)
    exact tendsto_nhds_unique_of_frequently_eq
      ((view_ct (s.live i im)).tendsto.comp ((continuous_fst.comp continuous_snd).tendsto (t,i,j)))
      (ct.tendsto.comp (continuous_fst.tendsto (t,i,j))) (bad.mono fun _ v => v.2)
  filter_upwards [u] with l hl _ i mi j mj h e
  exact lt_of_not_ge fun a => hl (i,j) ⟨⟨mi.1,a⟩,Ioc_subset_Icc_self mj⟩ ⟨h,e⟩

end
end Tame.Level
end

/-! ## Intrexagon.OrdinaryChoice -/
section

/-! # Ordinary half-interval cuts when all central comparisons are weak -/
namespace Tame.Level
open Set Filter Topology Placed Chord Support
noncomputable section

variable {J : Camera} {K : Knot} {p t a b c i j k l r x y z u v L R : ℝ} {A : Pt}

inductive HalfChoice (J : Camera) (K : Knot) (p a b c : ℝ) : Prop
  | forward {i : ℝ} : i ∈ Ico a b → TerminalF J K p .plane (Icc a c) i b → HalfChoice J K p a b c
  | backward {j : ℝ} : j ∈ Ioc b c → TerminalB J K p .plane (Icc a c) b j → HalfChoice J K p a b c
  | free : Skips J K p b → (∀ i ∈ Icc a b, ∀ j ∈ Icc b c, i < j → ¬ ActivePair J K p i j) →
      HalfChoice J K p a b c

theorem OrdArc.skip (h : OrdArc J K p L t R) (la : L ≤ a) (ab : a < b) (br : b ≤ R) (A : Pt) :
    ∃ i ∈ Ioo a b, proj J K p i ≠ A ∧ Skips J K p i := by
  have inc := Ioo_subset_Icc_self.trans (Icc_subset_Icc la br)
  let f := proj J K p
  obtain ⟨z,mz⟩ := nonempty_Ioo.mpr ab
  obtain ⟨x,nx,mx⟩ := ((Split.other h.core.split (h.live z (inc mz)) A).and_eventually
    (eventually_mem_set.mpr (isOpen_Ioo.mem_nhds mz))).exists
  by_contra bad
  have thin : Graph.SparsePlane J K p := by
    by_contra z
    exact bad ⟨x,mx,nx,fun u => (z u).elim⟩
  have conn := isPreconnected_Ioo.image f (h.cont_proj.mono inc)
  have sub : f '' Ioo a b ⊆ {A} ∪ Graph.weak J K p (Graph.ordinary J K p) := by
    rintro _ ⟨i,y,rfl⟩
    by_cases e : f i = A
    · exact Or.inl e
    exact Or.inr (by_contra fun m => bad ⟨i,y,e,fun _ => m⟩)
  have one := Graph.Thin.isolated thin isClosed_singleton conn sub (mem_image_of_mem f mx) nx
  obtain ⟨y,ny,my⟩ := ((Split.other h.core.split (h.live x (inc mx)) (f x)).and_eventually
    (eventually_mem_set.mpr (isOpen_Ioo.mem_nhds mx))).exists
  exact ny (one (mem_image_of_mem f my) (mem_image_of_mem f mx))

theorem QuietAxis.half (q : QuietAxis J K p L t R) (tr : t ≤ R) : QuietAxis J K p L t t :=
  fun i mi j mj => q i (Icc_subset_Icc_right tr mi) j (Icc_subset_Icc_right tr mj)

/-- If each earlier point excludes the endpoint, compactness gives a
common final interval excluding all those points. -/
theorem late_exclusion {G : ℝ → ℝ → Prop} (xt : x < t)
    (avoid : ∀ i ∈ Icc L x, ¬ ∃ᶠ w : ℝ × ℝ in 𝓝 (i,t), G w.1 w.2) :
    ∃ v ∈ Ioo x t, ∀ j ∈ Icc v t, ∀ i ∈ Icc L x, ¬ G i j := by
  have ev : ∀ᶠ j in 𝓝 t, ∀ i ∈ Icc L x, ¬ G i j :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun i mi =>
      (continuous_swap.tendsto (t,i)).eventually (not_frequently.mp (avoid i mi))
  obtain ⟨l,r,⟨lt,tr⟩,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp ev
  obtain ⟨v,m,vt⟩ := exists_between (max_lt xt lt)
  obtain ⟨xv,lv⟩ := max_lt_iff.mp m
  exact ⟨v,⟨xv,vt⟩,fun _ mj => sub ⟨lv.trans_le mj.1,mj.2.trans_lt tr⟩⟩

theorem OrdArc.late (h : OrdArc J K p L t R) (q : QuietAxis J K p L t t)
    (xt : x < t) : ∃ v ∈ Ioo x t, ∀ j ∈ Icc v t, ∀ i ∈ Icc L x, ¬ ActivePair J K p i j := by
  apply late_exclusion xt
  intro i mi f
  have it := mi.2.trans_lt xt
  have g := h.limit mi.1 it h.tr.le f
  exact q _ ⟨mi.1,it.le⟩ _ ⟨h.lt.le,le_rfl⟩ it g g.same

theorem OrdArc.left (h : OrdArc J K p L t R) (q : QuietAxis J K p L t t)
    (xt : x < t) : ∃ l ∈ Ioo (max L x) t, proj J K p l ≠ proj J K p t ∧ HalfChoice J K p L l t := by
  obtain ⟨v,⟨xv,vt⟩,avoid⟩ := h.late q (max_lt h.lt xt)
  by_cases hit : ∃ i ∈ Ioo (max L x) t, ∃ j ∈ Ico v t, i < j ∧ ActivePair J K p i j
  · obtain ⟨i,mi,j,mj,ij,u⟩ := hit
    have li := (max_lt_iff.mp mi.1).1.le
    obtain ⟨a,ma,b,mb,ai,jb,g⟩ := h.expand (D := Icc L t) (Icc_subset_Icc_right h.tr.le) ⟨li,mi.2.le⟩
      ⟨li.trans ij.le,mj.2.le⟩ ij u
    have ab := ai.trans_lt (ij.trans_le jb)
    have z : ActivePair J K p a b := g.imp (fun y => y.active) (fun y => y.pair.active)
    have ne := q a ma b mb ab z
    have bt := mb.2.lt_of_ne fun e => ne (z.same.trans (congrArg _ e))
    rcases g with c|c
    · have xa : max L x < a := lt_of_not_ge fun k =>
        avoid b ⟨mj.1.trans jb,mb.2⟩ a ⟨ma.1,k⟩ z
      exact ⟨a,⟨xa,ab.trans bt⟩,ne,.backward ⟨ab,mb.2⟩ c⟩
    exact ⟨b,⟨mi.1.trans (ij.trans_le jb),bt⟩,z.same.symm.trans_ne ne,
      .forward ⟨ma.1,ab⟩ c⟩
  obtain ⟨l,ml,ne,skip⟩ := h.skip ((le_max_left _ _).trans xv.le) vt h.tr.le (proj J K p t)
  refine ⟨l,⟨xv.trans ml.1,ml.2⟩,ne,.free skip ?_⟩
  intro i mi j mj ij z
  have vj := ml.1.le.trans mj.1
  have xi := lt_of_not_ge (fun a => avoid j ⟨vj,mj.2⟩ i ⟨mi.1,a⟩ z)
  have jt := mj.2.lt_of_ne (fun e => q i ⟨mi.1,mi.2.trans ml.2.le⟩ j
    ⟨mi.1.trans ij.le,mj.2⟩ ij z (z.same.trans (congrArg _ e)))
  exact hit ⟨i,⟨xi,ij.trans jt⟩,j,⟨vj,jt⟩,ij,z⟩

end
end Tame.Level
end

/-! ## Intrexagon.OrdinaryReverse -/
section

/-! # The ordinary choice on the opposite half -/
namespace Tame.Level
open Set Filter Topology Placed Chord Support
noncomputable section

variable {J : Camera} {K : Knot} {p t b i j r x z u v w s L R : ℝ}

theorem weak_turn :
    Graph.weak J K p (Graph.ordinary J K p) ⊆
      Graph.weak J K.back (-p) (Graph.ordinary J K.back (-p)) := by
  rintro u ⟨i,m,j,f,h,rfl⟩
  refine ⟨backwards i,(back_ordinate J K p i).trans_ne m,backwards j,f.back,?_,?_⟩
  · intro g
    apply h
    simpa only [back_twice,neg_neg,back_back] using ordinary_back g
  simp only [proj,alt,back_ray]

theorem Skips.unturn (h : Skips J K.back (-p) b) : Skips J K p (backwards b) := by
  have e : Graph.weak J K.back (-p) (Graph.ordinary J K.back (-p)) =
      Graph.weak J K p (Graph.ordinary J K p) :=
    Subset.antisymm (by simpa only [back_twice,neg_neg] using
      (weak_turn (K := K.back) (p := -p) (J := J))) weak_turn
  intro s
  unfold Graph.SparsePlane at s
  have z := h (by unfold Graph.SparsePlane; rwa [e])
  rw [e,← back_back b] at z
  simpa only [proj,alt,back_ray] using z

theorem HalfChoice.unturn (h : HalfChoice J K.back (-p) (backwards R) b (backwards t)) :
    HalfChoice J K p t (backwards b) R := by
  cases h with
  | forward m g =>
    have w := g.back
    rw [back_twice,neg_neg,Stack.back_icc] at w
    exact .backward ⟨back_order m.2,sub_le_comm.mp m.1⟩ w
  | backward m g =>
    have w := g.back
    rw [back_twice,neg_neg,Stack.back_icc] at w
    exact .forward ⟨le_sub_comm.mp m.2,back_order m.1⟩ w
  | free s n =>
    refine .free s.unturn ?_
    rintro i ⟨ti,ib⟩ j ⟨bj,jr⟩ ij f
    exact n _ ⟨back_order.antitone jr,sub_le_comm.mp bj⟩
      _ ⟨le_sub_comm.mp ib,back_order.antitone ti⟩ (back_order ij) f.back

theorem OrdArc.right (h : OrdArc J K p L t R) (q : QuietAxis J K p L t R)
    (tx : t < x) : ∃ r ∈ Ioo t (min R x), proj J K p r ≠ proj J K p t ∧ HalfChoice J K p t r R := by
  obtain ⟨b,⟨lo,hi⟩,ne,u⟩ := h.back.left (q.back.half h.back.tr.le) (sub_lt_sub_left tx (-1))
  refine ⟨backwards b,?_,?_,u.unturn⟩
  · obtain ⟨v,w⟩ := max_lt_iff.mp lo
    exact ⟨lt_sub_comm.mp hi,lt_min (sub_lt_comm.mp v) (sub_lt_comm.mp w)⟩
  intro e
  apply ne
  rw [← back_back b]
  simpa only [proj,alt,back_ray] using e

end
end Tame.Level
end

/-! ## Intrexagon.OrdinaryGuarded -/
section

/-! # Open comparisons at a chosen cut, including the two terminal orientations -/
namespace Tame.Level
open Set Filter Topology Placed Chord Support
noncomputable section

variable {J : Camera} {K : Knot} {p t a b c d i j z u w s L R : ℝ} {D : Set ℝ}

theorem OrdArc.no_opposition (h : OrdArc J K p L t R) (g : TerminalB J K p .plane D b d)
    (ma : a ∈ D) (mc : c ∈ D) (la : L ≤ a) (ab : a < b) (bc : b < c) (cr : c ≤ R)
    (dr : d ≤ R) (f : Bond J K p a c) : ¬ OrdinaryFull J K p a c := by
  intro u
  have n := h.off c ⟨la.trans (ab.trans bc).le,cr⟩
  rcases lt_or_ge c d with cd|dc
  · have nz := h.off b ⟨la.trans ab.le,bc.le.trans cr⟩
    exact h.core.guard h.toTarget la ab bc cd dr f g.active.bond n u (g.active.ordinary nz)
  exact g.containing ma mc ab.le dc
    (f.back.ordinary ((back_ordinate _ _ _ _).trans_ne n) (ordinary_back u))

theorem HalfChoice.plan (w : HalfChoice J K p a b c)
    (mb : b ∈ Ioo a c) (off : ordinate J K p b ≠ 0) :
    ∃ P Q, CutSource J K p .plane a b c P Q := by
  cases w with
  | backward m g =>
    exact ⟨_,_,.backward m g Ico_subset_Icc_self (.inl (right_mem_Icc.mpr (mb.1.trans mb.2).le))⟩
  | forward m g => exact ⟨_,_,.forward m g⟩
  | free s m =>
    refine ⟨_,_,.ordinary rfl ⟨mb.1,mb.2,off,s,?_⟩⟩
    intro i mi j mj g
    exact m _ mi _ mj (g.bond.apart (mi.2.trans mj.1)) (.inl g)

/-- A cut on an arc off the special level excludes opposing full pairs.
This applies unchanged when the terminal interval has been shortened. -/
theorem CutSource.not_full {P Q : Set ℝ} (src : CutSource J K p .plane a b c P Q)
    (h : OrdArc J K p L t R) (sub : Icc a c ⊆ Icc L R) (mb : b ∈ Ioo a c)
    (mi : i ∈ P) (mj : j ∈ Q) (f : Bond J K p j i) : ¬ OrdinaryFull J K p j i := by
  have ac := (mb.1.trans mb.2).le
  have la := (sub (left_mem_Icc.mpr ac)).1
  have cr := (sub (right_mem_Icc.mpr ac)).2
  cases src with
  | backward m g inc last =>
    have endpt := last.resolve_right (h.off _ (sub (right_mem_Icc.mpr ac)))
    apply h.no_opposition g (inc ⟨mj.1,mj.2.trans mb.2⟩) _ (la.trans mj.1)
      mj.2 mi.1 (mi.2.trans cr) (m.2.trans cr) f
    exact mi.2.eq_or_lt.elim (fun e => e.symm ▸ endpt) fun u => inc ⟨(mb.1.trans mi.1).le,u⟩
  | forward m g =>
    intro u
    exact h.back.no_opposition g.back (mem_image_of_mem _ ⟨(mb.1.trans mj.1).le,mj.2⟩)
      (mem_image_of_mem _ ⟨mi.1,(mi.2.trans mb.2).le⟩) (sub_le_sub_left (mj.2.trans cr) _)
      (sub_lt_sub_left mj.1 _) (sub_lt_sub_left mi.2 _) (sub_le_sub_left (la.trans mi.1) _)
      (sub_le_sub_left (la.trans m.1) _) f.back (ordinary_back u)
  | ordinary _ z =>
    exact z.weak (Ico_subset_Icc_self mi) (Ioc_subset_Icc_self mj) f
      (h.off i (sub ⟨mi.1,(mi.2.trans mb.2).le⟩))

end
end Tame.Level
end

/-! ## Intrexagon.OrdinaryHalves -/
section

/-! # Separating the two halves on an ordinary target -/
namespace Tame.Level
open Set Filter Topology Placed Chord Support
noncomputable section

variable {J : Camera} {K : Knot} {p t a b c i j l x y u v w L R : ℝ}
open Flow Turn Stack

theorem OrdArc.track (h : OrdArc J K p L t R) :
    Flow.Track (Chord.image J K p) L t R := h.faithful_track h.core.faithful

def CentralOrder (J : Camera) (K : Knot) (p L t R : ℝ) :=
  OrderedAt (Chord.image J K p '' Icc L t) (Chord.image J K p '' Icc t R) (proj J K p t)

theorem IsolatedAxis.order (q : IsolatedAxis J K p L t R) (h : Target J K p L t R) :
    CentralOrder J K p L t R := by
  rintro _ ⟨i,mi,rfl⟩ _ ⟨j,mj,rfl⟩ a b
  rw [q i (Icc_subset_Icc_right h.tr.le mi) a,q j (Icc_subset_Icc_left h.lt.le mj) b]

theorem OrdArc.misses_away (h : OrdArc J K p L t R) (sp : Graph.SparsePlane J K p)
    (miss : Missing (StraddleB J K p .plane) L t R) :
    ∀ S, IsPreconnected S → S ⊆ insert (t,t) (faults (Chord.image J K p) L t R) →
    ∀ x ∈ S, x ∈ faults (Chord.image J K p) L t R → proj J K p x.1 ≠ proj J K p t →
      S.Subsingleton ∧ ∃ n : Dir, S ⊆ (closure (aiming (Chord.image J K p) n.val))ᶜ := by
  intro S c inc x xs _ away
  exact h.toTarget.misses_away h.track h.core.split sp miss isClosed_singleton
    (mem_singleton _) (fun _ m _ => h.off _ m) c inc xs away

theorem OrdArc.misses (h : OrdArc J K p L t R) (sp : Graph.SparsePlane J K p)
    (miss : Missing (StraddleB J K p .plane) L t R) (o : CentralOrder J K p L t R) :
    Misses (Chord.image J K p) L t R :=
  fun S c inc x xs a => (h.misses_away sp miss S c inc x xs a fun e =>
    a.2.2.not_ge (o _ (mem_image_of_mem _ (Ico_subset_Icc_self a.1.1))
      _ (mem_image_of_mem _ (Ioc_subset_Icc_self a.1.2)) e (a.2.1.symm.trans e))).2

end
end Tame.Level
end

/-! ## Intrexagon.OrdinaryClose -/
section

/-! # Closing either half with unchanged views at repeated projections -/
namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear
variable {J : Camera} {K : Knot} {p t a b c d i j k x y z L l r R : ℝ} {f : ℝ → Strip}
  {I P Q : Set ℝ} {F : Set Strip} {M : Strip ≃ₜ Strip} {u v : Z}

structure LocalRead (J : Camera) (K : Knot) (p : ℝ) (f : ℝ → Strip) (I : Set ℝ) : Prop where
  cont : ContinuousOn f I
  inj : InjOn f I
  thin : ∀ v, Thin f I v
  read : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → (f i).2 = (f j).2 → SameView J K p f I i
  ordered : ∀ i ∈ I, ∀ j ∈ I, (f j).1 < (f i).1 → (f i).2 = (f j).2 → Bond J K p j i

theorem OrdArc.local_read (h : OrdArc J K p L t R)
    (sub : Icc a c ⊆ Icc L R) (m : ∀ i, (M i).1 = i.1)
    (thin : ∀ v, Thin (M ∘ Chord.image J K p) (Icc L R) v)
    (still : ∀ i ∈ Icc a c, ∀ j ∈ Icc a c, i ≠ j →
      (M (Chord.image J K p i)).2 = (M (Chord.image J K p j)).2 →
      Still (Chord.image J K p) (Icc L R) M i)
    (low : LowerBy (M ∘ Chord.image J K p) f (Icc a c)) :
    LocalRead J K p f (Icc a c) := by
  have k : Pieces (M ∘ Chord.image J K p) (Icc a c) ∅ ∅ :=
    ⟨isCompact_Icc,M.continuous.comp_continuousOn (h.track.cont.mono sub),
      M.injective.injOn.comp (h.track.inj.mono sub) (mapsTo_univ _ _),empty_subset _,empty_subset _⟩
  have r (i) (mi : i ∈ Icc a c) (j) (mj : j ∈ Icc a c) (n : i ≠ j) (e : (f i).2 = (f j).2) :
      SameView J K p f (Icc a c) i := by
    have v := still _ mi _ mj n ((low.fixed mi).symm.trans (e.trans (low.fixed mj)))
    filter_upwards [self_mem_nhdsWithin,v.filter_mono (nhdsWithin_mono _ sub)] with x y z
    exact (low.fixed y).trans (congrArg Prod.snd z)
  refine ⟨(k.lower low).cont,(k.lower low).inj,fun v =>
    thin_on (fun _ y => (low.fixed y).symm) ((thin v).mono sub),r,?_⟩
  intro i mi j mj lt e
  have n : i ≠ j := fun d => lt.ne (congrArg (fun x => (f x).1) d.symm)
  have same := (low.fixed mj).symm.trans (e.symm.trans (low.fixed mi))
  have l := (low.before mj mi same).mp lt
  simp only [Function.comp_apply,m] at l
  exact ⟨h.live _ (sub mj),h.live _ (sub mi),((r j mj i mi n.symm e.symm).here mj).symm.trans
    (e.symm.trans ((r i mi j mj n e).here mi)),l⟩

theorem OrdArc.plain (h : OrdArc J K p L t R) (sub : Icc a c ⊆ Icc L R)
    (inc : Icc a c ⊆ I) (low : LowerBy (Chord.image J K p) f I) :
    LocalRead J K p f (Icc a c) := by
  apply h.local_read (M := Homeomorph.refl _) sub (fun _ => rfl)
    (h.core.split.thin h.short h.live) (fun _ _ _ _ _ _ => Eventually.of_forall fun _ => rfl)
  obtain ⟨s,cs,m⟩ := low
  exact ⟨s,cs,fun _ v => m _ (inc v)⟩

theorem LocalRead.traced (h : LocalRead J K p f I) (k : Pieces f I P Q)
    (z : ∀ i ∈ I, ordinate J K p i ≠ 0) (w : ∀ i ∈ P, ∀ j ∈ Q, (f j).1 < (f i).1 →
      Bond J K p j i → ¬ OrdinaryFull J K p j i) :
    Traced J K p f I P Q := by
  intro i mi j mj l e
  have a := k.first mi
  have b := k.last mj
  have y := h.ordered i a j b l e
  have n : i ≠ j := fun d => l.ne (congrArg (fun x => (f x).1) d.symm)
  exact ⟨y,z _ a,w _ mi _ mj l y,h.read _ a _ b n e,h.read _ b _ a n.symm e.symm⟩

theorem LocalRead.cut (h : LocalRead J K p f I) (k : Pieces f I P Q)
    (off : ordinate J K p b ≠ 0) (e : (f b).2 ∈ ErrorFootprint f P Q) :
    CutFiber J K p f I P Q b := by
  refine ⟨fun m => (off m).elim,?_⟩
  rintro _ x mx eq
  refine ⟨?_,fun j mj u l => h.ordered _ mx _ mj l (eq.trans u.symm)⟩
  obtain ⟨i,⟨m,j,n,l,u⟩,d⟩ := e
  rcases eq_or_ne x i with rfl|v
  · exact h.read x mx j (k.last n) (fun e => l.ne (congrArg (fun x => (f x).1) e.symm)) u
  exact h.read x mx i (k.first m) v (eq.trans d.symm)

/-- The ordinary and trimmed cuts use the same open motion. Isolation
is only needed when the fixed slab actually meets the interval. -/
theorem LocalRead.opens (z : LocalRead J K p f (Icc a c))
    (h : OrdArc J K p L t R) (dust : Graph.CleanPlane J K p)
    (ends : (a = L ∧ c = t) ∨ (a = t ∧ c = R))
    (cut : b ∈ Ioo a c) (src : CutSource J K p .plane a b c P Q)
    (diff : (f t).2 ≠ (f b).2)
    (cl : IsClosed F) (slab : SafeSlab F) (pin : f t ∈ F ∨ t ∈ Q)
    (lock : ∀ i ∈ Icc a c, f i ∈ F → i = t)
    (iso : f t ∈ F → ∀ i ∈ Icc a c, (f i).2 = (f t).2 → i = t) :
    HalfFrame f a b c t P Q F ∧ OpenMotion f a c P Q F := by
  have sub : Icc a c ⊆ Icc L R := by
    rcases ends with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact h.track.left
    exact h.track.right
  have d : SplitAt a b c P Q := src.order
  have k := d.pieces cut z.cont z.inj
  have mb := Ioo_subset_Icc_self cut
  have away {i} (mi : i ∈ Icc a c) (u : f i ∈ F) : (f i).2 ≠ (f b).2 := by
    rw [lock _ mi u]
    exact diff
  have fr : HalfFrame f a b c t P Q F :=
    ⟨cut,d,k,z.thin,cl,slab,fun u => away mb u rfl,lock,
      fun _ mi u e => (away (k.first mi) u e).elim,fun _ mi u e => (away (k.last mi) u e).elim⟩
  refine ⟨fr,?_⟩
  have tr := z.traced k (fun _ u => h.off _ (sub u)) (fun _ m _ n _ =>
    src.not_full h sub cut m n)
  have err := tr.errors k dust.sparse
  have good : f t ∈ F → (f t).2 ∉ ErrorFootprint f P Q := by
    rintro ft ⟨i,⟨mi,j,mj,lt,e⟩,eq⟩
    have y := iso ft i (k.first mi) eq
    have u := iso ft j (k.last mj) (e.symm.trans eq)
    exact lt.ne (congrArg (fun x => (f x).1) (u.trans y.symm))
  by_cases hit : (f b).2 ∈ ErrorFootprint f P Q
  · exact ordinary ⟨h.toTarget,h.core,dust,ends,.inl src,fr,pin,good,fun _ => diff,tr,err,
      z.cut k (h.off _ (sub mb)) hit⟩ ⟨_,hit⟩
  exact open_of_clear_cut fr err good hit

theorem LocalRead.closed (z : LocalRead J K p f (Icc a c))
    (h : OrdArc J K p L t R) (dust : Graph.CleanPlane J K p)
    (ends : (a = L ∧ c = t) ∨ (a = t ∧ c = R))
    (cut : b ∈ Ioo a c) (choice : HalfChoice J K p a b c)
    (iso : ∀ i ∈ Icc a c, (f i).2 = (f t).2 → i = t)
    (cl : IsClosed F) (slab : SafeSlab F) (pin : f t ∈ F)
    (lock : ∀ i ∈ Icc a c, f i ∈ F → i = t) :
    ClosedMotion f a b c F := by
  have bounds : b ∈ Icc L R ∧ b ≠ t := by
    rcases ends with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨h.track.left (Ioo_subset_Icc_self cut),cut.2.ne⟩
    exact ⟨h.track.right (Ioo_subset_Icc_self cut),cut.1.ne'⟩
  obtain ⟨P,Q,src⟩ := choice.plan cut (h.off b bounds.1)
  obtain ⟨fr,o⟩ := z.opens h dust ends cut src
    (fun e => bounds.2 (iso _ (Ioo_subset_Icc_self cut) e.symm))
    cl slab (.inl pin) lock (fun _ => iso)
  exact fr.finish Tip.repaired o

end
end Tame.Level
end

/-! ## Intrexagon.OrdinaryBox -/
section

/-! # Independent cuts yield a box when the central viewing ray is isolated -/
namespace Tame.Angle
open Set Filter Topology Placed Chord Support
noncomputable section

variable {J : Camera} {K : Knot} {p t a b c d i j x y u v w r L R : ℝ} {I : Set ℝ} {A : Pt}
open Graph Level
variable {l : ℝ}
open Turn Stack Flow
variable {M N : Strip ≃ₜ Strip} {f : ℝ → Strip} {S T' : Set ℝ}

structure PreparedView (f : ℝ → Strip) (L t R : ℝ) (S : Set ℝ) (M : Strip ≃ₜ Strip) : Prop where
  approx : PL.Made M
  height : ∀ x, (M x).1 = x.1
  thin : ∀ v, Thin (M ∘ f) (Icc L R) v
  center : M (f t) = f t
  iso : ∀ i ∈ S, (M (f i)).2 = (M (f t)).2 → i = t
  fixed : ∀ i ∈ Icc L R, i ∉ S → M (f i) = f i
  same : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → (M (f i)).2 = (M (f j)).2 →
    Clear.Still f (Icc L R) M i
  cross : ∀ i ∈ S, i ≠ t → ∀ j ∈ Icc L R, (f j).1 < (f i).1 →
    (M (f i)).2 = (M (f j)).2 → Clear.Still f (Icc L R) M i ∧ Clear.Still f (Icc L R) M j

theorem PreparedView.refl (q : ∀ v, Thin f (Icc L R) v)
    (iso : ∀ i ∈ S, (f i).2 = (f t).2 → i = t) :
    PreparedView f L t R S (Homeomorph.refl _) := by
  have st (i) : Clear.Still f (Icc L R) (Homeomorph.refl _) i := Eventually.of_forall fun _ => rfl
  exact ⟨(PL.linear (ContinuousLinearEquiv.refl ℝ Strip)).made,fun _ => rfl,q,rfl,
    iso,fun _ _ _ => rfl,fun i _ _ _ _ _ => st i,fun i _ _ j _ _ _ => ⟨st i,st j⟩⟩

theorem PreparedView.isolated (w : PreparedView f L t R S M)
    {g : ℝ → Strip} (a : I ⊆ S) (mt : t ∈ I) (b : LowerBy (M ∘ f) g I) :
    ∀ i ∈ I, (g i).2 = (g t).2 → i = t :=
  fun _ mi e => w.iso _ (a mi) ((b.fixed mi).symm.trans (e.trans (b.fixed mt)))

theorem PreparedView.left (w : PreparedView (Chord.image J K p) L t R S M)
    (h : OrdArc J K p L t R) (dust : CleanPlane J K p)
    (q : QuietAxis J K p L t t) (l : Icc L t ⊆ S)
    (op : OpenHalves f L t R) (low : LowerBy (M ∘ Chord.image J K p) f (Icc L t)) :
    LeftCut f L t := by
  have r := h.local_read h.track.left w.height w.thin
    (fun _ m _ n => w.same _ (l m) _ (l n)) low
  have iso := w.isolated l (right_mem_Icc.mpr h.lt.le) low
  intro δ pos
  obtain ⟨b,mb,_,c⟩ := h.left q (sub_lt_self _ pos)
  have cut : b ∈ Ioo L t := ⟨(max_lt_iff.mp mb.1).1,mb.2⟩
  have lock : ∀ i ∈ Icc L t, f i ∈ abovePlane → i = t :=
    fun i mi u => mi.2.eq_or_lt.resolve_right (fun it => (op.below i ⟨mi.1,it⟩).not_ge u)
  exact ⟨b,mb,(r.closed h dust (.inl ⟨rfl,rfl⟩) cut c iso above_closed above_safe
    op.zero.ge lock).left δ pos⟩

theorem PreparedView.right (w : PreparedView (Chord.image J K p) L t R S M)
    (h : OrdArc J K p L t R) (dust : CleanPlane J K p)
    (q : QuietAxis J K p L t R) (l : Icc t R ⊆ S)
    (op : OpenHalves f L t R) (low : LowerBy (M ∘ Chord.image J K p) f (Icc t R)) :
    RightCut f t R := by
  have r := h.local_read h.track.right w.height w.thin
    (fun _ m _ n => w.same _ (l m) _ (l n)) low
  have iso := w.isolated l (left_mem_Icc.mpr h.tr.le) low
  intro δ pos
  obtain ⟨b,mb,_,c⟩ := h.right q (lt_add_of_pos_right _ pos)
  have cut : b ∈ Ioo t R := ⟨mb.1,(lt_min_iff.mp mb.2).1⟩
  have lock : ∀ i ∈ Icc t R, f i ∈ belowPlane → i = t :=
    fun i mi u => (mi.1.eq_or_lt.resolve_right (fun ti => (op.above i ⟨ti,mi.2⟩).not_ge u)).symm
  exact ⟨b,mb,(r.closed h dust (.inr ⟨rfl,rfl⟩) cut c iso below_closed below_safe
    op.zero.le lock).right δ pos⟩

end
end Tame.Angle

namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear
variable {J : Camera} {K : Knot} {p t b c i k L l r R : ℝ} {g : ℝ → Strip} {δ : ℝ}
  {M : Strip ≃ₜ Strip} {u : Z}

theorem OrdArc.box_of_cuts {N : Strip ≃ₜ Strip} (h : OrdArc J K p L t R)
    (thin : ∀ v, Thin g (Icc L R) v) (n : PL.Made N)
    (a : LowerBy g (N ∘ Chord.image J K p) (Icc L t))
    (b : LowerBy g (N ∘ Chord.image J K p) (Icc t R))
    (op : OpenHalves (N ∘ Chord.image J K p) L t R)
    (l : LeftCut (N ∘ Chord.image J K p) L t)
    (r : RightCut (N ∘ Chord.image J K p) t R) : View.BoxAt K t := by
  have thin (v) : Thin (N ∘ Chord.image J K p) (Icc L R) v := by
    apply thin_on _ (thin v)
    intro i mi
    rcases le_total i t with u|u
    · exact (a.fixed ⟨mi.1,u⟩).symm
    exact (b.fixed ⟨u,mi.2⟩).symm
  have y : Prepared (Chord.image J K p) L t R := ⟨N,n,thin _,op.independent l r⟩
  obtain ⟨G,g,e⟩ := chart h.core.faithful (h.lt.trans h.tr).le h.live
  exact y.box g (fun _ hi => e _ hi) h.lt h.tr h.short

theorem OrdArc.separate (h : OrdArc J K p L t R) (dust : Graph.CleanPlane J K p)
    (iso : IsolatedAxis J K p L t R) (miss : Missing (StraddleB J K p .plane) L t R) :
    View.BoxAt K t := by
  have o := iso.order h.toTarget
  obtain ⟨M,ap,op,left,right⟩ := h.track.split o (h.misses dust.sparse miss o)
  have thin := h.core.split.thin h.short h.live
  have w := Angle.PreparedView.refl (t := t) thin iso
  exact h.box_of_cuts thin ap left right op
    (w.left h dust (iso.quiet.half h.tr.le) h.track.left op left)
    (w.right h dust iso.quiet h.track.right op right)

end
end Tame.Level
end

/-! ## Intrexagon.OrdinaryMiddle -/
section

/-! # Two ordinary cuts on a target off the special level -/
namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear
variable {J : Camera} {K : Knot} {p t a b c d i j k x y z L l r R : ℝ} {f g : ℝ → Strip} {u : Z}

theorem OrdArc.frame (h : OrdArc J K p L t R)
    (ll : L < l) (lr : l < r) (rr : r < R) :
    PairFrame (Chord.image J K p) L l r R :=
  ⟨ll,lr,rr,h.track.cont,h.track.inj,h.core.split.thin h.short h.live⟩

theorem OrdArc.prepare (h : OrdArc J K p L t R) (dust : Graph.CleanPlane J K p)
    (frame : PairFrame (Chord.image J K p) L l r R)
    (w : WeakMiddle J K p .plane L l r R) :
    PreparedPair J K p L l t r R (Chord.image J K p) := by
  refine ⟨⟨h.toTarget,h.core,dust,frame,?_⟩,fun _ _ => rfl,fun _ _ _ _ _ _ => Filter.EventuallyEq.rfl⟩
  intro i mi j mj lt eq
  have x := frame.pieces.first mi
  have y := frame.pieces.last mj
  have b : Bond J K p j i := ⟨h.live _ y,h.live _ x,eq.symm,lt⟩
  have z := h.off _ x
  have u : OnlyWeak J K p .plane j i := mj.elim ((w i mi).1 j) ((w i mi).2 j)
  exact ⟨b,z,u (fun m => z (m.1.resolve_right (by rintro ⟨⟩))) b,
    Eventually.of_forall fun _ => rfl,Eventually.of_forall fun _ => rfl⟩

theorem Guards.ordinary_weak (g : Guards J K p .plane L a l t d r R)
    (h : OrdArc J K p L t R)
    (other : ∀ i ∈ Ico L l, ∀ j ∈ Ioo l r, d ≤ j → ¬ StraddleF J K p .plane i j) :
    WeakMiddle J K p .plane L l r R := by
  have ll := g.start.trans g.al
  have nl := h.off l ⟨ll,g.lt.le.trans h.tr.le⟩
  have nr := h.off r ⟨h.lt.le.trans g.tr.le,g.endR⟩
  intro j mj
  constructor
  · intro i mi
    rcases lt_or_ge j d with k|k
    · have n := h.off j ⟨ll.trans mj.1.le,mj.2.le.trans g.endR⟩
      intro _ b f
      exact h.core.guard h.toTarget mi.1 mi.2 mj.1 k g.dr b g.b.bond n f (g.b.ordinary nl)
    exact h.only_left mi.1 (mi.2.trans mj.1) (mj.2.le.trans g.endR) (other _ mi _ mj k)
  intro i mi _ b f
  exact h.core.guard h.toTarget g.start (g.al.trans_lt mj.1) mj.2 mi.1 mi.2 g.f.bond b nr
    (g.f.ordinary nr) f

theorem Covered.off_level (g : Covered J K p .plane L l t r R)
    (h : OrdArc J K p L t R) (dust : Graph.CleanPlane J K p) (ll : L < l) (rr : r < R) :
    Movable J K p L l r R := by
  obtain ⟨a,d,u,rd⟩ := g
  have frame := h.frame ll (u.lt.trans u.tr) rr
  have w := u.ordinary_weak h (fun _ _ _ mj k => (mj.2.not_ge (rd.trans k)).elim)
  have cover : Covered J K p .plane L l t r R := ⟨_,_,u,rd⟩
  exact frame.movable (cover.ordinary (h.off _ frame.cuts.1) (h.off _ frame.cuts.2)
    rfl _ (h.prepare dust frame w))

theorem Short.off_level (g : Short J K p .plane L a l t d r R)
    (h : OrdArc J K p L t R) (dust : Graph.CleanPlane J K p) (ll : L < l) (rr : r < R)
    (ne : proj J K p l ≠ proj J K p r) (q : QuietAxis J K p L t R) (finish : FinishEnds) :
    Inward J K p L l t r R := by
  have frame := h.frame ll (g.lt.trans g.tr) rr
  have w := g.toGuards.ordinary_weak h (by
    intro i mi j mj dj
    rcases (g.td.trans dj).eq_or_lt with k|k
    · intro f
      exact q i ⟨mi.1,mi.2.le.trans frame.cuts.1.2⟩ j (frame.pieces.first mj)
        (mi.2.trans mj.1) (.inr f) (f.bond.same.trans (congrArg _ k.symm))
    exact g.noF _ (Ico_subset_Icc_self mi) _ ⟨k,mj.2⟩)
  have s : ShortOrdinary J K p L a l t r R :=
    ⟨h.toTarget,h.core,frame,g.lt,g.tr,g.start,g.al,g.f,g.noF,g.noB,h.bounds,fun _ => ne,
      fun n => ⟨d,⟨g.td,g.gap⟩,g.b.bond,g.b.ordinary n⟩,
      fun _ z => q _ frame.cuts.1 _ ⟨h.lt.le,h.tr.le⟩ g.lt (.inr (z.forward
        (h.off _ ⟨h.lt.le,h.tr.le⟩))) z.1.same⟩
  rcases s.ends (.inl (h.off _ frame.cuts.1)) with z|⟨c,u,z⟩
  · exact (frame.movable (finish z (h.prepare dust frame w))).inward g.lt g.tr
  have a := u.frame frame g.lt
  exact ⟨l,⟨le_rfl,g.lt⟩,c,u.inside,a.movable (finish z (h.prepare dust a (u.weak w)))⟩

end
end Tame.Level
end

/-! ## Intrexagon.OrdinaryAcross -/
section

/-! # The two-straddler case on an ordinary target -/
namespace Tame.Level
open Set Filter Topology Placed Chord Support
noncomputable section

variable {J : Camera} {K : Knot} {p t a b c d i j l r x y z u w s L R : ℝ}
open Stack

theorem OrdArc.inward (h : OrdArc J K p L t R)
    (a : ∀ u < t, ∀ w > t, ∃ l ∈ Ioo (max L u) t, ∃ r ∈ Ioo t (min R w),
      Inward J K p L l t r R) : View.BoxAt K t := by
  apply h.core.split.box h.core.faithful h.lt h.tr h.short h.live
  intro δ pos
  obtain ⟨_,⟨ll,_⟩,_,⟨_,rr⟩,x,⟨lx,xt⟩,y,⟨ty,yr⟩,mov⟩ :=
    a (t-δ) (sub_lt_self _ pos) (t+δ) (lt_add_of_pos_right _ pos)
  obtain ⟨M,ap,b,c⟩ := mov δ pos
  exact ⟨x,⟨(max_lt_iff.mp ll).2.trans_le lx,xt⟩,y,⟨ty,yr.trans_lt (lt_min_iff.mp rr).2⟩,
    M,ap,b,Or.inl c⟩

theorem OrdArc.both (h : OrdArc J K p L t R) (dust : Graph.CleanPlane J K p)
    (rev : Graph.CleanPlane J K.back (-p)) (q : QuietAxis J K p L t R)
    (b : Across t (StraddleB J K p .plane)) (f : Across t (StraddleF J K p .plane)) :
    View.BoxAt K t := by
  apply h.inward
  intro u ut w tw
  obtain ⟨l,ml,r,mr,s⟩ := h.choose q b f ut tw
  have ll := (max_lt_iff.mp ml.1).1
  have rr := (lt_min_iff.mp mr.2).1
  refine ⟨l,ml,r,mr,?_⟩
  rcases s with g|⟨a,d,s,e⟩|⟨a,d,s,e⟩
  · exact (Covered.off_level g h dust ll rr).inward ml.2 mr.1
  · exact s.off_level h dust ll rr (e.resolve_right id) q finish_ends
  apply Inward.reverse
  apply s.off_level h.back rev (sub_lt_sub_left rr _) (sub_lt_sub_left ll _) _ q.back finish_ends
  simpa only [proj,alt,back_ray] using (show proj J K p r ≠ proj J K p l from e.symm)

theorem OrdArc.trim (h : OrdArc J K p L t R) (xt : x < t) (ty : t < y) :
    ∃ l ∈ Ioo (max L x) t, ∃ r ∈ Ioo t (min R y), OrdArc J K p l t r := by
  obtain ⟨i,m,it⟩ := exists_rat_btwn (max_lt h.lt xt)
  obtain ⟨j,tj,n⟩ := exists_rat_btwn (lt_min h.tr ty)
  have li := (max_lt_iff.mp m).1.le
  have jr := (lt_min_iff.mp n).1.le
  have s := Icc_subset_Icc li jr
  exact ⟨_,⟨m,it⟩,_,⟨tj,n⟩,⟨it,tj,jr.trans_lt h.rp,h.pl.trans_le (add_le_add_left li _),
    fun _ a => h.live _ (s a)⟩,h.core,fun _ a => h.off _ (s a),i,j,rfl,rfl⟩

theorem OrdArc.one (h : OrdArc J K p L t R) (dust : Graph.CleanPlane J K p)
    (iso : IsolatedAxis J K p L t R) (miss : ¬ Across t (StraddleB J K p .plane)) :
    View.BoxAt K t := by
  obtain ⟨a,at',b,tb,n⟩ := missing_of_not_across miss
  obtain ⟨l,ml,r,mr,s⟩ := h.trim at' tb
  obtain ⟨ll,al⟩ := max_lt_iff.mp ml.1
  obtain ⟨rr,rb⟩ := lt_min_iff.mp mr.2
  exact s.separate dust (fun _ m => iso _ (Icc_subset_Icc ll.le rr.le m))
    fun _ mi _ mj => n _ ⟨al.trans_le mi.1,mi.2⟩ _ ⟨mj.1,mj.2.trans_lt rb⟩

theorem IsolatedAxis.back (h : IsolatedAxis J K p L t R) :
    IsolatedAxis J K.back (-p) (backwards R) (backwards t) (backwards L) := by
  intro i m e
  rw [proj_backwards,reverse_proj] at e
  have z := h _ (reverse_icc m) e
  rw [← back_back i,z]

theorem OrdArc.isolated (h : OrdArc J K p L t R) (dust : Graph.CleanPlane J K p)
    (rev : Graph.CleanPlane J K.back (-p)) (iso : IsolatedAxis J K p L t R) :
    View.BoxAt K t := by
  by_cases b : Across t (StraddleB J K p .plane)
  case neg => exact h.one dust iso b
  by_cases f : Across t (StraddleF J K p .plane)
  · exact h.both dust rev iso.quiet b f
  apply View.box_back_iff.mp
  apply h.back.one rev iso.back
  intro z
  apply f
  simpa only [back_twice,neg_neg,back_back] using z.back_B

end
end Tame.Level
end

/-! ## Intrexagon.AngularReturn -/
section

/-! # Failure of a two-passage box forces repeated visits on a generic sight line -/
namespace Tame.Angle
open Set Filter Topology Placed Chord Support
noncomputable section

variable {J : Camera} {K : Knot} {p t a b i k y z v w r s L R : ℝ} {D W : Set ℝ} {A : Pt}
  {C : Set Pt}
open Graph

structure Ready (J : Camera) (K : Knot) (t : ℝ) (D : Set ℝ) (C : Set Pt) (p : ℝ) : Prop
    extends Good J K t D C p where
  world : World J K t D C
  core : Level.OrdinaryBase J K p
  dust : CleanPlane J K p
  rev : CleanPlane J K.back (-p)
  fail : ¬ View.BoxAt K t

theorem World.ready (v : World J K t D C) (no : ¬ Minor.HasCertificate K) (fail : ¬ View.BoxAt K t) :
    ∀ᶠ A : C in residual C, ∀ p ∈ D, proj J K t p = A → Ready J K t D C p := by
  filter_upwards [v.geometry,generic_good K t J D C v.toViewing] with A z g p m e
  obtain ⟨w,h,k⟩ := z ⟨p,m⟩ (Subtype.ext e)
  exact ⟨g p m e,v,⟨w,no⟩,h,k,fail⟩

theorem Ready.off (g : Ready J K t D C p) : Level.ordinate J K p t ≠ 0 := by
  rw [Level.ordinate,center g.neg]
  exact mul_ne_zero (inv_ne_zero g.neg.ne) (g.world.aligned.1 p g.mem)

theorem Ready.around (g : Ready J K t D C p) (w : W ∈ 𝓝 t) :
    ∃ L R, Level.OrdArc J K p L t R ∧ Icc L R ⊆ W := by
  have f := faces.mpr g.neg
  have y := (f.near tendsto_const_nhds tendsto_id).2.2.snd_nhds.eventually_ne g.off
  have m := ((f.near tendsto_const_nhds tendsto_id).1.and y).and
    ((eventually_mem_set.mpr w).and (eventually_mem_set.mpr (isOpen_Ioo.mem_nhds g.time)))
  obtain ⟨a,b,⟨at',tb⟩,s⟩ := mem_nhds_iff_exists_Ioo_subset.mp m
  obtain ⟨l,al,lt⟩ := exists_rat_btwn at'
  obtain ⟨r,tr,rb⟩ := exists_rat_btwn tb
  have h := (Icc_subset_Ioo al rb).trans s
  have ll := (h (left_mem_Icc.mpr (lt.trans tr).le)).2.2.1
  have rr := (h (right_mem_Icc.mpr (lt.trans tr).le)).2.2.2
  exact ⟨l,r,⟨⟨lt,tr,rr,by linarith,fun _ i => (h i).1.1⟩,g.core,
    fun _ i => (h i).1.2,l,r,rfl,rfl⟩,fun _ i => (h i).2.1⟩

theorem Ready.recurs (g : Ready J K t D C p) : Recurs J K t (proj J K t p) := by
  by_contra n
  obtain ⟨L,R,w,s⟩ := g.around (not_frequently.mp n)
  apply g.fail
  apply w.isolated g.dust g.rev
  intro i m e
  have y : Central J K t p i := ⟨w.live _ m,e⟩
  have mi : i ∈ Ioo (p-1) p := ⟨by linarith [w.pl,m.1],m.2.trans_lt w.rp⟩
  exact (y.either g.world.faithful g.neg g.time mi).resolve_right (s m)

theorem World.returns (v : World J K t D C) (no : ¬ Minor.HasCertificate K) (fail : ¬ View.BoxAt K t) :
    ∀ᶠ A : C in residual C, Recurs J K t A := by
  filter_upwards [v.ready no fail] with A g
  obtain ⟨p,m,e⟩ := v.cover.onto.symm.subset A.property
  rw [← e]
  exact (g p m e).recurs

end
end Tame.Angle
end

/-! ## Intrexagon.AngularReturns -/
section

/-! # Generic angles with returns on the side of the viewer -/
namespace Tame.Angle
open Set Filter Topology Placed Chord Support
noncomputable section

variable {J : Camera} {K : Knot} {p t a k y z u v w s : ℝ} {I D V : Set ℝ} {A : Pt} {C : Set Pt}
open Graph

theorem Native.dense (n : Native J K t C) (k : IsCompact C) :
    C ⊆ closure (C ∩ {z | Approach J K t z}) := by
  let _ : CompactSpace C := isCompact_iff_compactSpace.mp k
  intro A m
  refine mem_closure_iff.mpr ?_
  intro V o u
  obtain ⟨q,y,z⟩ := (dense_of_mem_residual n).inter_open_nonempty
    ((Subtype.val : C → Pt) ⁻¹' V) (o.preimage continuous_subtype_val) ⟨⟨A,m⟩,u⟩
  exact ⟨q,y,q.property,z⟩

theorem World.select (v : World J K t D C) (n : Native J K t C) (no : ¬ Minor.HasCertificate K)
    (fail : ¬ View.BoxAt K t) :
    ∀ᶠ A : C in residual C, ∀ p ∈ D, proj J K t p = A →
      Ready J K t D C p ∧ Selected J K t D C p ∧ Coverage J K t p D C := by
  filter_upwards [v.ready no fail,n] with A g a p m e
  have w := g p m e
  have s : Selected J K t D C p := ⟨w.toGood,by rwa [e],n.dense v.compact⟩
  exact ⟨w,s,s.cover⟩

/-- The viewing set is nonempty and compact. Over a residual set of its
angles all viewers admit returns of negative depth and full local coverage. -/
theorem same_side_returns (w : View.Window K t I) (h : Bent K t I)
    (no : ¬ Minor.HasCertificate K) (fail : ¬ View.BoxAt K t) :
    ∃ J D C, World J K t D C ∧ Native J K t C ∧
      ∀ᶠ A : C in residual C, ∀ p ∈ D, proj J K t p = A →
        Ready J K t D C p ∧ Selected J K t D C p ∧ Coverage J K t p D C := by
  obtain ⟨_,_,_,_,v⟩ := first_viewers w h
  obtain ⟨_,_,_,g,_⟩ := v.align
  obtain ⟨J,D,C,u,n⟩ := g.switch (g.returns no fail)
  exact ⟨J,D,C,u,n,u.select n no fail⟩

end
end Tame.Angle
end

/-! ## Intrexagon.AngularLens -/
section

/-! # Projective coordinates on an angular graph -/
namespace Tame.Angle
open Set Filter Topology Placed Chord Support
noncomputable section

variable {J : Camera} {K : Knot} {p t a b c i j k x y z u v w r s : ℝ} {D V : Set ℝ}
  {A B T : Pt} {C : Set Pt}
open Graph

def OnCone (J : Camera) (K : Knot) (t : ℝ) (C : Set Pt) (i : ℝ) : Prop :=
  ∀ᶠ u in 𝓝 i, proj J K t u ∈ C

def Fills (J : Camera) (K : Knot) (t p : ℝ) (g : ℝ → ℝ) (V : Set ℝ) :=
  ∀ᶠ x in 𝓝 (proj J K t p).1, Over J K t V (x,g x)

structure Lens (J : Camera) (K : Knot) (t p : ℝ) (D : Set ℝ) (g : ℝ → ℝ) : Prop where
  neg : depth J K t p < 0
  atGraph : (proj J K t p).2 = g (proj J K t p).1
  lip : ∃ M, LipschitzWith M g
  viewers : ∀ V ∈ 𝓝[D] p, Fills J K t p g V
  mates : ∀ i, i = t ∨ SameAngle J K t p i → ∀ V ∈ 𝓝 i, Fills J K t p g V

def SignedSide (J : Camera) (K : Knot) (t p i : ℝ) (g : ℝ → ℝ) (σ : ℝ) :=
  ∀ᶠ u in 𝓝 i, σ * factor J K t p u *
    ((proj J K t u).2 - g (proj J K t u).1) ≤ 0

def LimitTest (J : Camera) (K : Knot) (t p i j : ℝ) (D : Set ℝ) (σ : ℝ) :=
  ∃ m ≥ 0, ∃ S ∈ 𝓝 i, ∃ T ∈ 𝓝 j, ∀ᶠ q in 𝓝[D] p, depth J K t q < 0 ∧
    ∀ x ∈ S, ∀ y ∈ T, front J K q x ∧ front J K q y ∧
      σ * ((proj J K q x).2 - (proj J K q y).2) ≤ m * |(proj J K q x).1 - (proj J K q y).1|

variable {g : ℝ → ℝ} {σ m : ℝ} {S T' : Set ℝ}

theorem GraphAt.cont (h : GraphAt C A a b g) : Continuous g :=
  h.lip.choose_spec.continuous

theorem Lens.cont (h : Lens J K t p D g) : Continuous g := h.lip.choose_spec.continuous

theorem same_look (a : ℝ) (n : b ≠ 0) :
    SameAngle (look J a b) K t p i ↔ SameAngle J K t p i := by
  simp only [SameAngle,proj_look,(undo a n).injective.eq_iff]
  rfl

theorem GraphAt.fills (h : GraphAt C (proj J K t p) a b g)
    (m : ∀ᶠ A in 𝓝[C] (proj J K t p), Over J K t V A) :
    Fills (look J a b) K t p g V := by
  unfold Fills
  rw [proj_look]
  filter_upwards [h.interval _ m] with x ⟨B,⟨u,mu,n,e⟩,f⟩
  exact ⟨u,mu,n,by rw [proj_look,e,f]⟩

theorem GraphAt.lens (h : GraphAt C (proj J K t p) a b g) (c : Coverage J K t p D C) :
    Lens (look J a b) K t p D g := by
  refine ⟨c.neg,?_,h.lip,?_,?_⟩
  · rw [proj_look]
    exact (mem_of_mem_nhdsWithin c.mem h.graph).symm
  · intro V m
    apply h.fills
    have e := (depth_ct J K t).continuousAt.eventually_ne c.neg.ne
    filter_upwards [c.see _ (inter_mem m (mem_nhdsWithin_of_mem_nhds e))] with A ⟨w,⟨u,n⟩,r⟩
      using ⟨w,u,n,r⟩
  intro i v V m
  rw [same_look a h.nz] at v
  exact h.fills (c.angles v m)

theorem GraphAt.on_cone (h : GraphAt C (proj J K t p) a b g)
    (s : SameAngle J K t p i) :
    OnCone J K t C i ↔ ∀ᶠ u in 𝓝 i,
      g (proj (look J a b) K t u).1 = (proj (look J a b) K t u).2 := by
  have c := angle_ct s.1
  have w : Tendsto (proj J K t) (𝓝 i) (𝓝 (proj J K t p)) := s.2 ▸ c
  constructor
  · intro k
    have e : Tendsto (proj J K t) (𝓝 i) (𝓝[C] (proj J K t p)) :=
      tendsto_nhdsWithin_iff.mpr ⟨w,k⟩
    simpa only [proj_look] using e.eventually h.graph
  intro r
  simp only [proj_look] at r
  have l := ((cont_shear a b).continuousAt.tendsto.comp w).fst_nhds
  filter_upwards [l.eventually (h.interval C self_mem_nhdsWithin),r] with x ⟨B,m,e⟩ q
  exact ((undo a h.nz).injective (e.trans (Prod.ext rfl q))) ▸ m

theorem Persistent.test (h : Persistent J K t p i j D m S T') :
    LimitTest J K t p i j D 1 := by
  refine ⟨m,h.nonneg,S,h.left,T',h.right,?_⟩
  filter_upwards [h.keep] with q v
  refine ⟨v.1,?_⟩
  intro x u y z
  obtain ⟨f,g,_,k⟩ := v.2 x u y z
  exact ⟨f,g,by rw [one_mul]; exact k⟩

theorem LimitTest.swap (h : LimitTest J K t p i j D σ) :
    LimitTest J K t p j i D (-σ) := by
  obtain ⟨m,n,S,l,T,r,e⟩ := h
  refine ⟨m,n,T,r,S,l,?_⟩
  filter_upwards [e] with q v
  refine ⟨v.1,?_⟩
  intro y z x u
  obtain ⟨f,g,k⟩ := v.2 x u y z
  exact ⟨g,f,by rw [abs_sub_comm,neg_mul,← mul_neg,neg_sub]; exact k⟩

end
end Tame.Angle
end

/-! ## Intrexagon.AngularSides -/
section

/-! # The two transverse signs forced by a persistent comparison -/
namespace Tame.Angle
open Set Filter Topology Placed Chord Support
noncomputable section

variable {J : Camera} {K : Knot} {p t a c d i j k y u v w r s : ℝ} {D : Set ℝ} {T : Pt}
open Graph
variable {g : ℝ → ℝ} {σ m : ℝ}

theorem signed_match {q : ℝ} (fq : depth J K t q < 0)
    (fu : front J K q u) (fv : front J K q v) (fp : front J K p u)
    (nu : depth J K t u ≠ 0) (nv : depth J K t v ≠ 0)
    (mu : proj J K t q = ((proj J K t u).1,g (proj J K t u).1))
    (mv : proj J K t v = ((proj J K t u).1,g (proj J K t u).1))
    (e : σ * ((proj J K q u).2 - (proj J K q v).2) ≤ m * |(proj J K q u).1 - (proj J K q v).1|) :
    σ * factor J K t p u * ((proj J K t u).2 - g (proj J K t u).1) ≤ 0 := by
  simp only [read fq.ne nu fu, read fq.ne nv fv,mu,mv,sub_self,smul_zero,add_zero,
    Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,Prod.fst_sub,Prod.snd_sub,
    smul_eq_mul,mul_zero,abs_zero,add_sub_cancel_left] at e
  unfold factor at *
  exact nonpos_of_mul_nonpos_right (by
    have s := mul_nonpos_of_nonneg_of_nonpos fp.pos.le e
    linarith only [s]) fu.pos

theorem LimitTest.signs (h : LimitTest J K t p i j D σ) (l : Lens J K t p D g)
    (f : front J K p i) (y : j = t ∨ SameAngle J K t p j) :
    ∀ᶠ k in 𝓝 i, SameAngle J K t p k → SignedSide J K t p k g σ := by
  obtain ⟨m,_,S,mi,T,mj,test⟩ := h
  have w := l.viewers _ test
  have e := l.mates j y T mj
  have r := (f.near tendsto_const_nhds tendsto_id).1
  filter_upwards [eventually_eventually_nhds.mpr (inter_mem mi r)] with k zone a
  have c : Tendsto (proj J K t) (𝓝 k) (𝓝 (proj J K t p)) := a.2 ▸ angle_ct a.1
  filter_upwards [zone,(depth_ct J K t).continuousAt.eventually_ne a.1,
    c.fst_nhds.eventually w,c.fst_nhds.eventually e]
    with u ⟨hu,fu⟩ nu ⟨q,⟨n,tst⟩,_,eq⟩ ⟨v,hv,nv,ev⟩
  obtain ⟨l,r,d⟩ := tst u hu v hv
  exact signed_match n l r fu nu nv eq ev d

end
end Tame.Angle
end

/-! ## Intrexagon.AngularRatio -/
section

/-! # Nondegenerate weights for horizontal matching -/
namespace Tame.Angle
open Set Filter Topology Placed Chord Support
noncomputable section

variable {J : Camera} {K : Knot} {p t a b d i j k x y z u v w r s : ℝ} {V : Set ℝ} {T : Pt}
  {U : Set Pt}
variable {m σ δ : ℝ} {q : ℝ}

theorem weight_pos (na : a ≠ 0) (nb : b ≠ 0) (ne : a ≠ b) :
    0 < (b/a*(1-b/a))*(b⁻¹-a⁻¹)/a := by
  have e : (b/a*(1-b/a))*(b⁻¹-a⁻¹)/a = ((a-b)/a^2)^2 := by
    field_simp
  rw [e]
  exact sq_pos_of_ne_zero (div_ne_zero (sub_ne_zero.mpr ne) (pow_ne_zero 2 na))

def Weights (r M δ a b : ℝ) : Prop :=
  a ≠ 0 ∧ Ratio r M (b/a) ∧ 0 < (b/a*(1-b/a))*δ/a

theorem weights_near (na : a ≠ 0) (nb : b ≠ 0) (ne : a ≠ b) :
    ∀ᶠ z : ℝ × ℝ in 𝓝 (a,b),
      Weights (b/a) (|b/a|+1) (b⁻¹-a⁻¹) z.1 z.2 := by
  have x := continuous_fst.tendsto (a,b)
  have y := continuous_snd.tendsto (a,b)
  have u := y.div x na
  have p := u.const_sub 1
  have w : 1 - b/a ≠ 0 := sub_ne_zero.mpr (fun k => ne
    ((div_eq_one_iff_eq na).mp k.symm).symm)
  have h := ((u.mul p).mul_const (b⁻¹-a⁻¹)).div x na
  filter_upwards [x.eventually_ne na,(u.const_mul (b/a)).eventually
    (lt_mem_nhds (mul_self_pos.mpr (div_ne_zero nb na))),
    (p.const_mul (1-b/a)).eventually (lt_mem_nhds (mul_self_pos.mpr w)),
    u.abs.eventually (gt_mem_nhds (lt_add_one |b/a|)),h.eventually
    (lt_mem_nhds (weight_pos na nb ne))] with z k l r s f using ⟨k,⟨l,r,s⟩,f⟩

theorem factor_cont {X : Type} {l : Filter X} {f g : X → ℝ}
    (h : Tendsto f l (𝓝 p)) (k : Tendsto g l (𝓝 i)) (fi : front J K p i) (t : ℝ) :
    Tendsto (fun x => factor J K t (f x) (g x)) l (𝓝 (factor J K t p i)) :=
  (((depth_ct J K t).tendsto _).comp k).mul (fi.near h k).2.1

theorem ranges (fi : front J K p i) (fj : front J K p j)
    (ni : depth J K t i ≠ 0) (nj : depth J K t j ≠ 0)
    (ne : factor J K t p i ≠ factor J K t p j) :
    ∃ V ∈ 𝓝 p, ∃ S ∈ 𝓝 i, ∃ T ∈ 𝓝 j, ∀ q ∈ V, ∀ u ∈ S, ∀ v ∈ T,
      Weights (factor J K t p j / factor J K t p i)
        (|factor J K t p j / factor J K t p i|+1)
        (reciprocal J K t p j - reciprocal J K t p i)
        (factor J K t q u) (factor J K t q v) := by
  have x := continuous_fst.tendsto (p,i,j)
  have y := continuous_snd.tendsto (p,i,j)
  have z := (factor_cont x y.fst_nhds fi t).prodMk_nhds (factor_cont x y.snd_nhds fj t)
  obtain ⟨V,m,U,l,h⟩ := mem_nhds_prod_iff.mp (z.eventually
    (weights_near (mul_ne_zero ni fi.pos.ne') (mul_ne_zero nj fj.pos.ne') ne))
  obtain ⟨S,a,T,b,k⟩ := mem_nhds_prod_iff.mp l
  exact ⟨V,m,S,a,T,b,fun q d u e v f => h (show (q,u,v) ∈ V ×ˢ U from ⟨d,k ⟨e,f⟩⟩)⟩

open AffineMap

theorem scaled_line (n : a ≠ 0) :
    a*(z - lineMap x y (b/a)) = a*(z-x)-b*(y-x) := by
  rw [lineMap_apply_ring',add_comm _ x,sub_add_eq_sub_sub,mul_sub,
    ← mul_assoc a (b/a),mul_div_cancel₀ _ n]

theorem Weights.compare (h : Weights r m δ a b)
    (d : σ * (a*(z-x)-b*(y-x)) ≤ 0) :
    (b/a)*(1-b/a)*(δ*(σ*z) - lineMap (δ*(σ*x)) (δ*(σ*y)) (b/a)) ≤ 0 := by
  rw [← scaled_line h.1,mul_left_comm σ] at d
  have k := mul_nonpos_of_nonneg_of_nonpos h.2.2.le d
  rw [← mul_assoc,div_mul_cancel₀ _ h.1,mul_assoc] at k
  have e : δ*(σ*lineMap x y (b/a)) = lineMap (δ*(σ*x)) (δ*(σ*y)) (b/a) :=
    ((LinearMap.mul ℝ ℝ δ).comp (LinearMap.mul ℝ ℝ σ)).toAffineMap.apply_lineMap x y _
  rw [mul_sub σ,mul_sub δ,e] at k
  exact k

end
end Tame.Angle
end

/-! ## Intrexagon.AngularTraverse -/
section

/-! # Traversing the cone with one variable mark -/
namespace Tame.Angle
open Set Filter Topology Placed Chord Support
noncomputable section

variable {J : Camera} {K : Knot} {p t a b c d i j k x y z u v w r s : ℝ} {I F : Set ℝ}
variable {m σ : ℝ} {q : ℝ} {g : ℝ → ℝ}

theorem horizontal_intermediate (c : IsPreconnected I)
    {f : ℝ → ℝ} (u : ContinuousOn f I)
    (s : f '' I ∈ 𝓝 d) (m : ℝ) :
    ∀ᶠ w : ℝ × ℝ in 𝓝 (d,d), ∀ F : ℝ → ℝ, ContinuousOn F I →
      (∀ i ∈ I, |F i| < m) → ∃ i ∈ I, f i = w.1 + F i*(w.2-w.1) := by
  obtain ⟨⟨_,xd,i,mi,rfl⟩,_,dy,j,mj,rfl⟩ := Level.straddle_of_nhds s
  have p := continuous_fst.tendsto (d,d)
  have z := ((continuous_snd.tendsto (d,d)).sub p).abs.const_mul m
  have z' : Tendsto (fun w : ℝ × ℝ => m * |w.2-w.1|) (𝓝 (d,d)) (𝓝 0) := by simpa using z
  filter_upwards [(p.sub z').eventually (lt_mem_nhds (by simpa using xd)),
    (p.add z').eventually (gt_mem_nhds (by simpa using dy))] with w lower upper F q bd
  change f i < w.1 - m * |w.2-w.1| at lower
  change w.1 + m * |w.2-w.1| < f j at upper
  have bnd (k) (a : k ∈ I) : |F k * (w.2-w.1)| ≤ m * |w.2-w.1| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (bd k a).le (abs_nonneg _)
  exact c.intermediate_value₂ mi mj u (continuousOn_const.add (q.mul continuousOn_const))
    (lower.le.trans (by rw [sub_eq_add_neg]; exact add_le_add le_rfl (abs_le.mp (bnd _ mi)).1))
    ((add_le_add le_rfl (abs_le.mp (bnd _ mj)).2).trans upper.le)

theorem matched_test (n : depth J K t q < 0) (fu : front J K q u) (fv : front J K q v)
    (du : depth J K t u ≠ 0) (dv : depth J K t v ≠ 0)
    (hq : proj J K t q = (x,g x)) (hu : proj J K t u = (z,g z))
    (hv : proj J K t v = (y,g y))
    (eq : z = x + factor J K t q v / factor J K t q u * (y-x))
    (e : σ * ((proj J K q u).2 - (proj J K q v).2) ≤ m * |(proj J K q u).1 - (proj J K q v).1|) :
    σ * (factor J K t q u*(g z-g x) - factor J K t q v*(g y-g x)) ≤ 0 := by
  have a : factor J K t q u * (z-x) = factor J K t q v*(y-x) := by
    rw [eq,add_sub_cancel_left,← mul_assoc,mul_div_cancel₀ _ (show factor J K t q u ≠ 0 from mul_ne_zero du fu.pos.ne')]
  simpa only [read n.ne du fu,read n.ne dv fv,hq,hu,hv,Prod.fst_add,Prod.snd_add,
    Prod.smul_fst,Prod.smul_snd,Prod.fst_sub,Prod.snd_sub,smul_eq_mul,
    add_sub_add_left_eq_sub,a,sub_self,abs_zero,mul_zero] using e

end
end Tame.Angle
end

/-! ## Intrexagon.AngularInterpolation -/
section

/-! # The weak comparison gives a local convexity test -/
namespace Tame.Angle
open Set Filter Topology Placed Chord Support
noncomputable section

variable {J : Camera} {K : Knot} {p t a b c d i j k x y z u v w r s : ℝ} {D F V W : Set ℝ}
  {A B T : Pt} {U : Set Pt}

variable {σ M : ℝ} {g : ℝ → ℝ}

def ConvexNear (g : ℝ → ℝ) (x : ℝ) :=
  ∃ l r, x ∈ Ioo l r ∧ ConvexOn ℝ (Ioo l r) g

open AffineMap

theorem Lens.convex (l : Lens J K t p D g) (h : LimitTest J K t p i j D σ)
    (si : SameAngle J K t p i) (sj : SameAngle J K t p j)
    (fi : front J K p i) (fj : front J K p j) (ne : factor J K t p i ≠ factor J K t p j)
    (on : ∀ᶠ u in 𝓝 i, g (proj J K t u).1 = (proj J K t u).2) :
    ConvexNear (fun x => (reciprocal J K t p j - reciprocal J K t p i)*(σ*g x))
      (proj J K t p).1 := by
  let r := factor J K t p j / factor J K t p i
  let M := |r| + 1
  obtain ⟨V,mv,U,mu,W,mw,good⟩ := ranges fi fj si.1 sj.1 ne
  obtain ⟨m,_,S,ms,T,mt,e⟩ := h
  have v := l.viewers _ (inter_mem (mem_nhdsWithin_of_mem_nhds mv) e)
  have y := l.mates j (Or.inr sj) _ (inter_mem mw mt)
  obtain ⟨a,b,mi,k⟩ := mem_nhds_iff_exists_Ioo_subset.mp (inter_mem (inter_mem mu ms)
    (inter_mem on ((depth_ct J K t).continuousAt.eventually_ne si.1)))
  have z := l.mates i (Or.inr si) _ (isOpen_Ioo.mem_nhds mi)
  let f := fun u => (proj J K t u).1
  have c : ContinuousOn f (Ioo a b) :=
    fun _ m => (angle_ct (k m).2.2).fst.continuousWithinAt
  have cover : f '' (Ioo a b) ∈ 𝓝 (proj J K t p).1 := by
    filter_upwards [z] with x ⟨u,eu,_,d⟩ using ⟨u,eu,congrArg Prod.fst d⟩
  have pair := horizontal_intermediate isPreconnected_Ioo c cover M
  rw [nhds_prod_eq] at pair
  obtain ⟨H,hH,joint⟩ := eventually_prod_self_iff'.mp pair
  obtain ⟨L,R,mem,take⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (inter_mem hH (inter_mem v y))
  refine ⟨L,R,mem,Tested.convex (r := r) (M := M) ?_
    ((l.cont.const_mul σ).const_mul _) (convex_Ioo _ _)⟩
  intro x hx y hy
  have cross := joint x (take hx).1 y (take hy).1
  obtain ⟨q,⟨mq,hq,tests⟩,_,eq⟩ := (take hx).2.1
  obtain ⟨v,⟨mv,vt⟩,nv,ev⟩ := (take hy).2.2
  let F := fun u => factor J K t q v / factor J K t q u
  have ft (u) (a' : u ∈ Ioo a b) := tests u (k a').1.2 v vt
  have g' (u) (a' : u ∈ Ioo a b) := good q mq u (k a').1.1 v mv
  have cf : ContinuousOn F (Ioo a b) :=
    fun u m => (show ContinuousAt F u from tendsto_const_nhds.div (factor_cont tendsto_const_nhds tendsto_id
      (ft u m).1 t) (g' u m).1).continuousWithinAt
  obtain ⟨u,m',hu⟩ := cross F cf (fun u z => (g' u z).2.1.bound)
  obtain ⟨fu,fv,d⟩ := ft u m'
  have e' : proj J K t u = (f u,g (f u)) := Prod.ext rfl (k m').2.1.symm
  have k' := matched_test hq fu fv (k m').2.2 nv eq e' ev hu d
  refine ⟨F u,(g' u m').2.1,?_⟩
  rw [show lineMap x y (F u) = f u by rw [lineMap_apply_ring',add_comm,← hu]]
  exact (g' u m').compare k'

end
end Tame.Angle
end

/-! ## Intrexagon.AngularOrder -/
section

/-! # A weak comparison touching the cone determines the convex orientation

The signed side with coefficient 1 is the lower side in the comparison
frame. If that mark has the larger reciprocal, the reflected graph is
convex and the designation of the two sides is reversed.
-/
namespace Tame.Angle
open Set Filter Topology Placed Chord Support
noncomputable section

variable {J : Camera} {K : Knot} {p t a b c d i j k x y z u v w r s : ℝ} {D V : Set ℝ} {T : Pt}
  {C U : Set Pt}
open Graph
variable {g : ℝ → ℝ} {m : ℝ} {S T' : Set ℝ}

def Ordered (J : Camera) (K : Knot) (t p i j : ℝ) (g : ℝ → ℝ) :=
  (reciprocal J K t p i < reciprocal J K t p j ∧ ConvexNear g (proj J K t p).1) ∨
  (reciprocal J K t p j < reciprocal J K t p i ∧ ConvexNear (-g) (proj J K t p).1)

theorem ConvexNear.cancel (n : 0 < a) (h : ConvexNear (fun x => a*g x) p) :
    ConvexNear g p := by
  obtain ⟨l,r,m,c⟩ := h
  refine ⟨l,r,m,?_⟩
  simpa only [smul_eq_mul,inv_mul_cancel_left₀ n.ne'] using c.smul (inv_nonneg.mpr n.le)

theorem Lens.order (l : Lens J K t p D g) (h : LimitTest J K t p i j D 1)
    (si : SameAngle J K t p i) (sj : SameAngle J K t p j)
    (fi : front J K p i) (fj : front J K p j) (lt : alt J K p i < alt J K p j)
    (on : (∀ᶠ u in 𝓝 i, g (proj J K t u).1 = (proj J K t u).2) ∨
      (∀ᶠ u in 𝓝 j, g (proj J K t u).1 = (proj J K t u).2)) :
    Ordered J K t p i j g := by
  have ne := (factor_lt l.neg fi fj lt).ne'
  have q : ConvexNear (fun x => (reciprocal J K t p j - reciprocal J K t p i)*g x)
      (proj J K t p).1 := by
    rcases on with u|u
    · simpa only [one_mul] using l.convex h si sj fi fj ne u
    simpa only [neg_one_mul,mul_neg,← neg_mul,neg_sub] using
      l.convex h.swap sj si fj fi ne.symm u
  have e : reciprocal J K t p i ≠ reciprocal J K t p j := inv_injective.ne ne
  rcases e.lt_or_gt with d|d
  · exact Or.inl ⟨d,q.cancel (sub_pos.mpr d)⟩
  refine Or.inr ⟨d,ConvexNear.cancel (sub_pos.mpr d) ?_⟩
  simpa only [Pi.neg_apply,mul_neg,← neg_mul,neg_sub] using q

theorem Persistent.sides (h : Persistent (look J a b) K t p i j D m S T')
    (l : GraphAt C (proj J K t p) a b g) (c : Coverage J K t p D C)
    (si : SameAngle J K t p i) (sj : SameAngle J K t p j) (d : Level.Bond J K p i j) :
    SignedSide (look J a b) K t p i g 1 ∧ SignedSide (look J a b) K t p j g (-1) ∧
    (OnCone J K t C i ∨ OnCone J K t C j → Ordered (look J a b) K t p i j g) := by
  have u := (same_look a l.nz).mpr si
  have v := (same_look a l.nz).mpr sj
  have k := l.lens c
  exact ⟨(h.test.signs k d.low (Or.inr v)).self_of_nhds u,
    (h.test.swap.signs k d.high (Or.inr u)).self_of_nhds v,
    fun on => k.order h.test u v d.low d.high d.lt
      (on.imp (l.on_cone si).mp (l.on_cone sj).mp)⟩

/-- Lemma on angular order. In the convex orientation the smaller
reciprocal has the lower sign. The graph and frame are outputs. -/
theorem weak_order (s : Selected J K t D C p)
    (si : SameAngle J K t p i) (sj : SameAngle J K t p j)
    (d : Level.Bond J K p i j) (w : ¬ OrdinaryFull J K p i j)
    (on : OnCone J K t C i ∨ OnCone J K t C j) :
    ∃ (a b : ℚ) (m : ℝ) (S T : Set ℝ) (g : ℝ → ℝ),
      Persistent (look J a b) K t p i j D m S T ∧ GraphAt C (proj J K t p) a b g ∧
      SignedSide (look J a b) K t p i g 1 ∧ SignedSide (look J a b) K t p j g (-1) ∧
      Ordered (look J a b) K t p i j g := by
  obtain ⟨a,b,m,U,V,n,h⟩ := persistent s.regular s.neg d w
  obtain ⟨g,l⟩ := h.graph n s.cover (Or.inr si) (Or.inr sj) (s.broad a b n)
  obtain ⟨x,y,z⟩ := h.sides l s.cover si sj d
  exact ⟨a,b,m,U,V,g,h,l,x,y,z on⟩

end
end Tame.Angle
end

/-! ## Intrexagon.AngularStrict -/
section

/-! # Graph patches have no linear subinterval -/
namespace Tame.Angle
open Set Filter Topology Placed Chord Support
noncomputable section

variable {J : Camera} {p t a b c d j k x y z u v w r s L : ℝ} {I V : Set ℝ} {A B : Pt}
  {C H U : Set Pt}
open Graph
variable {g : ℝ → ℝ} {σ m : ℝ}

def Nonlinear (g : ℝ → ℝ) (I : Set ℝ) :=
  ∀ x ∈ I, ∀ y ∈ I, x < y → ∀ m c : ℝ, ∃ z ∈ Ioo x y, g z ≠ m*z+c

theorem Spans.off_line (s : Spans J H) (f : Faithful J) (a : ℝ)
    (nb : b ≠ 0) (m c : ℝ) :
    ∃ B ∈ H, (shear a b B).2 ≠ m*(shear a b B).1+c := by
  have o : -m ≠ 0 ∨ b⁻¹+m*(a/b) ≠ 0 := by
    by_cases k : m = 0
    · exact Or.inr (by simpa [k] using inv_ne_zero nb)
    exact Or.inl (neg_ne_zero.mpr k)
  obtain ⟨B,h,u⟩ := s.avoid f o c
  refine ⟨B,h,fun z => u ?_⟩
  simp only [shear] at z
  linear_combination z

theorem GraphAt.patch (h : GraphAt C A a b g) (u : A ∈ C)
    (r : Rich J C) (f : Faithful J) :
    ∃ I ∈ 𝓝 (shear a b A).1, Nonlinear g I ∧
      ∀ x ∈ I, (x,g x) ∈ shear a b '' C := by
  obtain ⟨V,o,m,s⟩ := mem_nhdsWithin.mp h.graph
  obtain ⟨l,u',w,q⟩ := mem_nhds_iff_exists_Ioo_subset.mp (h.interval _ (inter_mem_nhdsWithin C (o.mem_nhds m)))
  let I := Ioo l u'
  have t : I ∈ 𝓝 (shear a b A).1 := isOpen_Ioo.mem_nhds w
  refine ⟨I,t,?_,fun x b => image_mono inter_subset_left (q b)⟩
  intro x e y d xy M c
  let U := V ∩ (fun B => (shear a b B).1) ⁻¹' Ioo x y
  have ou : IsOpen U := o.inter (isOpen_Ioo.preimage (continuous_fst.comp (cont_shear a b)))
  have eu : (U ∩ C).Nonempty := by
    obtain ⟨z,hz,h⟩ := exists_between xy
    have inz : z ∈ I := by
      exact ⟨e.1.trans hz,h.trans d.2⟩
    obtain ⟨B,⟨k,l⟩,q⟩ := q inz
    exact ⟨B,⟨l,by change (shear a b B).1 ∈ Ioo x y; rw [q]; exact ⟨hz,h⟩⟩,k⟩
  obtain ⟨H,j,_,p⟩ := r U ou eu
  obtain ⟨B,l,k⟩ := p.off_line f a h.nz M c
  obtain ⟨⟨v,n⟩,q⟩ := j l
  exact ⟨_,n,by rw [show g (shear a b B).1 = (shear a b B).2 from s ⟨v,q⟩]; exact k⟩

theorem Nonlinear.smul (h : Nonlinear g I) (n : σ ≠ 0) :
    Nonlinear (fun x => σ*g x) I := by
  intro x e y d a m c
  obtain ⟨z,u,s⟩ := h x e y d a (m/σ) (c/σ)
  refine ⟨z,u,fun k => s ?_⟩
  field_simp
  linarith only [k]

theorem Nonlinear.strict (h : Nonlinear g I) (v : ConvexOn ℝ I g) :
    StrictConvexOn ℝ I g := by
  apply strictConvexOn_of_slope_strict_mono_adjacent v.1
  intro x y z u w xy yz
  have r := v.slope_mono_adjacent u w xy yz
  apply r.lt_of_ne
  intro e
  have p := v.1.ordConnected.out u w (show y ∈ Icc x z from ⟨xy.le,yz.le⟩)
  let m := (g y - g x)/(y-x)
  obtain ⟨a,⟨l,k⟩,off⟩ := h x u y p xy m (g y-m*y)
  have b := v.1.ordConnected.out u p (show a ∈ Icc x y from ⟨l.le,k.le⟩)
  have d := v.secant_mono p u b xy.ne k.ne l.le
  rw [← neg_div_neg_eq (g x-g y),neg_sub,neg_sub] at d
  have d' := v.slope_mono_adjacent b w k yz
  rw [← e,← neg_div_neg_eq (g y-g a),neg_sub,neg_sub] at d'
  have eq := le_antisymm d' d
  have f := (div_eq_iff (sub_ne_zero.mpr k.ne)).mp eq
  exact off (by unfold m; linarith only [f])

end
end Tame.Angle
end

/-! ## Intrexagon.AngularDensity -/
section

/-! # Approximation in every angular image at almost every abscissa

Apply the density theorem to a countable family of images of closed
time intervals. This dispenses with a measurable selection of the depth.
-/
namespace Tame.Angle
open Set Filter Topology Placed Chord Support
noncomputable section

variable {J : Camera} {K : Knot} {p t a b c d i j k x y z u v w r s : ℝ} {I V : Set ℝ}
  {U : Set Pt}
open MeasureTheory Metric Graph
variable {g : ℝ → ℝ}

def Zoom (I : Set ℝ) (x : ℝ) :=
  ∀ d : ℝ, ∀ V ∈ 𝓝 d, ∀ᶠ e in 𝓝[>] (0:ℝ), ∃ z ∈ V, x + e*z ∈ I

theorem zoom (I : Set ℝ) (m : MeasurableSet I) :
    ∀ᵐ x, x ∈ I → Zoom I x := by
  rw [← ae_restrict_iff' m]
  have k : ∀ᵐ x ∂volume.restrict I, ∀ n : ℕ, ∀ w δ : ℝ → ℝ, Tendsto δ (𝓝[>] 0) (𝓝[>] 0) →
      (∀ᶠ j in 𝓝[>] (0:ℝ), x ∈ closedBall (w j) ((n:ℝ)*δ j)) →
        (∀ᶠ j in 𝓝[>] (0:ℝ), (I ∩ closedBall (w j) (δ j)).Nonempty) := by
    refine ae_all_iff.mpr fun n => ?_
    filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_measure_inter_div.{0,0}
      volume I (n:ℝ)] with x h w δ p v
    filter_upwards [(h w δ p v).eventually_ne one_ne_zero] with j u
    exact nonempty_of_measure_ne_zero fun f => u (by rw [f,ENNReal.zero_div])
  filter_upwards [k] with x b d V h
  obtain ⟨r,pr,s⟩ := nhds_basis_closedBall.mem_iff.mp h
  obtain ⟨n,en⟩ := exists_nat_gt (|d|/r)
  have e := (div_lt_iff₀ pr).mp en
  have l : Tendsto (fun j => j*r) (𝓝[>] (0:ℝ)) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨by simpa using (tendsto_id.mono_left
      (nhdsWithin_le_nhds (a := (0:ℝ)) (s := Ioi 0))).mul_const r,?_⟩
    filter_upwards [self_mem_nhdsWithin] with j hj using mul_pos hj pr
  have u : ∀ᶠ j in 𝓝[>] (0:ℝ), x ∈ closedBall (x+j*d) ((n:ℝ)*(j*r)) := by
    filter_upwards [self_mem_nhdsWithin] with j p
    change 0 < j at p
    rw [mem_closedBall,Real.dist_eq,abs_sub_comm,add_sub_cancel_left,abs_mul,abs_of_pos p]
    linarith only [mul_lt_mul_of_pos_left e p]
  filter_upwards [self_mem_nhdsWithin,b n _ _ l u] with j p ⟨y,my,a⟩
  change 0 < j at p
  refine ⟨(y-x)/j,s ?_,by rwa [mul_div_cancel₀ _ p.ne',add_sub_cancel]⟩
  rw [mem_closedBall,Real.dist_eq,div_sub' p.ne',abs_div,abs_of_pos p,div_le_iff₀ p]
  rw [mem_closedBall,Real.dist_eq] at a
  rwa [← sub_add_eq_sub_sub, mul_comm r j]

def Footprint (J : Camera) (K : Knot) (t : ℝ) (g : ℝ → ℝ) (V : Set ℝ) :=
  {x | ∃ u ∈ V, proj J K t u = (x,g x)}

theorem footprint_compact (h : Continuous g) (c : IsCompact I)
    (n : ∀ u ∈ I, depth J K t u ≠ 0) : IsCompact (Footprint J K t g I) := by
  have e : Footprint J K t g I = Prod.fst ''
      ((proj J K t '' I) ∩ {z : Pt | z.2 = g z.1}) := by
    ext x
    constructor
    · rintro ⟨i,m,v⟩
      exact ⟨(x,g x),⟨⟨i,m,v⟩,rfl⟩,rfl⟩
    rintro ⟨⟨x,y⟩,⟨⟨u,m,e⟩,q⟩,rfl⟩
    exact ⟨u,m,e.trans (Prod.ext rfl q)⟩
  rw [e]
  exact ((c.image_of_continuousOn (show ContinuousOn (proj J K t) I from
    fun _ m => (angle_ct (n _ m)).continuousWithinAt)).inter_right
    (isClosed_eq continuous_snd (h.comp continuous_fst))).image continuous_fst

structure Refined (J : Camera) (K : Knot) (t : ℝ) (g : ℝ → ℝ) (x : ℝ) : Prop where
  diff : DifferentiableAt ℝ g x
  lift : ∀ i, depth J K t i ≠ 0 → proj J K t i = (x,g x) →
    ∀ V ∈ 𝓝 i, Zoom (Footprint J K t g V) x

theorem refined_dense (J : Camera) (K : Knot) (t : ℝ) {M}
    (h : LipschitzWith M g) : Dense {x | Refined J K t g x} := by
  have a : ∀ᵐ x : ℝ, ∀ b : BoxCode, (∀ i ∈ Graph.times b, depth J K t i ≠ 0) →
      x ∈ Footprint J K t g (Graph.times b) → Zoom (Footprint J K t g (Graph.times b)) x := by
    refine ae_all_iff.mpr fun b => ?_
    by_cases n : ∀ i ∈ Graph.times b, depth J K t i ≠ 0
    · filter_upwards [zoom _ (footprint_compact h.continuous
        (show IsCompact (Graph.times b) from isCompact_Icc) n).measurableSet] with x u _ using u
    exact Eventually.of_forall fun _ m => (n m).elim
  apply Measure.dense_of_ae (μ := volume)
  filter_upwards [a,h.ae_differentiableAt_real] with x v d
  refine ⟨d,?_⟩
  intro i ni ei V m
  obtain ⟨b,u,s⟩ := inner_box (inter_mem m ((depth_ct J K t).continuousAt.eventually_ne ni))
  have l := s.trans interior_subset
  have f := v b (fun _ z => (l z).2) ⟨i,mem_of_mem_nhds u,ei⟩
  intro r U mu
  filter_upwards [f r U mu] with t ⟨y,my,j,mj,eq⟩ using ⟨y,my,j,(l mj).1,eq⟩

end
end Tame.Angle
end

/-! ## Intrexagon.AngularMatch -/
section

/-! # Matching the central mark to first order -/
namespace Tame.Angle
open Set Filter Topology Placed Chord Support
noncomputable section

variable {J : Camera} {K : Knot} {p t a b c d i j k x y z u v w r s R : ℝ} {V W : Set ℝ}
  {A : Pt} {H U : Set Pt}
variable {g : ℝ → ℝ} {τ σ m : ℝ}

def Approaching (J : Camera) (K : Knot) (t : ℝ) (A : Pt) (τ : ℝ) :=
  ∃ᶠ s in 𝓝 t, depth J K t s ≠ 0 ∧ depth J K t s = τ * |depth J K t s| ∧ proj J K t s = A

theorem Approach.negative (h : Approach J K t A) : Approaching J K t A (-1) :=
  h.mono fun i e => ⟨e.1.ne,by rw [abs_of_neg e.1,neg_one_mul,neg_neg],e.2⟩

theorem approach_positive (h : ∃ᶠ s in 𝓝 t, 0 < depth J K t s ∧ proj J K t s = A) :
    Approaching J K t A 1 :=
  h.mono fun i e => ⟨e.1.ne',by rw [abs_of_pos e.1,one_mul],e.2⟩

theorem Refined.matching (h : Refined J K t g x)
    (n : depth J K t i ≠ 0) (e : proj J K t i = (x,g x))
    (q : depth J K t p < 0) (a : Approaching J K t A τ) (d : ℝ) :
    ∃ᶠ w : ℝ × ℝ × ℝ in 𝓝 (t,i,d), depth J K t w.1 ≠ 0 ∧
      factor J K t p w.1 = τ * |factor J K t p w.1| ∧ proj J K t w.1 = A ∧
      proj J K t w.2.1 = (x + |factor J K t p w.1| *w.2.2, g (x + |factor J K t p w.1| *w.2.2)) := by
  rw [frequently_iff]
  intro U m
  obtain ⟨S,ms,R,mr,v⟩ := mem_nhds_prod_iff.mp m
  obtain ⟨V,mv,W,mw,y⟩ := mem_nhds_prod_iff.mp mr
  obtain ⟨H,mh,c⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (h.lift i n e V mv d W mw)
  have ft := faces.mpr q
  have l : Tendsto (fun s => |factor J K t p s|) (𝓝 t) (𝓝 0) := by
    simpa only [id,factor,depth_self,zero_mul,abs_zero] using
      (factor_cont tendsto_const_nhds tendsto_id ft t).abs
  obtain ⟨s,⟨ns,es,ks⟩,u,f,r⟩ := (a.and_eventually (inter_mem ms
    (inter_mem (ft.near tendsto_const_nhds tendsto_id).1 (l.eventually (eventually_mem_set.mpr mh))))).exists
  change front J K p s at f
  have nz : factor J K t p s ≠ 0 := mul_ne_zero ns f.pos.ne'
  obtain ⟨z,w,j,jv,ej⟩ := c (show |factor J K t p s| ∈ H ∩ Ioi 0 from ⟨r,abs_pos.mpr nz⟩)
  have fs : factor J K t p s = τ*|factor J K t p s| := by
    rw [factor,abs_mul,abs_of_pos f.pos,← mul_assoc,← es]
  exact ⟨(s,j,z),v ⟨u,y ⟨jv,w⟩⟩,ns,fs,ks,ej⟩

theorem rescale (z : ℝ) (l : a ≠ 0) (f : a = τ * |a|)
    (e : σ*(a*(A.2-g x)-b*(g (x+|a| *z)-g x)) ≤ m*|a*(A.1-x)-b*((x+|a| *z)-x)|) :
    σ*(τ*(A.2-g x) - b*z*dslope g x (x+|a| *z)) ≤ m*|τ*(A.1-x)-b*z| := by
  have h := sub_smul_dslope g x (x+|a| *z)
  rw [smul_eq_mul,add_sub_cancel_left] at h
  have k : |a*(A.1-x)-b*((x+|a| *z)-x)| = |a| * |τ*(A.1-x)-b*z| := by
    rw [← abs_abs a,← abs_mul,abs_abs]
    congr 1
    linear_combination (A.1-x)*f
  rw [k,← h] at e
  apply le_of_mul_le_mul_left _ (abs_pos.mpr l)
  linarith only [e,congrArg (fun c => σ*c*(A.2-g x)) f]

end
end Tame.Angle
end

/-! ## Intrexagon.AngularTangent -/
section

/-! # The limiting angular inequality at a central comparison -/
namespace Tame.Angle
open Set Filter Topology Placed Chord Support
noncomputable section

variable {J : Camera} {K : Knot} {p t a b c d i k x y z u v w r s : ℝ} {V W : Set ℝ} {A T : Pt}
variable {g : ℝ → ℝ} {τ σ m : ℝ}

def InBoxes (J : Camera) (K : Knot) (p : ℝ) (σ m : ℝ) (S T : Set ℝ) :=
  ∀ x ∈ S, ∀ y ∈ T, front J K p x ∧ front J K p y ∧
    σ * ((proj J K p x).2 - (proj J K p y).2) ≤ m * |(proj J K p x).1 - (proj J K p y).1|

theorem InBoxes.scale (h : InBoxes J K p σ m V W)
    (q : depth J K t p < 0) (e : proj J K t p = (x,g x))
    (u : s ∈ V) (v : i ∈ W) (ns : depth J K t s ≠ 0) (ni : depth J K t i ≠ 0)
    (f : factor J K t p s = τ * |factor J K t p s|) (a : proj J K t s = A)
    (b : proj J K t i = (x+|factor J K t p s| *z, g (x+|factor J K t p s| *z))) :
    σ*(τ*(A.2-g x) - factor J K t p i*z*dslope g x (x+|factor J K t p s| *z)) ≤
      m*|τ*(A.1-x)-factor J K t p i*z| := by
  obtain ⟨fs,fi,k⟩ := h s u i v
  apply rescale z (show factor J K t p s ≠ 0 from mul_ne_zero ns fs.pos.ne') f
  simpa only [read q.ne ns fs,read q.ne ni fi,e,a,b,Prod.fst_add,Prod.snd_add,
    Prod.smul_fst,Prod.smul_snd,Prod.fst_sub,Prod.snd_sub,smul_eq_mul,
    add_sub_add_left_eq_sub] using k

theorem Refined.bound (h : Refined J K t g x)
    (q : depth J K t p < 0) (e : proj J K t p = (x,g x))
    (n : depth J K t i ≠ 0) (f : proj J K t i = (x,g x))
    (u : V ∈ 𝓝 t) (v : W ∈ 𝓝 i) (c : InBoxes J K p σ m V W)
    (a : Approaching J K t A τ) (d : ℝ) :
    σ*(τ*(A.2-g x) - factor J K t p i*d*deriv g x) ≤ m*|τ*(A.1-x)-factor J K t p i*d| := by
  have ft := faces.mpr q
  have fi := (c _ (mem_of_mem_nhds u) _ (mem_of_mem_nhds v)).2.1
  have s := continuous_fst.tendsto (t,i,d)
  have y := continuous_snd.tendsto (t,i,d)
  have k := y.fst_nhds
  have z := y.snd_nhds
  have l : Tendsto (fun w : ℝ × ℝ × ℝ => |factor J K t p w.1|) (𝓝 (t,i,d)) (𝓝 0) := by
    simpa only [factor,depth_self,zero_mul,abs_zero] using
      (factor_cont tendsto_const_nhds s ft t).abs
  have o := (factor_cont tendsto_const_nhds k fi t).mul z
  have b : Tendsto (fun w : ℝ × ℝ × ℝ => x + |factor J K t p w.1| * w.2.2)
      (𝓝 (t,i,d)) (𝓝 x) := by simpa only [zero_mul,add_zero] using (l.mul z).const_add x
  have r := ((continuousAt_dslope_same.mpr h.diff).tendsto.comp b)
  rw [dslope_same] at r
  refine le_of_tendsto_of_tendsto_of_frequently
    (((o.mul r).const_sub (τ*(A.2-g x))).const_mul σ)
    ((o.const_sub (τ*(A.1-x))).abs.const_mul m) ?_
  have g := (s.eventually (eventually_mem_set.mpr u)).and
    ((k.eventually (eventually_mem_set.mpr v)).and
      (k.eventually ((depth_ct J K t).continuousAt.eventually_ne n)))
  exact ((h.matching n f q a d).and_eventually g).mono fun w z =>
    c.scale q e z.2.1 z.2.2.1 z.1.1 z.2.2.2 z.1.2.1 z.1.2.2.1 z.1.2.2.2

theorem Refined.tangent (h : Refined J K t g x)
    (q : depth J K t p < 0) (e : proj J K t p = (x,g x))
    (n : depth J K t i ≠ 0) (f : proj J K t i = (x,g x))
    (u : V ∈ 𝓝 t) (v : W ∈ 𝓝 i) (c : InBoxes J K p σ m V W)
    (a : Approaching J K t A τ) :
    σ*τ*(A.2-g x - deriv g x*(A.1-x)) ≤ 0 := by
  have fi := (c _ (mem_of_mem_nhds u) _ (mem_of_mem_nhds v)).2.1
  have l : factor J K t p i ≠ 0 := mul_ne_zero n fi.pos.ne'
  have b := h.bound q e n f u v c a (τ*(A.1-x)/factor J K t p i)
  rw [mul_div_cancel₀ _ l,sub_self,abs_zero,mul_zero] at b
  linarith only [b]

end
end Tame.Angle
end

/-! ## Intrexagon.AngularEnvelope -/
section

/-! # Tangent supports on a dense set determine a strictly convex graph -/
namespace Tame.Angle
open Set Filter Topology Placed Chord Support
noncomputable section

variable {J : Camera} {K : Knot} {p t a b c d i j k x y z u v w r : ℝ} {I D : Set ℝ}
  {A B T : Pt} {C : Set Pt}
open Graph
variable {g : ℝ → ℝ} {τ σ m : ℝ}

theorem convex_dense (c : Continuous g) (v : Convex ℝ I) (d : Dense D)
    (h : ∀ x ∈ D, x ∈ I → ∃ m : ℝ, ∀ y ∈ I, g x + m*(y-x) ≤ g y) :
    ConvexOn ℝ I g := by
  apply convexOn_of_slope_mono_adjacent v
  intro x y z hx hz xy yz
  have a : Continuous (fun u => (g u-g x)*(z-u)) := by fun_prop
  have b : Continuous (fun u => (g z-g u)*(u-x)) := by fun_prop
  rw [div_le_div_iff₀ (sub_pos.mpr xy) (sub_pos.mpr yz)]
  apply le_of_tendsto_of_tendsto_of_frequently (a.tendsto y) (b.tendsto y)
  refine ((mem_closure_iff_frequently.mp (d y)).and_eventually
    (eventually_mem_set.mpr (Ioo_mem_nhds xy yz))).mono ?_
  rintro u ⟨w,l,r⟩
  obtain ⟨m,t⟩ := h u w (v.ordConnected.out hx hz ⟨l.le,r.le⟩)
  linarith only [mul_le_mul_of_nonneg_right (t x hx) (sub_nonneg.mpr r.le),
    mul_le_mul_of_nonneg_right (t z hz) (sub_nonneg.mpr l.le)]

theorem strict_support (v : StrictConvexOn ℝ I g)
    (a : x ∈ I) (b : y ∈ I) (n : x ≠ y) (h : ∀ z ∈ I, g x+m*(z-x) ≤ g z) :
    g x + m*(y-x) < g y := by
  have q := v.2 a b n (show (0:ℝ)<1/2 by norm_num) (show (0:ℝ)<1/2 by norm_num) (by norm_num)
  have e := h _ (v.1 a b (show (0:ℝ)≤1/2 by norm_num) (show (0:ℝ)≤1/2 by norm_num) (by norm_num))
  simp only [smul_eq_mul] at q e
  linarith only [q,e]

def Touch (J : Camera) (K : Knot) (t : ℝ) (g : ℝ → ℝ) (σ x : ℝ) :=
  ∀ A τ, Approaching J K t A τ → σ*τ*(A.2-g x - deriv g x*(A.1-x)) ≤ 0

theorem LimitTest.touches (h : LimitTest J K t p t j D σ) (l : Lens J K t p D g)
    (z : SameAngle J K t p j) :
    ∀ᶠ x in 𝓝 (proj J K t p).1, Refined J K t g x → Touch J K t g σ x := by
  obtain ⟨m,_,S,u,T,v,e⟩ := h
  filter_upwards [l.viewers _ e,l.mates j (Or.inr z) (interior T)
    (isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr v))] with x ⟨q,⟨d,c⟩,_,eq⟩ ⟨i,w,n,f⟩ a B τ ap
  exact a.tangent d eq n f u (mem_interior_iff_mem_nhds.mp w) c ap

theorem Touch.support (h : Touch (look J a b) K t g σ x)
    (d : C ⊆ closure (C ∩ {z | Approach J K t z})) (u : (y,g y) ∈ shear a b '' C) :
    σ*g x + (σ*deriv g x)*(y-x) ≤ σ*g y := by
  obtain ⟨B,m,e⟩ := u
  let S := {A : Pt | σ*g x + (σ*deriv g x)*((shear a b A).1-x) ≤ σ*(shear a b A).2}
  have closed : IsClosed S := by
    apply isClosed_le <;> have := cont_shear a b <;> fun_prop
  have t : C ∩ {z | Approach J K t z} ⊆ S := by
    rintro A ⟨_,v⟩
    have f := (show Approach J K t A from v).negative
    have f' : Approaching (look J a b) K t (shear a b A) (-1) :=
      f.mono fun i k => ⟨k.1,k.2.1,by rw [proj_look,k.2.2]⟩
    have r := h _ _ f'
    change σ*g x + (σ*deriv g x)*((shear a b A).1-x) ≤ σ*(shear a b A).2
    linarith only [r]
  simpa only [S,mem_ofPred_eq,e] using closure_minimal t closed (d m)

end
end Tame.Angle
end

/-! ## Intrexagon.AngularCentral -/
section

/-! # The central comparison excludes opposite-side returns -/
namespace Tame.Angle
open Set Filter Topology Placed Chord Support
noncomputable section

variable {J : Camera} {K : Knot} {p t a b d i j k x y z u v w r s L R : ℝ} {I D E : Set ℝ}
  {C U : Set Pt}
open Graph
variable {g : ℝ → ℝ} {σ : ℝ}

def StrictNear (g : ℝ → ℝ) (x : ℝ) :=
  ∃ l r, x ∈ Ioo l r ∧ StrictConvexOn ℝ (Ioo l r) g

theorem StrictNear.convex (h : StrictNear g x) : ConvexNear g x := by
  obtain ⟨l,r,m,d⟩ := h
  exact ⟨l,r,m,d.convexOn⟩

def Higher (J : Camera) (K : Knot) (t p : ℝ) :=
  ∀ᶠ i in 𝓝 t, SameAngle J K t p i → depth J K t i < 0

theorem LimitTest.behavior (h : LimitTest (look J a b) K t p t j D σ)
    (s : Selected J K t D C p) (z : SameAngle J K t p j)
    (w : GraphAt C (proj J K t p) a b g) (n : σ ≠ 0) :
    StrictNear (fun x => σ*g x) (proj (look J a b) K t p).1 ∧ Higher J K t p := by
  let R := look J a b
  let v := (proj R K t p).1
  have l := w.lens s.cover
  have t' := h.touches l ((same_look a w.nz).mpr z)
  obtain ⟨I,m,d,f⟩ := w.patch s.angle s.view.rich s.view.faithful
  rw [← proj_look] at m
  obtain ⟨L,U,mu,r⟩ := mem_nhds_iff_exists_Ioo_subset.mp (inter_mem m t')
  let E := {x | Refined R K t g x}
  have de : Dense E := refined_dense R K t w.lip.choose_spec
  have sup (x) (me : x ∈ E) (mx : x ∈ Ioo L U) (y) (my : y ∈ Ioo L U) :=
    Touch.support ((r mx).2 me) s.dense (f y (r my).1)
  have cv : ConvexOn ℝ (Ioo L U) (fun y => σ*g y) :=
    convex_dense (w.cont.const_mul _) (convex_Ioo _ _) de
      (fun x e u => ⟨σ*deriv g x,sup x e u⟩)
  have st := Nonlinear.strict (fun x u y v => d.smul n x (r u).1 y (r v).1) cv
  refine ⟨⟨L,U,mu,st⟩,?_⟩
  by_contra bad
  have pos : Approaching R K t (proj R K t p) 1 := by
    apply approach_positive
    apply (not_eventually.mp bad).mono
    intro i e
    obtain ⟨u,k⟩ := not_imp.mp e
    exact ⟨lt_of_le_of_ne (le_of_not_gt k) u.1.symm,((same_look a w.nz).mpr u).2⟩
  obtain ⟨x,⟨l',u'⟩,mx⟩ := de.inter_open_nonempty (Ioo v U) isOpen_Ioo
    (nonempty_Ioo.mpr mu.2)
  have j : x ∈ Ioo L U := ⟨mu.1.trans l',u'⟩
  have k := strict_support st j mu l'.ne' (sup x mx j)
  have q := (show Touch R K t g σ x from (r j).2 mx) _ _ pos
  change σ * 1 * ((proj R K t p).2 - g x - deriv g x*(v-x)) ≤ 0 at q
  have ee : (proj R K t p).2 = g v := l.atGraph
  rw [ee] at q
  change σ*g x + σ*deriv g x*(v-x) < σ*g v at k
  linarith only [k,q]

theorem LimitTest.central (h : LimitTest (look J a b) K t p t j D σ)
    (s : Selected J K t D C p) (z : SameAngle J K t p j)
    (w : GraphAt C (proj J K t p) a b g) (n : σ ≠ 0) (f : front J K p j) :
    StrictNear (fun x => σ*g x) (proj (look J a b) K t p).1 ∧ Higher J K t p ∧
      SignedSide (look J a b) K t p j g (-σ) ∧
      ∀ᶠ i in 𝓝 t, SameAngle J K t p i → SignedSide (look J a b) K t p i g σ := by
  obtain ⟨o,u⟩ := h.behavior s z w n
  have l := w.lens s.cover
  have v := (same_look a w.nz).mpr z
  refine ⟨o,u,(h.swap.signs l f (Or.inl rfl)).self_of_nhds v,?_⟩
  filter_upwards [h.signs l (faces.mpr s.neg) (Or.inr v)] with i q z using
    q ((same_look a w.nz).mpr z)

end
end Tame.Angle
end

/-! ## Intrexagon.AngularHigher -/
section

/-! # The consequences of a mate weak with the central mark -/
namespace Tame.Angle
open Set Filter Topology Placed Chord Support
noncomputable section

variable {J : Camera} {K : Knot} {p t a b d i j k x z u w r s : ℝ} {D V : Set ℝ} {C U : Set Pt}
open Graph

def WeakWith (J : Camera) (K : Knot) (p i j : ℝ) :=
  (Level.Bond J K p i j ∧ ¬ OrdinaryFull J K p i j) ∨
  (Level.Bond J K p j i ∧ ¬ OrdinaryFull J K p j i)

theorem WeakWith.test (h : WeakWith J K p t j)
    (s : Selected J K t D C p) (z : SameAngle J K t p j) :
    ∃ (a b : ℚ) (σ : ℝ) (g : ℝ → ℝ), (σ = 1 ∨ σ = -1) ∧
      GraphAt C (proj J K t p) a b g ∧ LimitTest (look J a b) K t p t j D σ := by
  rcases h with ⟨d,w⟩|⟨d,w⟩
  · obtain ⟨a,b,m,U,V,n,h⟩ := persistent s.regular s.neg d w
    obtain ⟨g,l⟩ := h.graph n s.cover (Or.inl rfl) (Or.inr z) (s.broad a b n)
    exact ⟨a,b,1,g,Or.inl rfl,l,h.test⟩
  obtain ⟨a,b,m,U,V,n,h⟩ := persistent s.regular s.neg d w
  obtain ⟨g,l⟩ := h.graph n s.cover (Or.inr z) (Or.inl rfl) (s.broad a b n)
  exact ⟨a,b,-1,g,Or.inr rfl,l,h.test.swap⟩

/-- The orientation is chosen so that σ times the ordinate graph is
strictly convex. The given mate is on the upper side. All mates close
enough to the center are on the lower side and have negative depth. -/
theorem weak_central (s : Selected J K t D C p) (z : SameAngle J K t p j)
    (w : WeakWith J K p t j) :
    Higher J K t p ∧
    ∃ (a b : ℚ) (σ : ℝ) (g : ℝ → ℝ), (σ = 1 ∨ σ = -1) ∧
      GraphAt C (proj J K t p) a b g ∧
      StrictNear (fun x => σ*g x) (proj (look J a b) K t p).1 ∧
      SignedSide (look J a b) K t p j g (-σ) ∧
      ∀ᶠ i in 𝓝 t, SameAngle J K t p i → SignedSide (look J a b) K t p i g σ := by
  obtain ⟨a,b,σ,g,e,h,u⟩ := w.test s z
  have n : σ ≠ 0 := by rcases e with rfl|rfl <;> norm_num
  obtain ⟨r,m,t',j'⟩ := u.central s z h n (w.elim (fun k => k.1.high) (fun k => k.1.low))
  exact ⟨m,a,b,σ,g,e,h,r,t',j'⟩

end
end Tame.Angle
end

/-! ## Intrexagon.AngularScene -/
section

/-! # Three heights with a fixed last mark

The last set in the three-height theorem can be the singleton {t}. It
therefore suffices, for a higher interior visit, to rule out a protected
lower exterior germ by using the center itself as the third mark.
-/
namespace Tame.Angle
open Set Filter Topology Placed Chord Support
noncomputable section

variable {J : Camera} {K : Knot} {p t a b c i j k x y u v w r s : ℝ} {I D : Set ℝ} {A : Pt}
  {C H : Set Pt}
open Graph Level

theorem World.singleton (v : World J K t D C) :
    ∀ᶠ r : D in residual D, ThreeOn J K r {t} := by
  rcases v.aligned.2 with f|u
  · exact three_on {t} continuous_subtype_val v.faithful v.escapes
      (fun i j => f i i.property j j.property)
  exact v.toViewing.three_on u _

theorem Native.back (h : Native J K t C) : Native J K.back (backwards t) C := by
  filter_upwards [h] with A m
  unfold Approach
  apply (back_cont.tendsto t).frequently
  exact m.mono fun i w => by
    simpa only [depth,proj,alt,ray,View.reverse_curve,back_back] using w

structure Scene (J : Camera) (K : Knot) (t : ℝ) (D : Set ℝ) (C : Set Pt) (p : ℝ) : Prop
    extends Ready J K t D C p where
  sel : Selected J K t D C p
  right : ThreeOn J K p {t}
  left : ThreeOn J K.back (-p) {backwards t}

theorem World.scenes (v : World J K t D C) (n : Native J K t C)
    (no : ¬ Minor.HasCertificate K) (fail : ¬ View.BoxAt K t) :
    ∀ᶠ A : C in residual C, ∀ p ∈ D, proj J K t p = A → Scene J K t D C p := by
  filter_upwards [v.select n no fail,v.cover.transfer v.singleton,
    v.back.cover.transfer v.back.singleton] with A g r l p m e
  exact ⟨(g p m e).1,(g p m e).2.1,r ⟨p,m⟩ (Subtype.ext e),
    l ⟨-p,mem_image_of_mem _ m⟩ (Subtype.ext (by
      change proj J K.back (backwards t) (-p) = A
      rw [reverse_view,neg_neg,e]))⟩

theorem both_scenes (w : View.Window K t I) (h : Bent K t I)
    (no : ¬ Minor.HasCertificate K) (fail : ¬ View.BoxAt K t) :
    ∃ J D C p, Scene J K t D C p ∧ Scene J K.back (backwards t) (Neg.neg '' D) C (-p) := by
  obtain ⟨J,D,C,v,n,_⟩ := same_side_returns w h no fail
  let _ : CompactSpace C := isCompact_iff_compactSpace.mp v.compact
  let _ : Nonempty C := v.nonempty.to_subtype
  have r := v.back.scenes n.back (fun h => no h.back) (fun b => fail (View.box_back_iff.mp b))
  obtain ⟨A,m,l⟩ := (dense_of_mem_residual ((v.scenes n no fail).and r)).nonempty
  obtain ⟨p,u,e⟩ := v.cover.onto.symm.subset A.property
  exact ⟨J,D,C,p,m p u e,l (-p) (mem_image_of_mem _ u) (by rw [reverse_view,neg_neg,e])⟩

def Protected (J : Camera) (K : Knot) (p i j : ℝ) :=
  ∃ H : Set Pt, Convex ℝ H ∧ (interior H).Nonempty ∧
    (∀ᶠ a in 𝓝 j, proj J K p a ∈ H) ∧
    ((∀ᶠ a in 𝓝[>] i, proj J K p a ∉ interior H) ∨
     (∀ᶠ a in 𝓝[<] i, proj J K p a ∉ interior H))

theorem Scene.unprotected (s : Scene J K t D C p) (b : Bond J K p i j) (a : Bond J K p t i) :
    ¬ Protected J K p i j := by
  rintro ⟨H,c,k,h,e⟩
  have y : ordinate J K p i ≠ 0 := (congrArg Prod.snd a.same.symm).trans_ne s.off
  have q : proj J K p t ∈ H := by rw [a.same,b.same]; exact h.self_of_nhds
  rcases e with l|l
  · exact s.right (mem_singleton t) b a y c k h (by simpa using q) l
  have m := back_ordinate J K p i
  refine s.left (mem_singleton _) b.back a.back (m.trans_ne y) c k ?_ ?_ ?_
  · filter_upwards [(back_tendsto j).eventually h] with x q
    rwa [reverse_proj]
  · simpa only [nhdsWithin_singleton,eventually_pure,proj,alt,back_ray] using q
  have f := (back_nhds (backwards i)).1
  rw [back_back] at f
  filter_upwards [f.eventually l] with x a
  rwa [reverse_proj]

end
end Tame.Angle
end

/-! ## Intrexagon.AngularAxis -/
section

/-! # Oriented frames on a common patch of angles -/
namespace Tame.Angle
open Set Filter Topology Placed Chord Support
noncomputable section

variable {t a b c x z v r : ℝ} {F : Set ℝ} {A B : Pt} {C U : Set Pt}
open Graph

structure Axis where
  a : ℝ
  b : ℝ
  g : ℝ → ℝ
  σ : ℝ
  nz : b ≠ 0
  sign : σ ≠ 0

namespace Axis
variable {F : Axis} {X Y : Pt}

def Shows (F : Axis) (C : Set Pt) (A : Pt) := GraphAt C A F.a F.b F.g
def axis (F : Axis) := F.σ • (F.a,F.b)
def col (F : Axis) (X : Pt) := det X F.axis
def gap (F : Axis) (X : Pt) :=
  ((shear F.a F.b X).2 - F.g (shear F.a F.b X).1)/F.σ
def line (F : Axis) (x : ℝ) :=
  unshear F.a F.b (x/(F.σ*F.b),F.g (x/(F.σ*F.b)))
def round (F : Axis) (X : Pt) := F.line (F.col X)

theorem col_ct (F : Axis) : Continuous F.col := by unfold col det; fun_prop

theorem col_eq (F : Axis) (X : Pt) :
    F.col X = F.σ*F.b*(shear F.a F.b X).1 := by
  simp only [col,det,axis,Prod.smul_snd,Prod.smul_fst,smul_eq_mul,shear]
  have := F.nz
  field_simp

theorem col_sub (F : Axis) (X Y : Pt) : F.col (X-Y) = F.col X - F.col Y := by
  simp only [col,det_form,map_sub]

theorem col_add (F : Axis) (X Y : Pt) (r : ℝ) :
    F.col (X+r • Y) = F.col X + r * F.col Y := by
  simp only [col,det_form,map_add,map_smul,smul_eq_mul]

theorem undo_shear (F : Axis) (X : Pt) : shear F.a F.b (unshear F.a F.b X) = X := by
  simp [shear,unshear,div_eq_mul_inv,mul_assoc,inv_mul_cancel_left₀ F.nz]

theorem on_line (F : Axis) (x : ℝ) : F.col (F.line x) = x := by
  rw [F.col_eq,line,F.undo_shear]
  exact mul_div_cancel₀ _ (mul_ne_zero F.sign F.nz)

theorem round_eq (F : Axis) (X : Pt) :
    F.round X = unshear F.a F.b ((shear F.a F.b X).1,F.g (shear F.a F.b X).1) := by
  rw [round,line,F.col_eq,mul_div_cancel_left₀ _ (mul_ne_zero F.sign F.nz)]

theorem round_fix (F : Axis) (e : F.g (shear F.a F.b X).1 = (shear F.a F.b X).2) :
    F.round X = X := by
  rw [F.round_eq,e,Prod.mk.eta]
  exact undo _ F.nz _

theorem translate (a b : ℝ) (X Y : Pt) (r : ℝ) :
    shear a b (X+r • Y) = shear a b X+r • shear a b Y := by
  rw [shear_eq,map_add,map_smul]

theorem up (a : ℝ) (n : b ≠ 0) (σ : ℝ) :
    shear a b (σ • (a,b)) = (0,σ) := by
  rw [shear_eq,map_smul]
  change σ • shear a b (a,b) = _
  simp [shear,div_mul_cancel₀ _ n,inv_mul_cancel₀ n]

theorem split (F : Axis) (X : Pt) : X = F.round X + F.gap X • F.axis := by
  apply (undo _ F.nz).injective
  rw [translate,F.round_eq,F.undo_shear,axis,up _ F.nz]
  ext <;> simp [gap,div_mul_cancel₀ _ F.sign]

theorem Shows.ct (h : F.Shows C A) : Continuous F.line := by
  have c := GraphAt.cont h
  unfold line unshear
  fun_prop

theorem Shows.fix (h : F.Shows C A) : ∀ᶠ B in 𝓝[C] A, F.round B = B :=
  (GraphAt.graph h).mono fun _ e => F.round_fix e

theorem Shows.along (h : F.Shows C A) :
    Tendsto F.line (𝓝 (F.col A)) (𝓝[C] A) := by
  intro U m
  have t := (continuous_id.tendsto (F.col A)).div_const (F.σ*F.b)
  have z : F.col A / (F.σ*F.b) = (shear F.a F.b A).1 := by
    rw [F.col_eq,mul_div_cancel_left₀ _ (mul_ne_zero F.sign F.nz)]
  simp only [id,z] at t
  change ∀ᶠ x in 𝓝 (F.col A), F.line x ∈ U
  filter_upwards [t.eventually (GraphAt.interval h U m)] with x ⟨B,b,e⟩
  change unshear F.a F.b (x/(F.σ*F.b),F.g (x/(F.σ*F.b))) ∈ U
  change shear F.a F.b B = (x/(F.σ*F.b),F.g (x/(F.σ*F.b))) at e
  rwa [← e,undo _ F.nz B]

theorem Shows.round (h : F.Shows C A) : Tendsto F.round (𝓝 A) (𝓝[C] A) :=
  h.along.comp (F.col_ct.tendsto A)

end Axis
end
end Tame.Angle
end

/-! ## Intrexagon.AngularDirection -/
section

/-! # Orientations of two horizontal coordinates on the same arc -/
namespace Tame.Angle
open Set Filter Topology Placed Chord Support
noncomputable section

variable {p t a b d k x y z u w r s : ℝ} {F V : Set ℝ} {A B : Pt} {C : Set Pt}
open Graph
namespace Axis
variable {F G : Axis} {X Y : Pt}

def Agrees (F G : Axis) (C : Set Pt) (A : Pt) :=
  ∃ V ∈ 𝓝[C] A, ∀ X ∈ V, ∀ Y ∈ V, X ≠ Y → 0 < F.col (X-Y) * G.col (X-Y)

def Opposes (F G : Axis) (C : Set Pt) (A : Pt) :=
  ∃ V ∈ 𝓝[C] A, ∀ X ∈ V, ∀ Y ∈ V, X ≠ Y → F.col (X-Y) * G.col (X-Y) < 0

theorem distinct (a : F.round X = X) (b : F.round Y = Y) (n : X ≠ Y) :
    F.col X ≠ F.col Y :=
  fun e => n (a.symm.trans ((congrArg F.line e).trans b))

theorem Shows.direction (h : F.Shows C A) (k : G.Shows C A) :
    F.Agrees G C A ∨ F.Opposes G C A := by
  obtain ⟨l,r,⟨p,q⟩,s⟩ := mem_nhds_iff_exists_Ioo_subset.mp (h.along.eventually k.fix)
  have m : InjOn (G.col ∘ F.line) (Ioo l r) := by
    intro x e y f z
    have d := (s e).symm.trans ((congrArg G.line z).trans (s f))
    simpa only [F.on_line] using congrArg F.col d
  let V := {B | F.round B = B ∧ F.col B ∈ Ioo l r}
  have u : V ∈ 𝓝[C] A := inter_mem h.fix
    (mem_nhdsWithin_of_mem_nhds ((F.col_ct.tendsto A).eventually (Ioo_mem_nhds p q)))
  rcases (G.col_ct.comp h.ct).continuousOn.strictMonoOn_of_injOn_Ioo (p.trans q) m with a|a
  · refine Or.inl ⟨V,u,?_⟩
    intro X e Y f n
    rw [col_sub,col_sub]
    have le (X) (e : X ∈ V) (Y) (f : Y ∈ V) (d : F.col X < F.col Y) : G.col X < G.col Y := by
      have z : G.col (F.round X) < G.col (F.round Y) := a e.2 f.2 d
      rwa [e.1,f.1] at z
    rcases (distinct e.1 f.1 n).lt_or_gt with d|d
    · exact mul_pos_of_neg_of_neg (sub_neg.mpr d) (sub_neg.mpr (le X e Y f d))
    exact mul_pos (sub_pos.mpr d) (sub_pos.mpr (le Y f X e d))
  refine Or.inr ⟨V,u,?_⟩
  intro X e Y f n
  rw [col_sub,col_sub]
  have le (X) (e : X ∈ V) (Y) (f : Y ∈ V) (d : F.col X < F.col Y) : G.col Y < G.col X := by
    have z : G.col (F.round Y) < G.col (F.round X) := a e.2 f.2 d
    rwa [e.1,f.1] at z
  rcases (distinct e.1 f.1 n).lt_or_gt with d|d
  · exact mul_neg_of_neg_of_pos (sub_neg.mpr d) (sub_pos.mpr (le X e Y f d))
  exact mul_neg_of_pos_of_neg (sub_pos.mpr d) (sub_neg.mpr (le Y f X e d))

theorem align (e : F.round X = G.round X) (d : 0 < F.gap X * G.gap X)
    (Y : Pt) : 0 ≤ F.col Y * G.col Y := by
  have k := F.split X
  rw [e] at k
  have p := add_left_cancel (k.symm.trans (G.split X))
  have t : F.gap X * F.col Y = G.gap X * G.col Y := by
    simpa only [col,det_right_form,map_smul,smul_eq_mul] using congrArg (det Y) p
  apply nonneg_of_mul_nonneg_right _ d
  rw [mul_mul_mul_comm,t]
  exact mul_self_nonneg _

theorem between (F G : Axis) (X : Pt) (d : 0 < F.gap X * G.gap X) :
    0 ≤ F.col (F.round X-G.round X)*G.col (F.round X-G.round X) := by
  have a : F.col (F.round X-G.round X) = G.gap X * F.col G.axis := by
    rw [col_sub]
    have m := F.col_add (G.round X) G.axis (G.gap X)
    rw [← G.split X] at m
    rw [round,on_line,m,add_sub_cancel_left]
  have b : G.col (F.round X-G.round X) = F.gap X * F.col G.axis := by
    rw [col_sub]
    have m := G.col_add (F.round X) F.axis (F.gap X)
    rw [← F.split X] at m
    have n : G.col F.axis = - F.col G.axis := det_turn _ _
    rw [n,mul_neg] at m
    rw [show G.col (G.round X) = G.col X from G.on_line _,m,← sub_eq_add_neg,sub_sub_cancel]
  rw [a,b,mul_mul_mul_comm,mul_comm (G.gap X)]
  exact mul_nonneg d.le (mul_self_nonneg _)

theorem Shows.agree (h : F.Shows C A) (k : G.Shows C A)
    (same : ∃ᶠ X in 𝓝 A, 0 < F.gap X * G.gap X) :
    F.Agrees G C A := by
  rcases h.direction k with r|⟨V,u,no⟩
  · exact r
  obtain ⟨X,d,f,g⟩ := (same.and_eventually ((h.round.eventually (eventually_mem_set.mpr u)).and
    (k.round.eventually (eventually_mem_set.mpr u)))).exists
  have eq : F.round X = G.round X := by_contra fun n =>
    (no _ f _ g n).not_ge (between F G X d)
  have w := h.along.eventually (eventually_mem_set.mpr u)
  obtain ⟨x,m,n⟩ := ((w.filter_mono (nhdsWithin_le_nhds (s := Ioi (F.col A)))).and
    self_mem_nhdsWithin).exists
  have z : F.line x ≠ F.line (F.col A) := fun e => (show F.col A < x from n).ne
    (by simpa only [F.on_line] using congrArg F.col e.symm)
  exact ((no _ m _ w.self_of_nhds z).not_ge (align eq d _)).elim

end Axis
end
end Tame.Angle
end

/-! ## Intrexagon.AngularMidpoint -/
section

/-! # The midpoint of a short chord detects the convex orientation -/
namespace Tame.Angle
open Set Filter Topology Placed Chord Support
noncomputable section

variable {p t a b c d k x v r s : ℝ} {F : Set ℝ} {A B : Pt} {C : Set Pt}
open Graph
namespace Axis
variable {F G : Axis} {X : Pt} {σ : ℝ}

def Curved (F : Axis) (A : Pt) :=
  StrictNear (fun x => F.σ*F.g x) (shear F.a F.b A).1

open AffineMap

theorem gap_pos (F : Axis) (X : Pt)
    (h : 0 < F.σ*((shear F.a F.b X).2 - F.g (shear F.a F.b X).1)) : 0 < F.gap X := by
  apply pos_of_mul_pos_left _ (sq_nonneg F.σ)
  rw [gap,pow_two,← mul_assoc,div_mul_cancel₀ _ F.sign,mul_comm]
  exact h

theorem Shows.mid_pos (h : F.Shows C A) (c : F.Curved A) (m : A ∈ C) :
    ∀ᶠ B in 𝓝[C] A, A ≠ B → 0 < F.gap (lineMap A B (1/2:ℝ)) := by
  obtain ⟨l,r,a,v⟩ := c
  have t := (cont_shear F.a F.b).continuousAt.fst.eventually (isOpen_Ioo.mem_nhds a)
  filter_upwards [GraphAt.graph h,t.filter_mono nhdsWithin_le_nhds] with B e b ne
  have d : F.g (shear F.a F.b A).1 = (shear F.a F.b A).2 :=
    mem_of_mem_nhdsWithin m (GraphAt.graph h)
  have n : (shear F.a F.b A).1 ≠ (shear F.a F.b B).1 := fun q =>
    ne ((undo _ F.nz).injective (Prod.ext q (d.symm.trans ((congrArg F.g q).trans e))))
  have p : 0 < (1/2:ℝ) := half_pos zero_lt_one
  have s := v.2 a b n p p (add_halves _)
  apply gap_pos
  have w : shear F.a F.b (lineMap A B (1/2:ℝ)) =
      lineMap (shear F.a F.b A) (shear F.a F.b B) (1/2:ℝ) := by
    rw [shear_eq,lineMap_apply_module,map_add,map_smul,map_smul,lineMap_apply_module]
  rw [w,mul_sub,sub_pos,lineMap_apply_module,sub_half]
  simp only [smul_eq_mul,d,e] at s
  simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,mul_add,
    mul_left_comm F.σ (1/2)]
  exact s

theorem Shows.near (h : F.Shows C A) :
    ∃ᶠ B in 𝓝[C] A, A ≠ B := by
  apply h.along.frequently
  exact ((frequently_gt_nhds (F.col A))).mono fun x k e =>
    k.ne ((congrArg F.col e).trans (F.on_line _))

theorem Shows.curved (h : F.Shows C A) (k : G.Shows C A) (m : A ∈ C)
    (f : F.Curved A) (g : G.Curved A) : F.Agrees G C A := by
  apply h.agree k
  have t : Tendsto (fun B => lineMap A B (1/2:ℝ)) (𝓝[C] A) (𝓝 A) := by
    have ct : Continuous (fun B => lineMap A B (1/2:ℝ)) := by
      simp only [lineMap_apply_module]; fun_prop
    simpa using (ct.tendsto A).mono_left (nhdsWithin_le_nhds (s := C))
  apply t.frequently
  exact (h.near.and_eventually ((h.mid_pos f m).and (k.mid_pos g m))).mono
    fun _ ⟨n,p,q⟩ => mul_pos (p n) (q n)

end Axis
end
end Tame.Angle
end

/-! ## Intrexagon.AngularCommon -/
section

/-! # Common orientation of the graph sides at a mate -/
namespace Tame.Angle
open Set Filter Topology Placed Chord Support
noncomputable section

variable {J : Camera} {K : Knot} {p t a b c d i j k x y u v w r s : ℝ} {F V : Set ℝ} {A B : Pt}
  {C U : Set Pt}
open Graph
namespace Axis
variable {F G : Axis} {σ : ℝ}

def PlacedOn (F : Axis) (J : Camera) (K : Knot) (t p i σ : ℝ) :=
  SignedSide (look J F.a F.b) K t p i F.g (σ*F.σ)

theorem PlacedOn.strict (h : F.PlacedOn J K t p i σ) (k : F.Shows C (proj J K t p))
    (m : SameAngle J K t p i) (f : front J K p i) (n : σ ≠ 0) :
    ∀ᶠ u in 𝓝 i, proj J K t u ∉ C → σ*factor J K t p u * F.gap (proj J K t u) < 0 := by
  have c : Tendsto (proj J K t) (𝓝 i) (𝓝 (proj J K t p)) := m.2 ▸ angle_ct m.1
  filter_upwards [h,(k.round.comp c).eventually (eventually_mem_set.mpr self_mem_nhdsWithin),
    (depth_ct J K t).continuousAt.eventually_ne m.1,(f.near tendsto_const_nhds tendsto_id).1]
    with u e v b a y
  have g : F.gap (proj J K t u) ≠ 0 := by
    intro d
    have p := F.split (proj J K t u)
    rw [d,zero_smul,add_zero] at p
    exact y (p.symm ▸ (show F.round (proj J K t u) ∈ C from v))
  have b' : factor J K t p u ≠ 0 := mul_ne_zero b a.pos.ne'
  refine lt_of_le_of_ne ?_ (mul_ne_zero (mul_ne_zero n b') g)
  apply nonpos_of_mul_nonpos_left _ (sq_pos_of_ne_zero F.sign)
  rw [gap,pow_two,mul_assoc,div_mul_eq_mul_div,← mul_assoc _ F.σ F.σ,mul_div_cancel_right₀ _ F.sign]
  rw [proj_look] at e
  change σ*F.σ*factor J K t p u*_ ≤ 0 at e
  linarith only [e]

theorem Shows.same_side (h : F.Shows C (proj J K t p)) (k : G.Shows C (proj J K t p))
    (m : SameAngle J K t p i) (f : front J K p i) (n : σ ≠ 0)
    (u : F.PlacedOn J K t p i σ) (v : G.PlacedOn J K t p i σ)
    (x : ¬ OnCone J K t C i) : F.Agrees G C (proj J K t p) := by
  have c : Tendsto (proj J K t) (𝓝 i) (𝓝 (proj J K t p)) := m.2 ▸ angle_ct m.1
  apply h.agree k
  apply c.frequently
  refine ((not_eventually.mp x).and_eventually
    ((u.strict h m f n).and (v.strict k m f n))).mono ?_
  intro j r
  have a := mul_pos_of_neg_of_neg (r.2.1 r.1) (r.2.2 r.1)
  apply pos_of_mul_pos_right _ (sq_nonneg (σ*factor J K t p j))
  linarith only [a]

def flip (F : Axis) : Axis := ⟨F.a,F.b,F.g,-F.σ,F.nz,neg_ne_zero.mpr F.sign⟩

theorem Agrees.not_flip (h : F.Agrees G C A) (f : F.Shows C A) (m : A ∈ C) :
    ¬ F.Agrees G.flip C A := by
  rintro ⟨V,u,v⟩
  obtain ⟨U,k,l⟩ := h
  obtain ⟨B,d,s,t⟩ := (f.near.and_eventually (inter_mem u k)).exists
  have a := v A (mem_of_mem_nhdsWithin m u) B s d
  have b := l A (mem_of_mem_nhdsWithin m k) B t d
  rw [col_eq G.flip] at a
  rw [col_eq G] at b
  simp only [flip,neg_mul,mul_neg] at a
  linarith

theorem Shows.opposite (h : F.Shows C (proj J K t p)) (k : G.Shows C (proj J K t p))
    (m : SameAngle J K t p i) (f : front J K p i) (n : σ ≠ 0)
    (u : F.PlacedOn J K t p i σ) (v : G.PlacedOn J K t p i (-σ))
    (w : F.Agrees G C (proj J K t p)) (a : proj J K t p ∈ C) : OnCone J K t C i := by
  by_contra x
  have l : G.flip.PlacedOn J K t p i σ := by
    simpa only [PlacedOn,flip,neg_mul,mul_neg] using v
  exact w.not_flip h a (h.same_side (G := G.flip) k m f n u l x)

end Axis
end
end Tame.Angle
end

/-! ## Intrexagon.AngularOverlap -/
section

/-! # Intersection of the opposing graph sides -/
namespace Tame.Angle
open Set Filter Topology Placed Chord Support
noncomputable section

variable {p t a b c d k x y z u v w r s : ℝ} {F V W : Set ℝ} {A B : Pt} {C U : Set Pt}
open Graph
namespace Axis
variable {F G : Axis} {X : Pt}
open Engulf

def Descends (F : Axis) (U : Set Pt) : Prop :=
  ∀ X ∈ closure U, ∀ d : ℝ, 0 < d → X - d • F.axis ∈ U

/-- One fixed nonzero multiplier records which side the projections reach. -/
def ReachesSide (C : Set Pt) (A : Pt) (U : Set Pt) :=
  ∃ s : ℝ, s ≠ 0 ∧ ∀ W ∈ 𝓝 A, ∀ᶠ B in 𝓝[C] A,
    ∃ a : ℝ, a < 0 ∧ A + (a*s) • (B-A) ∈ W ∩ closure U

theorem Shows.signed (h : F.Shows C A) (n : d ≠ 0) :
    ∃ᶠ B in 𝓝[C] A, 0 < d * F.col (B-A) := by
  have l : Tendsto (fun x => F.col A + x*d) (𝓝[>] (0:ℝ)) (𝓝 (F.col A)) := by
    simpa only [id,zero_mul,add_zero] using (((tendsto_id.mono_left
      (nhdsWithin_le_nhds (a := (0:ℝ)) (s := Ioi 0))).mul_const d).const_add (F.col A))
  apply (h.along.comp l).frequently
  refine (eventually_mem_set.mpr self_mem_nhdsWithin).frequently.mono ?_
  intro x a
  change 0 < x at a
  rw [Function.comp_apply,col_sub,on_line,add_sub_cancel_left]
  rw [mul_left_comm]; exact mul_pos a (mul_self_pos.mpr n)

theorem Agrees.point (h : F.Agrees G C A) (f : F.Shows C A)
    (m : A ∈ C) (t : ReachesSide C A U) (n : d ≠ 0) :
    ∃ᶠ X in 𝓝 A, X ∈ closure U ∧ d*F.col (X-A) < 0 ∧ d*G.col (X-A) < 0 := by
  obtain ⟨V,v,q⟩ := h
  obtain ⟨s,hs,t⟩ := t
  have nd := mul_ne_zero n hs
  rw [frequently_iff]
  intro W w
  obtain ⟨B,z,r,a,b,x,y⟩ := ((f.signed nd).and_eventually (inter_mem v (t W w))).exists
  have k : B ≠ A := by rintro rfl; rw [col_sub,sub_self,mul_zero] at z; exact lt_irrefl _ z
  have u := q B r A (mem_of_mem_nhdsWithin m v) k
  have g : 0 < (d*s) * G.col (B-A) := by
    apply pos_of_mul_pos_right _ z.le
    rw [mul_mul_mul_comm]; exact mul_pos (mul_self_pos.mpr nd) u
  refine ⟨_,x,y,?_,?_⟩ <;>
    rw [col_sub,col_add,add_sub_cancel_left,mul_assoc a s,mul_left_comm d a,← mul_assoc d s]
  · exact mul_neg_of_neg_of_pos b z
  exact mul_neg_of_neg_of_pos b g

theorem axis_ne (F : Axis) : F.axis ≠ 0 :=
  smul_ne_zero F.sign (fun e => F.nz (congrArg Prod.snd e))

theorem Agrees.parallel (h : F.Agrees G C A) (f : F.Shows C A)
    (m : A ∈ C) (e : F.col G.axis = 0) : ∃ r : ℝ, 0 < r ∧ F.axis = r • G.axis := by
  obtain ⟨r,g⟩ := along_of_det G.axis_ne e
  obtain ⟨V,v,l⟩ := h
  obtain ⟨X,n,x⟩ := (f.near.and_eventually (eventually_mem_set.mpr v)).exists
  have d := l A (mem_of_mem_nhdsWithin m v) X x n
  have b : F.col (A-X) = r * G.col (A-X) := by
    rw [col,col,g,det_right_form,map_smul,smul_eq_mul,← det_right_form]
  rw [b,mul_assoc] at d
  exact ⟨r,pos_of_mul_pos_left d (mul_self_nonneg _),g⟩

theorem joint_point {V : Set Pt} (f : F.Descends U) (g : G.Descends V)
    (x : X ∈ closure U) (m : A ∈ closure V) (n : F.col G.axis ≠ 0)
    (p : F.col G.axis * F.col (X-A) < 0) (q : F.col G.axis * G.col (X-A) < 0) :
    A + (F.col (X-A) / F.col G.axis) • G.axis ∈ U ∩ V := by
  have neg (r : ℝ) (l : F.col G.axis * r < 0) : 0 < -(r/F.col G.axis) := by
    rw [neg_pos,div_neg_iff,← mul_neg_iff,mul_comm]
    exact l
  have t := Section.resolve (C := A) (V := G.axis) (W := F.axis) n X
  have b : det G.axis (X-A) = - G.col (X-A) := det_turn _ _
  have e : A + (F.col (X-A) / F.col G.axis) • G.axis =
      X - (-(G.col (X-A)/F.col G.axis)) • F.axis := by
    rw [b,neg_div] at t
    exact eq_sub_of_add_eq t
  refine ⟨e.symm ▸ f X x _ (neg _ q),?_⟩
  simpa only [neg_smul,sub_neg_eq_add] using g A m _ (neg _ p)

theorem Agrees.overlap {V : Set Pt} (h : F.Agrees G C A) (f : F.Shows C A)
    (m : A ∈ C) (t : ReachesSide C A U) (l : F.Descends U) (r : G.Descends V)
    (u : A ∈ closure U) (v : A ∈ closure V) : Overlap U V A := by
  apply mem_closure_iff_frequently.mpr
  by_cases n : F.col G.axis = 0
  · obtain ⟨c,p,e⟩ := h.parallel f m n
    have ct : Tendsto (fun d : ℝ => A-d • F.axis) (𝓝[>] 0) (𝓝 A) := by
      simpa using (((tendsto_id.mono_left
        (nhdsWithin_le_nhds (a := (0:ℝ)) (s := Ioi 0))).smul_const F.axis).const_sub A)
    apply ct.frequently
    refine (eventually_mem_set.mpr self_mem_nhdsWithin).frequently.mono fun d a =>
      ⟨l _ u _ a,?_⟩
    rw [e,smul_smul]
    exact r _ v _ (mul_pos a p)
  have ct : Continuous (fun X : Pt => A + (F.col (X-A)/F.col G.axis) • G.axis) :=
    continuous_const.add (((F.col_ct.comp (continuous_id.sub continuous_const)).div_const _).smul
      continuous_const)
  have y := ct.tendsto A
  rw [sub_self,show F.col 0 = 0 by simp [col,det],zero_div,zero_smul,add_zero] at y
  apply y.frequently
  exact (h.point f m t n).mono fun _ a => joint_point l r a.1 v n a.2.1 a.2.2

end Axis
end
end Tame.Angle
end

/-! ## Intrexagon.AngularBarriers -/
section

/-! # Tight graph sides for a single ordinary weak comparison -/
namespace Tame.Angle
open Set Filter Topology Placed Chord Support
noncomputable section

variable {J : Camera} {K : Knot} {p t a b c d i j k x y z u v w r s L : ℝ} {F : Set ℝ}
  {A B : Pt} {U : Set Pt}
open Graph
namespace Axis
variable {F G : Axis} {X Y : Pt} {σ : ℝ}
open Engulf

theorem no_full {m : ℝ} (n : b ≠ 0) (s : σ ≠ 0)
    (h : ∀ᶠ w : ℝ × ℝ in 𝓝 (i,j),
      σ*((proj (look J a b) K p w.1).2 - (proj (look J a b) K p w.2).2) ≤
       m * |(proj (look J a b) K p w.1).1 - (proj (look J a b) K p w.2).1|) :
    ¬ OrdinaryFull J K p i j := by
  intro full
  obtain ⟨u,v,e,G,l,r,_,k,y⟩ := full (σ • (a,b))
  have z := ((cont_shear a b).continuousAt.tendsto.comp k)
  rw [up a n] at z
  have q : σ*σ ≤ m*|(0:ℝ)| := by
    apply le_of_tendsto_of_tendsto (z.snd_nhds.const_mul σ) (z.fst_nhds.abs.const_mul m)
    filter_upwards [(l.prodMk_nhds r).eventually h,y] with i d t
    simp only [proj_look,t.2,translate,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
      smul_eq_mul,add_sub_cancel_left,abs_mul,abs_of_pos t.1] at d
    apply le_of_mul_le_mul_left _ t.1
    simp only [Function.comp_apply]
    linarith only [d]
  rw [abs_zero,mul_zero] at q
  exact (mul_self_pos.mpr s).not_ge q

theorem downward {A B : Set Pt} {m : ℝ} {g : ℝ → ℝ}
    (n : F.σ = 1)
    (h : Tight (shear F.a F.b '' A) (shear F.a F.b '' B) m g) (x : X ∈ A) (y : X ∈ B) :
    ∃ U, Side U X ∧ F.Descends U ∧ A ⊆ closure U ∧ Disjoint B U ∧ B ∩ closure U ⊆ A := by
  let J := Clear.frame F.a F.b F.nz
  let L := J.trans (Clear.flatten g (h.bound.cont h.pos))
  let U := L ⁻¹' below
  have o (Y : Pt) : Y ∈ U ↔ (shear F.a F.b Y).2 < g (shear F.a F.b Y).1 := by
    change (shear F.a F.b Y).2 - g (shear F.a F.b Y).1 < 0 ↔ _
    exact sub_neg
  have c (Y : Pt) : Y ∈ closure U ↔ (shear F.a F.b Y).2 ≤ g (shear F.a F.b Y).1 := by
    rw [show U = L ⁻¹' below from rfl,← L.preimage_closure,closure_below]
    change (¬ 0 < (shear F.a F.b Y).2 - g (shear F.a F.b Y).1) ↔ _
    rw [not_lt,sub_nonpos]
  have k : A ⊆ closure U := fun Y m => (c _).mpr (h.lower _ (mem_image_of_mem _ m))
  have z : (L X).2 = 0 := sub_eq_zero.mpr (le_antisymm ((c _).mp (k x))
    (h.upper _ (mem_image_of_mem _ y)))
  refine ⟨U,(down_side z).pull,?_,k,?_,?_⟩
  · intro Y m d p
    rw [o,sub_eq_add_neg,← neg_smul,translate,axis,up _ F.nz,n]
    simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,
      mul_zero,add_zero,mul_one]
    linarith only [(c _).mp m,p]
  · exact disjoint_left.mpr fun Y m e =>
      ((o _).mp e).not_ge (h.upper _ (mem_image_of_mem _ m))
  intro Y u
  have e := le_antisymm (h.upper _ (mem_image_of_mem _ u.1)) ((c _).mp u.2)
  exact (undo F.a F.nz).injective.mem_set_image.mp
    ((h.equal _ e).mpr (mem_image_of_mem _ u.1))

end Axis
end
end Tame.Angle
end

/-! ## Intrexagon.AngularOpponent -/
section

/-! # Comparison with a lower opponent on the same side of the center -/
namespace Tame.Angle
open Set Filter Topology Placed Chord Support
noncomputable section

variable {J : Camera} {K : Knot} {p t a b c d i j k x y z u v w r s : ℝ} {I D F W : Set ℝ}
  {A B : Pt} {C H U : Set Pt}
open Graph Engulf
variable {g : ℝ → ℝ} {m : ℝ}

theorem factor_negative (n : depth J K t p < 0) (fi : front J K p i)
    (h : alt J K p t < alt J K p i) : factor J K t p i < 0 := by
  have l := factor_lt n (faces.mpr n) fi h
  simpa only [factor,depth_self,zero_mul] using l

theorem reciprocal_lt (n : depth J K t p < 0) (fi : front J K p i)
    (fj : front J K p j) (h : alt J K p t < alt J K p i)
    (l : alt J K p i < alt J K p j) :
    reciprocal J K t p i < reciprocal J K t p j :=
  (inv_lt_inv_of_neg (factor_negative n fi h)
    (factor_negative n fj (h.trans l))).mpr (factor_lt n fi fj l)

theorem reaches_side (c : Coverage J K t p D C) (si : SameAngle J K t p i)
    (fi : front J K p i) (nz : factor J K t p i ≠ 0)
    (h : ∀ᶠ x in 𝓝 i, proj J K p x ∈ closure U) :
    Axis.ReachesSide C (proj J K t p) U := by
  have e := fi.near tendsto_const_nhds tendsto_id
  have eq : proj J K p i = proj J K t p :=
    (si.central c.neg fi).2.trans (center c.neg)
  let σ := -factor J K t p i
  have ne := neg_ne_zero.mpr nz
  have neg : factor J K t p i / σ < 0 := by simp [σ,div_neg,div_self nz]
  refine ⟨σ,ne,?_⟩
  intro W w
  have z : ∀ᶠ u in 𝓝 i, proj J K p u ∈ W := e.2.2.eventually
    (eventually_mem_set.mpr (eq.symm ▸ w))
  have sign := ((factor_cont tendsto_const_nhds tendsto_id fi t).div_const σ).eventually
    (gt_mem_nhds neg)
  have v := c.others si (inter_mem (inter_mem z h) (inter_mem e.1 sign))
  filter_upwards [v] with B ⟨x,⟨a,f,n⟩,d,k⟩
  refine ⟨factor J K t p x / σ,n,?_⟩
  rw [div_mul_cancel₀ _ ne,← k,← read c.neg.ne d f]
  exact a

def Barrier (J : Camera) (K : Knot) (t p : ℝ) (C : Set Pt) (j : ℝ) (U : Set Pt) :=
  Side U (proj J K t p) ∧ Axis.ReachesSide C (proj J K t p) U ∧
  (∀ᶠ y in 𝓝 j, proj J K p y ∉ U ∧
    (proj J K p y ∈ closure U → proj J K p y ∈ weak J K p (ordinary J K p))) ∧
  ∃ F : Axis, F.Shows C (proj J K t p) ∧ F.Descends U ∧ F.PlacedOn J K t p j (-1) ∧
    (OnCone J K t C j → F.Curved (proj J K t p))

theorem Barrier.overlap (h : Barrier J K t p C j U) (k : Barrier J K t p C j H)
    (m : proj J K t p ∈ C) (s : SameAngle J K t p j) (f : front J K p j) :
    Overlap U H (proj J K t p) := by
  obtain ⟨u,w,_,F,z,a,r,t'⟩ := h
  obtain ⟨v,_,_,G,y,b,l,q⟩ := k
  have e : F.Agrees G C (proj J K t p) := by
    by_cases d : OnCone J K t C j
    · exact z.curved y m (t' d) (q d)
    exact z.same_side y s f (neg_ne_zero.mpr one_ne_zero) r l d
  exact e.overlap z m w a b u.touch v.touch

theorem GraphAt.strict (w : GraphAt C A a b g) (m : A ∈ C)
    (r : Rich J C) (f : Faithful J) (u : ConvexNear g (shear a b A).1) :
    StrictNear g (shear a b A).1 := by
  obtain ⟨I,v,q,_⟩ := w.patch m r f
  obtain ⟨l,r,h,c⟩ := u
  obtain ⟨x,y,z,d⟩ := mem_nhds_iff_exists_Ioo_subset.mp (inter_mem v (isOpen_Ioo.mem_nhds h))
  have t : Nonlinear g (Ioo x y) := fun _ a _ b => q _ (d a).1 _ (d b).1
  exact ⟨x,y,z,t.strict (c.subset (d.trans inter_subset_right) (convex_Ioo x y))⟩

end
end Tame.Angle
end

/-! ## Intrexagon.AngularBarrier -/
section

/-! # All contacts of a tight barrier lie in the ordinary sparse set -/
namespace Tame.Angle
open Set Filter Topology Placed Chord Support
noncomputable section

variable {J : Camera} {K : Knot} {p t a b c d i j k x y z u v w r : ℝ} {F : Set ℝ} {A B : Pt}
  {H U : Set Pt}
open Graph
namespace Axis
variable {F : Axis} {σ : ℝ}
open Engulf
variable {S R' : Set ℝ} {m : ℝ}

theorem tighten (r : F.σ = 1) (d : Level.Bond J K p i j)
    (l : S ∈ 𝓝 i) (u : R' ∈ 𝓝 j) (n : 0 ≤ m) (o : (proj J K p i).2 ≠ 0)
    (h : ∀ x ∈ S, ∀ y ∈ R', front J K p x ∧ front J K p y ∧
      alt J K p x < alt J K p y ∧ ConeBound (look J F.a F.b) K p m x y) :
    ∃ U, Side U (proj J K p i) ∧ F.Descends U ∧
      (∀ᶠ x in 𝓝 i, proj J K p x ∈ closure U) ∧
      (∀ᶠ y in 𝓝 j, proj J K p y ∉ U ∧
        (proj J K p y ∈ closure U → proj J K p y ∈ weak J K p (ordinary J K p))) := by
  have y := (d.low.near tendsto_const_nhds tendsto_id).2.2.snd_nhds.eventually_ne o
  obtain ⟨a,va,k⟩ := inner_box (inter_mem l y)
  obtain ⟨b,vb,z⟩ := inner_box u
  have e (x) (mx : x ∈ Graph.times a) (y) (my : y ∈ Graph.times b) :=
    h x (interior_subset (k mx)).1 y (interior_subset (z my))
  let A := proj J K p '' Graph.times a
  let B := proj J K p '' Graph.times b
  let H := shear F.a F.b
  have ma := mem_of_mem_nhds va
  have mb := mem_of_mem_nhds vb
  have ca : IsCompact A := isCompact_Icc.image_of_continuousOn (f := proj J K p)
    (fun _ m => (show ContinuousAt (proj J K p) _ from
      ((e _ m j mb).1.near tendsto_const_nhds tendsto_id).2.2).continuousWithinAt)
  have cb : IsCompact B := isCompact_Icc.image_of_continuousOn (f := proj J K p)
    (fun _ m => (show ContinuousAt (proj J K p) _ from
      ((e i ma _ m).2.1.near tendsto_const_nhds tendsto_id).2.2).continuousWithinAt)
  have ax : proj J K p i ∈ A := mem_image_of_mem _ ma
  have bx : proj J K p i ∈ B := d.same.symm ▸ (show proj J K p j ∈ B from mem_image_of_mem _ mb)
  have c : Cone (H '' A) (H '' B) m := by
    rintro _ ⟨_,⟨x,f,rfl⟩,rfl⟩ _ ⟨_,⟨y,g,rfl⟩,rfl⟩
    simpa only [ConeBound,proj_look] using (e _ f _ g).2.2.2
  obtain ⟨g,q⟩ := c.tight n (lt_add_one _) (ca.image (cont_shear _ _))
    (cb.image (cont_shear _ _)) ⟨_,mem_image_of_mem _ ax⟩ ⟨_,mem_image_of_mem _ bx⟩
  obtain ⟨U,side,t,v,d',eq⟩ := downward r q ax bx
  refine ⟨U,side,t,?_,?_⟩
  · filter_upwards [va] with x m using v (mem_image_of_mem _ m)
  filter_upwards [vb] with y m'
  have b' := mem_image_of_mem (proj J K p) m'
  refine ⟨disjoint_left.mp d' b',?_⟩
  intro k'
  obtain ⟨x,mx,ex⟩ := eq ⟨b',k'⟩
  obtain ⟨fi,fj,lt,_⟩ := e _ mx _ m'
  have vi := mem_interior_iff_mem_nhds.mp (k mx)
  have vj := mem_interior_iff_mem_nhds.mp (z m')
  refine ⟨x,(interior_subset (k mx)).2,y,⟨fi,fj,ex,lt⟩,
    no_full (a := F.a) (m := m) F.nz one_ne_zero ?_,ex⟩
  filter_upwards [(continuous_fst.tendsto (x,y)).eventually (eventually_mem_set.mpr vi),
    (continuous_snd.tendsto (x,y)).eventually (eventually_mem_set.mpr vj)] with w x y
  rw [one_mul]
  exact (h _ x.1 _ y).2.2.2

end Axis
end
end Tame.Angle
end

/-! ## Intrexagon.AngularBlock -/
section

/-! # One opposing side for every lower exterior mark -/
namespace Tame.Angle
open Set Filter Topology Placed Chord Support
noncomputable section

variable {J : Camera} {K : Knot} {p t a b c d i j k x y u v w r s : ℝ} {D F V : Set ℝ}
  {C U : Set Pt}
open Graph Engulf Level
variable {g : ℝ → ℝ} {m : ℝ} {S T' : Set ℝ}

theorem angle_higher (f : Faithful J) (n : depth J K t p < 0)
    (l : Bond J K p t i) : SameAngle J K t p i := by
  apply Central.angle ⟨l.high,l.same.symm⟩ f n
  intro h
  exact l.lt.ne (by simp only [alt,ray,h])

theorem Scene.barrier (s : Scene J K t D C p)
    (d : Bond J K p i j) (w : ¬ OrdinaryFull J K p i j)
    (si : SameAngle J K t p i) (sj : SameAngle J K t p j) (nz : factor J K t p i ≠ 0)
    (u : reciprocal J K t p i < reciprocal J K t p j) :
    ∃ U, Barrier J K t p C j U ∧ ∀ᶠ x in 𝓝 i, proj J K p x ∈ closure U := by
  have c := s.sel.cover
  have same := (si.central s.neg d.low).2
  obtain ⟨x,y,m,S,T',n,h⟩ := persistent s.regular s.neg d w
  obtain ⟨g,q⟩ := h.graph n c (Or.inr si) (Or.inr sj) (s.broad x y n)
  let F : Axis := ⟨x,y,g,1,n,one_ne_zero⟩
  have o : (proj J K p i).2 ≠ 0 := (congrArg Prod.snd same).trans_ne s.off
  obtain ⟨U,f,k,e,b⟩ := Axis.tighten (F := F) rfl d h.left h.right h.nonneg o
    (h.keep.self_of_nhdsWithin s.mem).2
  rw [same,center s.neg] at f
  obtain ⟨_,sign,res⟩ := h.sides q c si sj d
  refine ⟨U,⟨f,reaches_side c si d.low nz e,b,F,q,k,?_,?_⟩,e⟩
  · simpa only [Axis.PlacedOn,F,mul_one] using sign
  intro on
  have o := (res (Or.inr on)).resolve_right fun r => u.not_gt r.1
  rw [proj_look] at o
  simpa only [Axis.Curved,F,one_mul] using q.strict s.angle s.view.rich s.view.faithful o.2

theorem Barrier.union {Y : Set (Set Pt)} (fin : Y.Finite) (ne : Y.Nonempty)
    (k : ∀ U ∈ Y, Barrier J K t p C j U) (m : proj J K t p ∈ C)
    (s : SameAngle J K t p j) (f : front J K p j) :
    Side (⋃₀ Y) (proj J K t p) ∧
      ∀ᶠ y in 𝓝 j, proj J K p y ∉ ⋃₀ Y ∧
        (proj J K p y ∈ closure (⋃₀ Y) → proj J K p y ∈ weak J K p (ordinary J K p)) := by
  obtain ⟨U,u⟩ := ne
  refine ⟨Side.star fin (fun _ v => (k _ v).1) u
    (fun _ v => (k _ u).overlap (k _ v) m s f),?_⟩
  have v := (eventually_all_finite fin).mpr (fun U u => (k U u).2.2.1)
  filter_upwards [v] with x y
  constructor
  · rintro ⟨V,a,b⟩
    exact (y V a).1 b
  rw [fin.closure_sUnion]
  intro s
  obtain ⟨V,a,b⟩ := mem_iUnion₂.mp s
  exact (y V a).2 b

end
end Tame.Angle
end

/-! ## Intrexagon.AngularMotion -/
section

/-! # Low middle order when both cuts project to the central point -/
namespace Tame.Angle
open Set Filter Topology Placed Chord Support
noncomputable section

variable {J : Camera} {K : Knot} {p t a b c d i j k x y z u v w r s L R : ℝ} {D E V : Set ℝ}
  {A : Pt} {C U : Set Pt}
open Level Graph Engulf
variable {l : ℝ}

theorem Scene.cover_barriers (s : Scene J K t D C p)
    (c : IsCompact E) (n : E.Nonempty)
    (si : SameAngle J K t p i) (fi : front J K p i)
    (w : ∀ j ∈ E, ∃ U, Barrier J K t p C i U ∧ ∀ᶠ x in 𝓝 j, proj J K p x ∈ closure U) :
    ∃ U, Side U (proj J K p t) ∧ (∀ j ∈ E, ∀ᶠ x in 𝓝 j, proj J K p x ∈ closure U) ∧
      ∀ᶠ x in 𝓝 i, proj J K p x ∉ U ∧
        (proj J K p x ∈ closure U → proj J K p x ∈ weak J K p (ordinary J K p)) := by
  let A := fun U => interior (proj J K p ⁻¹' closure U)
  obtain ⟨Z,sub,fin,cov⟩ := c.elim_finite_subcover_image
    (b := {U | Barrier J K t p C i U}) (c := A) (fun _ _ => isOpen_interior) (by
      intro j h
      obtain ⟨U,u,e⟩ := w j h
      exact mem_iUnion₂.mpr ⟨U,u,mem_interior_iff_mem_nhds.mpr e⟩)
  obtain ⟨U,m,_⟩ := mem_iUnion₂.mp (cov n.choose_spec)
  obtain ⟨side,edge⟩ := Barrier.union fin ⟨U,m⟩ (fun _ v => sub v) s.angle si fi
  rw [← center s.neg] at side
  refine ⟨_,side,?_,edge⟩
  intro j mj
  obtain ⟨V,y,a⟩ := mem_iUnion₂.mp (cov mj)
  exact (eventually_iff.mpr (mem_interior_iff_mem_nhds.mp a)).mono fun _ e =>
    closure_mono (subset_sUnion_of_mem y) e

theorem Scene.compact_barrier (s : Scene J K t D C p)
    (c : IsCompact E) (n : E.Nonempty)
    (w : ∀ j ∈ E, Bond J K p t j ∧ Bond J K p j i ∧ ¬ OrdinaryFull J K p j i) :
    ∃ U, Side U (proj J K p t) ∧ (∀ j ∈ E, ∀ᶠ x in 𝓝 j, proj J K p x ∈ closure U) ∧
      ∀ᶠ x in 𝓝 i, proj J K p x ∉ U ∧
        (proj J K p x ∈ closure U → proj J K p x ∈ weak J K p (ordinary J K p)) := by
  have ta (j) (v : j ∈ E) : Bond J K p t i := by
    obtain ⟨a,e,_⟩ := w j v
    exact ⟨a.low,e.high,a.same.trans e.same,a.lt.trans e.lt⟩
  have u := ta _ n.choose_spec
  have si := angle_higher s.world.faithful s.neg u
  refine s.cover_barriers c n si u.high ?_
  intro j v
  obtain ⟨a,d,b⟩ := w j v
  exact s.barrier d b (angle_higher s.world.faithful s.neg a) si
    (factor_negative s.neg a.high a.lt).ne (reciprocal_lt s.neg a.high d.high a.lt d.lt)

def Above (J : Camera) (K : Knot) (p L t R : ℝ) :=
  ∀ i ∈ Icc L R, i ≠ t → proj J K p i = proj J K p t → alt J K p t < alt J K p i

theorem Scene.middle (s : Scene J K t D C p) (h : OrdArc J K p L t R)
    (ll : L < l) (lt : l < t) (tr : t < r) (rr : r < R)
    (u : proj J K p l = proj J K p t) (v : proj J K p r = proj J K p t)
    (a : Above J K p L t R) (w : WeakMiddle J K p .plane L l r R)
    (g : ∀ e ∈ ({l,r} : Set ℝ), ∀ i ∈ Ioo l r, Force J K p e i → Protected J K p e i) :
    Movable J K p L l r R := by
  have f := h.frame ll (lt.trans tr) rr
  have b := (h.prepare s.dust f w).toMiddleData
  have q : (Chord.image J K p r).2 = (Chord.image J K p l).2 := v.trans u.symm
  apply f.movable
  apply b.solo_low q
  intro i mi y d
  apply b.solo_gap q s.dust.sparse mi y d
  intro E c n e
  suffices z : ∀ j ∈ E, Bond J K p t j ∧ Bond J K p j i ∧ ¬ OrdinaryFull J K p j i by
    have res := s.compact_barrier c n z
    rw [← u] at res
    exact res
  intro j mj
  obtain ⟨ex,eq,k⟩ := e j mj
  have ne : j ≠ t := by
    rintro rfl
    exact ex.elim (fun m => lt.not_ge m.2) (fun m => tr.not_ge m.1)
  have rj := f.exterior ex
  have same : proj J K p j = proj J K p t := eq.trans u
  have tj : Bond J K p t j := ⟨h.live _ ⟨h.lt.le,h.tr.le⟩,h.live _ rj,same.symm,a _ rj ne same⟩
  have ji : Bond J K p j i :=
    ⟨tj.high,h.live _ (f.pieces.first mi),eq.trans y.symm,k⟩
  refine ⟨tj,ji,fun full => ?_⟩
  have cut : j ∈ ({l,r}: Set ℝ) → False := fun m =>
    s.unprotected ji tj (g _ m _ mi ⟨ji,full⟩)
  have wing : j ∈ wings L l r R := ex.imp
    (fun m => ⟨m.1,m.2.lt_of_ne (fun e => cut (Or.inl e))⟩)
    (fun m => ⟨m.1.lt_of_ne (fun e => cut (Or.inr e.symm)),m.2⟩)
  have z := h.off _ (f.pieces.first mi)
  have only : OnlyWeak J K p .plane j i := wing.elim ((w i mi).1 j) ((w i mi).2 j)
  exact only (fun m => z (m.1.resolve_right (by rintro ⟨⟩))) ji full

end
end Tame.Angle
end

/-! ## Intrexagon.AngularSecant -/
section

/-! # Uniform cone bounds from the convexity of a common angular graph -/
namespace Tame.Angle
open Set Filter Topology Placed Chord Support
noncomputable section

variable {p a c d x y z u v w r : ℝ} {I : Set ℝ}
open Graph AffineMap
variable {g : ℝ → ℝ} {α β : ℝ} {M : NNReal}

theorem secant_pos (lip : LipschitzWith M g) (curve : ConvexOn ℝ I g)
    (m : p ∈ I) (v : y ∈ I) (x : ℝ) (pos : 0 < β) (lt : β < α) :
    α*(g x-g p) - β*(g y-g p) ≤ (M:ℝ)*|α*(x-p)-β*(y-p)| := by
  have a := pos.trans lt
  have s := (div_pos pos a).le
  have t := sub_nonneg.mpr ((div_le_one a).mpr lt.le)
  have c : g (lineMap p y (β/α)) ≤ lineMap (g p) (g y) (β/α) := by
    rw [lineMap_apply_module,lineMap_apply_module]
    exact curve.2 m v t s (sub_add_cancel _ _)
  have d := lip.dist_le_mul x (lineMap p y (β/α))
  rw [Real.dist_eq,Real.dist_eq] at d
  rw [← scaled_line a.ne',← scaled_line a.ne',abs_mul,abs_of_pos a,mul_left_comm (M:ℝ)]
  exact mul_le_mul_of_nonneg_left ((sub_le_sub_left c _).trans ((le_abs_self _).trans d)) a.le

theorem secant (lip : LipschitzWith M g) (curve : ConvexOn ℝ I g)
    (m : p ∈ I) (u : x ∈ I) (v : y ∈ I) (h : 0 < β ∨ α < 0) (lt : β < α) :
    α*(g x-g p) - β*(g y-g p) ≤ (M:ℝ)*|α*(x-p)-β*(y-p)| := by
  rcases h with pos|neg
  · exact secant_pos lip curve m v x pos lt
  have e := secant_pos lip curve m u y (neg_pos.mpr neg) (neg_lt_neg lt)
  simpa only [neg_mul,sub_neg_eq_add,neg_add_eq_sub] using e

end
end Tame.Angle
end

/-! ## Intrexagon.AngularComparison -/
section

/-! # The two sides of the convex envelope cannot make a full pair -/
namespace Tame.Angle
open Set Filter Topology Placed Chord Support
noncomputable section

variable {J : Camera} {K : Knot} {p t a b c d i j k x y u v w r s : ℝ} {F W : Set ℝ}
  {C : Set Pt}
open Graph
namespace Axis
variable {F : Axis} {σ : ℝ}
open Level

theorem Shows.on_side (h : F.Shows C (proj J K t p))
    (m : SameAngle J K t p i) (u : OnCone J K t C i) (σ : ℝ) :
    F.PlacedOn J K t p i σ := by
  filter_upwards [(GraphAt.on_cone h m).mp u] with y s
  rw [s,sub_self,mul_zero]

theorem Shows.comparison (h : F.Shows C (proj J K t p))
    (a : proj J K t p ∈ C) (c : F.Curved (proj J K t p))
    (n : depth J K t p < 0) (si : SameAngle J K t p i) (sj : SameAngle J K t p j)
    (b : Bond J K p i j)
    (sign : 0 < factor J K t p j ∨ factor J K t p i < 0)
    (l : F.PlacedOn J K t p i 1) (r : F.PlacedOn J K t p j (-1)) :
    ¬ OrdinaryFull J K p i j := by
  let W := look J F.a F.b
  let f := fun x => F.σ*F.g x
  obtain ⟨m,hm⟩ := GraphAt.lip h
  let M := ‖F.σ‖₊ * m
  have lip : LipschitzWith M f := (lipschitzWith_smul F.σ).comp hm
  have curve : StrictNear f (proj W K t p).1 := by dsimp [W]; rw [proj_look]; exact c
  obtain ⟨u,v,q,g⟩ := curve.convex
  have center : F.g (proj W K t p).1 = (proj W K t p).2 := by
    dsimp [W]; rw [proj_look]; exact (GraphAt.graph h).self_of_nhdsWithin a
  have near {i : ℝ} (m : SameAngle J K t p i) (d : front J K p i) :
      ∀ᶠ x in 𝓝 i, depth W K t x ≠ 0 ∧ front W K p x ∧ (proj W K t x).1 ∈ Ioo u v := by
    have k := (same_look F.a F.nz).mpr m
    have ct : Tendsto (proj W K t) (𝓝 i) (𝓝 (proj W K t p)) := k.2 ▸ angle_ct k.1
    exact ((depth_ct W K t).continuousAt.eventually_ne k.1).and
      (((show front W K p i from d).near tendsto_const_nhds tendsto_id).1.and
      (ct.fst_nhds.eventually (isOpen_Ioo.mem_nhds q)))
  have pi : Tendsto Prod.fst (𝓝 (i,j)) (𝓝 i) := continuous_fst.tendsto _
  have pj : Tendsto Prod.snd (𝓝 (i,j)) (𝓝 j) := continuous_snd.tendsto _
  have fi := factor_cont tendsto_const_nhds pi b.low t
  have fj := factor_cont tendsto_const_nhds pj b.high t
  have ps : ∀ᶠ w : ℝ × ℝ in 𝓝 (i,j),
      0 < factor W K t p w.2 ∨ factor W K t p w.1 < 0 :=
    sign.elim (fun u => (fj.eventually (lt_mem_nhds u)).mono fun _ a => Or.inl a)
      (fun u => (fi.eventually (gt_mem_nhds u)).mono fun _ a => Or.inr a)
  apply no_full (m:=(M:ℝ)) F.nz F.sign
  filter_upwards [pi.eventually (near si b.low),pj.eventually (near sj b.high),
    pi.eventually l,pj.eventually r,ps,fj.eventually_lt fi (factor_lt n b.low b.high b.lt)]
    with w ⟨xi,yi,x⟩ ⟨xj,yj,y⟩ ll rr s lt
  have k := secant lip g q x y s (show factor W K t p w.2 < factor W K t p w.1 from lt)
  change 1*F.σ*factor W K t p w.1*((proj W K t w.1).2 - F.g (proj W K t w.1).1) ≤ 0 at ll
  change -1*F.σ*factor W K t p w.2*((proj W K t w.2).2 - F.g (proj W K t w.2).1) ≤ 0 at rr
  dsimp only [f] at k
  rw [center] at k
  rw [read (show depth W K t p ≠ 0 from n.ne) xi yi,read (show depth W K t p ≠ 0 from n.ne) xj yj]
  simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,Prod.fst_sub,Prod.snd_sub,
    smul_eq_mul,add_sub_add_left_eq_sub]
  linarith only [ll,rr,k]

end Axis
end
end Tame.Angle
end

/-! ## Intrexagon.AngularQuiet -/
section

/-! # Locally, a central full pair has a member full with the center -/
namespace Tame.Angle
open Set Filter Topology Placed Chord Support
noncomputable section

variable {J : Camera} {K : Knot} {p t a b c d i j k x y z u v w s L R : ℝ} {D F V W : Set ℝ}
  {C : Set Pt}
open Graph Level

theorem factor_above (n : depth J K t p < 0) (fi : front J K p i) :
    alt J K p t < alt J K p i ↔ depth J K t i < 0 := by
  rw [alt,alt,inv_lt_inv₀ (faces.mpr n) fi,depth_change J K t,depth_change J K t,depth_self,
    sub_lt_sub_iff_right]

theorem Scene.orientation (s : Scene J K t D C p)
    (b : Bond J K p t i) (w : ¬ OrdinaryFull J K p t i) :
    ∃ F : Axis, F.Shows C (proj J K t p) ∧ F.Curved (proj J K t p) ∧
      F.PlacedOn J K t p i (-1) ∧
      ∀ᶠ j in 𝓝 t, SameAngle J K t p j → F.PlacedOn J K t p j 1 := by
  obtain ⟨_,a,d,σ,g,e,h,c,b,k⟩ := weak_central s.sel (angle_higher s.world.faithful s.neg b)
    (Or.inl ⟨b,w⟩)
  have n : σ ≠ 0 := by rcases e with rfl|rfl <;> norm_num
  rw [proj_look] at c
  exact ⟨⟨a,d,g,σ,h.nz,n⟩,h,c,by simpa only [Axis.PlacedOn,neg_one_mul] using b,
    by simpa only [Axis.PlacedOn,one_mul] using k⟩

/-- One oriented chart puts all nearby upper returns on one side.
Every weak upper return there lies on the cone itself. -/
theorem Scene.weak_axis (s : Scene J K t D C p)
    (w : ∃ i, Bond J K p t i ∧ ¬ OrdinaryFull J K p t i) :
    ∃ F : Axis, F.Shows C (proj J K t p) ∧ F.Curved (proj J K t p) ∧
      ∃ W ∈ 𝓝 t, ∀ i ∈ W, Bond J K p t i →
        F.PlacedOn J K t p i 1 ∧ (¬ OrdinaryFull J K p t i → OnCone J K t C i) := by
  obtain ⟨i,b,y⟩ := w
  obtain ⟨F,f,c,_,k⟩ := s.orientation b y
  refine ⟨F,f,c,_,k,?_⟩
  intro j m d
  have u := angle_higher s.world.faithful s.neg d
  refine ⟨m u,fun n => ?_⟩
  obtain ⟨G,g,e,v,_⟩ := s.orientation d n
  exact f.opposite g u d.high one_ne_zero (m u) v (f.curved g s.angle c e) s.angle

theorem Scene.pairwise (s : Scene J K t D C p) :
    ∃ W ∈ 𝓝 t, ∀ i ∈ W, ∀ j ∈ W, Bond J K p t i → Bond J K p t j →
      Force J K p i j → Force J K p t j := by
  by_cases any : ∃ i, Bond J K p t i ∧ ¬ OrdinaryFull J K p t i
  · obtain ⟨F,f,c,W,k,on⟩ := s.weak_axis any
    refine ⟨W,k,fun i mi j mj a b h => ⟨b,?_⟩⟩
    by_contra n
    have u := angle_higher s.world.faithful s.neg a
    have z := angle_higher s.world.faithful s.neg b
    exact f.comparison s.angle c s.neg u z h.1 (Or.inr (factor_negative s.neg a.high a.lt))
      (on i mi a).1 (f.on_side z ((on j mj b).2 n) (-1)) h.2
  exact ⟨Set.univ,univ_mem,fun _ _ j _ _ b _ => ⟨b,by_contra fun v => any ⟨j,b,v⟩⟩⟩

structure UpperArc (J : Camera) (K : Knot) (p L t R : ℝ) : Prop extends OrdArc J K p L t R where
  above : Above J K p L t R
  active : ∀ i ∈ Icc L R, ∀ j ∈ Icc L R, ActivePair J K p i j →
    proj J K p i = proj J K p t → Force J K p t i ∨ Force J K p t j

theorem Scene.higher_arc (s : Scene J K t D C p) (h : Higher J K t p) (v : V ∈ 𝓝 t) :
    ∃ L R, UpperArc J K p L t R ∧ Icc L R ⊆ V := by
  obtain ⟨W,m,y⟩ := s.pairwise
  obtain ⟨L,R,d,q⟩ := s.around (inter_mem v (inter_mem m h))
  have z : Above J K p L t R := by
    intro i mi ne e
    have k : Central J K t p i := ⟨d.live _ mi,e⟩
    exact (factor_above s.neg k.1).mpr ((q mi).2.2 ((k.either s.world.faithful s.neg s.time
      ⟨by linarith [d.pl,mi.1],mi.2.trans_lt d.rp⟩).resolve_left ne))
  have bond {i} (mi : i ∈ Icc L R) (u : proj J K p i = proj J K p t) (n : i ≠ t) :
      Bond J K p t i := ⟨faces.mpr s.neg,d.live _ mi,u.symm,z i mi n u⟩
  have run {i j} (mi : i ∈ Icc L R) (mj : j ∈ Icc L R)
      (u : proj J K p i = proj J K p t) (f : Force J K p i j) :
      Force J K p t i ∨ Force J K p t j := by
    by_cases e : i = t
    · exact Or.inr (e ▸ f)
    have a := bond mi u e
    have n : j ≠ t := fun p => (a.lt.trans f.1.lt).ne (congrArg _ p.symm)
    exact Or.inr (y i (q mi).2.1 j (q mj).2.1 a (bond mj (f.1.same.symm.trans u) n) f)
  refine ⟨L,R,⟨d,z,?_⟩,fun _ x => (q x).1⟩
  rintro i mi j mj (b|f) e
  · exact (run mj mi (b.bond.same.trans e) ⟨b.bond,b.ordinary (d.off _ mi)⟩).symm
  exact run mi mj e ⟨f.bond,f.ordinary (d.off _ mj)⟩

end
end Tame.Angle
end

/-! ## Intrexagon.AngularSpans -/
section

/-! # A neighborhood of each matched angular mark projects to a spanning set -/
namespace Tame.Angle
open Set Filter Topology Placed Chord Support
noncomputable section

variable {J : Camera} {K : Knot} {p t a b c d i j k x y z u v w r s L : ℝ} {D E V : Set ℝ}
  {A B : Pt} {C H : Set Pt}
open Graph Level

theorem Scene.spanning (s : Scene J K t D C p) (h : Convex ℝ H) (a : proj J K t p ∈ H)
    (hit : ∀ᶠ B in 𝓝[C] (proj J K t p), ∃ c : ℝ, c ≠ 0 ∧
      proj J K t p + c • (B-proj J K t p) ∈ H) : (interior H).Nonempty := by
  obtain ⟨V,o,e,q⟩ := mem_nhdsWithin.mp hit
  obtain ⟨U,l,_,r⟩ := s.view.rich V o ⟨_,e,s.angle⟩
  obtain ⟨X,x,Y,y,z⟩ := r.pair s.view.faithful (proj J K t p)
  obtain ⟨c,na,u⟩ := q (l x)
  obtain ⟨b,nb,v⟩ := q (l y)
  refine Section.triangle h a u v ?_
  convert mul_ne_zero (mul_ne_zero na nb) z using 1
  simp only [det,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]; ring

theorem Scene.thick (s : Scene J K t D C p)
    (m : SameAngle J K t p i) (f : front J K p i)
    (h : Convex ℝ H) (g : ∀ᶠ x in 𝓝 i, proj J K p x ∈ H) :
    (interior H).Nonempty := by
  have hit : ∀ᶠ B in 𝓝[C] (proj J K t p), ∃ a : ℝ, a ≠ 0 ∧
      proj J K t p + a • (B-proj J K t p) ∈ H := by
    filter_upwards [s.sel.cover.others m (inter_mem g (f.near tendsto_const_nhds tendsto_id).1)]
      with B ⟨x,⟨u,v⟩,d,k⟩
    exact ⟨factor J K t p x,mul_ne_zero d v.pos.ne',by rw [← k,← read s.neg.ne d v]; exact u⟩
  have e := (m.central s.neg f).2.trans (center s.neg)
  exact s.spanning h (e ▸ g.self_of_nhds) hit

theorem Scene.protect (s : Scene J K t D C p)
    (a : Bond J K p t i) (b : Bond J K p i j)
    (m : j ∈ Ioo x y) (u : CoveredSide J K p (Icc x y) E)
    (e : E ∈ 𝓝[>] i ∨ E ∈ 𝓝[<] i) :
    Protected J K p i j := by
  obtain ⟨r,s₀,z⟩ := exists_between b.lt
  have w : ∀ᶠ k in 𝓝 j, k ∈ Ioo x y ∧ r < alt J K p k :=
    (eventually_mem_set.mpr (isOpen_Ioo.mem_nhds m)).and ((alt_ct b.high).eventually (lt_mem_nhds z))
  obtain ⟨v,q,_,mem,l⟩ := exists_Icc_mem_subset_of_mem_nhds w
  have ⟨vj,jq⟩ := Icc_mem_nhds_iff.mp mem
  have g : ∀ᶠ k in 𝓝 j, proj J K p k ∈ body J K p v q :=
    (eventually_mem_set.mpr mem).mono fun _ p => in_body _ _ _ p
  have f := angle_higher s.world.faithful s.neg
    (show Bond J K p t j from ⟨a.low,b.high,a.same.trans b.same,a.lt.trans b.lt⟩)
  refine ⟨_,convex_convexHull ℝ _,s.thick f b.high (convex_convexHull ℝ _) g,g,?_⟩
  have safe : ∀ᶠ k in 𝓝 i, k ∈ E → proj J K p k ∉ interior (body J K p v q) := by
    filter_upwards [(alt_ct b.low).eventually (gt_mem_nhds s₀)] with k l' h
    exact u _ _ (vj.trans jq) (fun _ y => Ioo_subset_Icc_self (l y).1) k h
      (fun _ y => l'.trans (l y).2)
  exact e.imp (fun m => (eventually_mem_set.mpr m).mp (safe.filter_mono nhdsWithin_le_nhds))
    (fun m => (eventually_mem_set.mpr m).mp (safe.filter_mono nhdsWithin_le_nhds))

end
end Tame.Angle
end

/-! ## Intrexagon.AngularFirst -/
section

/-! # The extremal forward straddler with a left cut full with the center -/
namespace Tame.Angle
open Set Filter Topology Placed Chord Support
noncomputable section

variable {J : Camera} {K : Knot} {p t a b c i j k x y z u w r s L R : ℝ}
open Graph Level
variable {l : ℝ}

theorem UpperArc.no_lower (s : UpperArc J K p L t R)
    (m : i ∈ Icc L R) (ne : i ≠ t) (b : Bond J K p i t) : False :=
  (s.above _ m ne b.same).not_gt b.lt

theorem UpperArc.Fcompact (s : UpperArc J K p L t R) (lt : l < t) :
    IsCompact (Fset J K p .plane L l t R) := by
  have sub : Fset J K p .plane L l t R ⊆ Icc L l ×ˢ Icc t R :=
    fun _ u => ⟨u.1,u.2.1.1.le,u.2.1.2⟩
  apply (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset _ sub
  apply isClosed_of_closure_subset
  rintro ⟨i,j⟩ m
  obtain ⟨⟨li,il⟩,⟨tj,jr⟩⟩ := closure_minimal sub (isClosed_Icc.prod isClosed_Icc) m
  have ij := il.trans_lt (lt.trans_le tj)
  have f := s.limitF li ij jr ((near_of_closure m).mono fun _ e => e.2.2)
  refine ⟨⟨li,il⟩,⟨tj.lt_of_ne ?_,jr⟩,f⟩
  intro e
  change t = j at e
  subst j
  exact s.no_lower ⟨li,ij.le.trans jr⟩ (il.trans_lt lt).ne f.bond

theorem UpperArc.first (s : UpperArc J K p L t R) (lt : l < t)
    (hit : (Fset J K p .plane L l t R).Nonempty) :
    ∃ a r, FirstF J K p .plane L l t R a r := by
  have cp := s.Fcompact lt
  obtain ⟨⟨i,r⟩,ir,low⟩ := cp.exists_isMinOn hit continuous_snd.continuousOn
  have cp' := cp.inter_right (isClosed_eq continuous_snd (continuous_const (y := r)))
  obtain ⟨⟨a,u⟩,⟨au,e⟩,min⟩ := cp'.exists_isMinOn ⟨(i,r),ir,rfl⟩ continuous_fst.continuousOn
  change u = r at e
  subst u
  exact ⟨a,r,au,fun x c h => low (a := (x,c)) h,
    fun x h => min (a := (x,r)) ⟨h,rfl⟩⟩

theorem UpperArc.short_weak (s : UpperArc J K p L t R)
    (g : Short J K p .plane L a l t t r R) : WeakMiddle J K p .plane L l r R := by
  apply g.toGuards.ordinary_weak s.toOrdArc
  intro i mi j mj dj
  rcases dj.eq_or_lt with k|k
  · subst j
    exact fun f => s.no_lower ⟨mi.1,(mi.2.trans g.lt).le.trans s.tr.le⟩
      (mi.2.trans g.lt).ne f.bond
  exact g.noF _ (Ico_subset_Icc_self mi) _ ⟨k,mj.2⟩

theorem UpperArc.short_distinct (h : UpperArc J K p L t R)
    (g : Short J K p .plane L a l t t r R)
    (dust : CleanPlane J K p) (ll : L < l) (rr : r < R)
    (ne : proj J K p l ≠ proj J K p r) :
    Inward J K p L l t r R := by
  have frame := h.frame ll (g.lt.trans g.tr) rr
  have w := h.short_weak g
  have s : ShortOrdinary J K p L a l t r R :=
    ⟨h.toTarget,h.core,frame,g.lt,g.tr,g.start,g.al,g.f,g.noF,g.noB,h.bounds,fun _ => ne,
      fun n => ⟨t,⟨g.td,g.gap⟩,g.b.bond,g.b.ordinary n⟩,
      fun _ z => h.no_lower frame.cuts.1 g.lt.ne z.1⟩
  rcases s.ends (.inl (h.off _ frame.cuts.1)) with z|⟨c,u,z⟩
  · exact (frame.movable (finish_ends z (h.prepare dust frame w))).inward g.lt g.tr
  have a := u.frame frame g.lt
  exact ⟨l,⟨le_rfl,g.lt⟩,c,u.inside,a.movable (finish_ends z (h.prepare dust a (u.weak w)))⟩

end
end Tame.Angle
end

/-! ## Intrexagon.AngularTandem -/
section

/-! # The low order with two central cuts -/
namespace Tame.Angle
open Set Filter Topology Placed Chord Support
noncomputable section

variable {J : Camera} {K : Knot} {p t a b i j k x u v r s L R : ℝ} {D : Set ℝ} {B : Pt}
  {C : Set Pt}
open Graph Level
variable {l : ℝ}

theorem Scene.short_same (s : Scene J K t D C p) (h : UpperArc J K p L t R)
    (g : Short J K p .plane L a l t t r R)
    (ll : L < l) (rr : r < R) (eq : proj J K p l = proj J K p r) :
    Movable J K p L l r R := by
  have u := g.b.bond.same.symm
  have v := eq.symm.trans u
  have nl := h.off l ⟨ll.le,g.lt.le.trans h.tr.le⟩
  have nr := h.off r ⟨h.lt.le.trans g.tr.le,rr.le⟩
  have left := h.protect_left h.core ll.le g.lt le_rfl h.tr.le g.b nl
  have right := h.protect_right h.core g.start g.al (g.lt.trans g.tr) rr.le g.f nr
  have br : Bond J K p t r :=
    ⟨g.b.bond.low,g.f.bond.high,v.symm,h.above _ ⟨h.lt.le.trans g.tr.le,rr.le⟩ g.tr.ne' v⟩
  apply s.middle h.toOrdArc ll g.lt g.tr rr u v h.above (h.short_weak g)
  intro x mx i mi b
  rcases mx with e|e
  · subst x
    have it : i < t := by
      rcases lt_trichotomy i t with k|k|k
      · exact k
      · subst i; exact (b.1.lt.not_gt g.b.bond.lt).elim
      exact (g.noF _ (right_mem_Icc.mpr ll.le) _ ⟨k,mi.2⟩
        (b.forward (h.off i ⟨(ll.trans mi.1).le,(mi.2.trans rr).le⟩))).elim
    exact s.protect g.b.bond b.1 ⟨mi.1,it⟩ left (Or.inr (Ico_mem_nhdsLT ll))
  rw [mem_singleton_iff] at e
  subst x
  exact s.protect br b.1 mi right (Or.inl (Ioc_mem_nhdsGT rr))

theorem Scene.pinned (s : Scene J K t D C p) (h : UpperArc J K p L t R)
    (ml : l ∈ Ioo L t) (mr : r ∈ Ioo t R)
    (b : Force J K p t l) (f : Force J K p t r)
    (noB : Missing (StraddleB J K p .plane) L t R)
    (noF : Missing (StraddleF J K p .plane) L t R) :
    Movable J K p L l r R := by
  have nl := h.off l ⟨ml.1.le,ml.2.le.trans h.tr.le⟩
  have nr := h.off r ⟨h.lt.le.trans mr.1.le,mr.2.le⟩
  have left := h.protect_left h.core ml.1.le ml.2 le_rfl h.tr.le (b.B nl) nl
  have right := h.protect_right h.core h.lt.le le_rfl mr.1 mr.2.le (f.forward nr) nr
  have nz (i) (m : i ∈ Ioo l r) := h.off i ⟨(ml.1.trans m.1).le,(m.2.trans mr.2).le⟩
  have lower (i) (mi : i ∈ Icc L R) (ne : i ≠ t) (j) (mj : j ∈ Ioo l r)
      (v : Force J K p i j) : j ≠ t := by
    rintro rfl
    exact h.no_lower mi ne v.1
  apply s.middle h.toOrdArc ml.1 ml.2 mr.1 mr.2 b.1.same.symm f.1.same.symm h.above
  · intro j mj
    constructor
    · intro i mi _ a g
      have it := mi.2.trans ml.2
      rcases (lower _ ⟨mi.1,it.le.trans h.tr.le⟩ it.ne _ mj ⟨a,g⟩).lt_or_gt with k|k
      · exact h.core.guard h.toTarget mi.1 mi.2 mj.1 k h.tr.le a b.1 (nz _ mj) g b.2
      exact noF _ ⟨mi.1,it⟩ _ ⟨k,(mj.2.trans mr.2).le⟩
        ((show Force J K p i j from ⟨a,g⟩).forward (nz _ mj))
    intro i mi _ a g
    have ti := mr.1.trans mi.1
    rcases (lower _ ⟨h.lt.le.trans ti.le,mi.2⟩ ti.ne' _ mj ⟨a,g⟩).lt_or_gt with k|k
    · exact noB _ ⟨(ml.1.trans mj.1).le,k⟩ _ ⟨ti,mi.2⟩
        ((show Force J K p i j from ⟨a,g⟩).B (nz _ mj))
    exact h.core.guard h.toTarget h.lt.le k mj.2 mi.1 mi.2 f.1 a nr f.2 g
  intro e me i m v
  rcases me with q|q
  · subst e
    rcases (lower _ ⟨ml.1.le,ml.2.le.trans h.tr.le⟩ ml.2.ne _ m v).lt_or_gt with k|k
    · exact s.protect b.1 v.1 ⟨m.1,k⟩ left (Or.inr (Ico_mem_nhdsLT ml.1))
    exact (noF _ ⟨ml.1.le,ml.2⟩ _ ⟨k,(m.2.trans mr.2).le⟩ (v.forward (nz _ m))).elim
  rw [mem_singleton_iff] at q
  subst e
  rcases (lower _ ⟨h.lt.le.trans mr.1.le,mr.2.le⟩ mr.1.ne' _ m v).lt_or_gt with k|k
  · exact (noB _ ⟨(ml.1.trans m.1).le,k⟩ _ ⟨mr.1,mr.2.le⟩ (v.B (nz _ m))).elim
  exact s.protect f.1 v.1 ⟨k,m.2⟩ right (Or.inl (Ioc_mem_nhdsGT mr.2))

end
end Tame.Angle
end

/-! ## Intrexagon.AngularAcross -/
section

/-! # Full returns on both sides or opposed by a straddler -/
namespace Tame.Angle
open Set Filter Topology Placed Chord Support
noncomputable section

variable {J : Camera} {K : Knot} {p t a b d i j x y z u v w r s L R : ℝ} {D E : Set ℝ} {B : Pt}
  {C : Set Pt}
open Graph Level
variable {l : ℝ}

def FullLeft (J : Camera) (K : Knot) (t p : ℝ) :=
  ∃ᶠ i in 𝓝[<] t, Force J K p t i
def FullRight (J : Camera) (K : Knot) (t p : ℝ) :=
  ∃ᶠ i in 𝓝[>] t, Force J K p t i

theorem Higher.back (h : Higher J K t p) : Higher J K.back (backwards t) (-p) := by
  filter_upwards [(back_tendsto t).eventually h] with i m a
  simp only [SameAngle,depth,reverse_sight,reverse_view,neg_neg] at a ⊢
  have e : K.curve (backwards i) = K.curve (-i) := by rw [← View.reverse_curve]; rfl
  simp only [SameAngle,depth,proj,alt,ray,e] at m
  exact m a

theorem FullRight.back (h : FullRight J K t p) : FullLeft J K.back (backwards t) (-p) :=
  (back_nhds t).1.frequently (h.mono fun _ v => ⟨v.1.back,ordinary_back v.2⟩)

theorem FullLeft.back (h : FullLeft J K t p) : FullRight J K.back (backwards t) (-p) :=
  (back_nhds t).2.frequently (h.mono fun _ v => ⟨v.1.back,ordinary_back v.2⟩)

theorem Scene.opposed (s : Scene J K t D C p) (up : Higher J K t p)
    (hi : FullLeft J K t p) (f : Across t (StraddleF J K p .plane)) : View.BoxAt K t := by
  obtain ⟨L,R,h,_⟩ := s.higher_arc up univ_mem
  apply h.inward
  intro u ut w tw
  obtain ⟨i,⟨mi,it⟩,j,⟨tj,jm⟩,g⟩ := f _ (max_lt h.lt ut) _ (lt_min h.tr tw)
  obtain ⟨l,⟨il,lt⟩,high⟩ := frequently_iff.mp hi (Ioo_mem_nhdsLT it)
  have lm := mi.trans il
  have ij : (i,j) ∈ Fset J K p .plane L l t R :=
    ⟨⟨(max_lt_iff.mp mi).1.le,il.le⟩,⟨tj,(lt_min_iff.mp jm).1.le⟩,g⟩
  obtain ⟨a,r,first⟩ := h.first lt ⟨_,ij⟩
  obtain ⟨⟨la,al⟩,⟨tr,rr⟩,q⟩ := first.mem
  have rm := (first.first _ _ ij).trans_lt jm
  have ll := (max_lt_iff.mp lm).1
  have rr' := (lt_min_iff.mp rm).1
  by_cases non : ∀ x ∈ Ico l t, ∀ y ∈ Icc r R, ¬ StraddleB J K p .plane x y
  · have v : Short J K p .plane L a l t t r R :=
      ⟨⟨la,al,lt,le_rfl,tr,h.tr.le,rr,high.B (h.off _ ⟨ll.le,lt.le.trans h.tr.le⟩),q⟩,
        tr,first.before,non⟩
    refine ⟨l,⟨lm,lt⟩,r,⟨tr,rm⟩,?_⟩
    rcases eq_or_ne (proj J K p l) (proj J K p r) with e|n
    · exact (s.short_same h v ll rr' e).inward lt tr
    exact h.short_distinct v s.dust ll rr' n
  push Not at non
  obtain ⟨x,⟨lx,xt⟩,y,⟨ry,yr⟩,b⟩ := non
  have v : Covered J K p .plane L x t r R :=
    ⟨a,y,⟨la,al.trans lx,xt,tr.le.trans ry,tr,yr,rr,b,q⟩,ry⟩
  exact ⟨x,⟨lm.trans_le lx,xt⟩,r,⟨tr,rm⟩,
    (v.off_level h.toOrdArc s.dust (ll.trans_le lx) rr').inward xt tr⟩

theorem Scene.both_full (s : Scene J K t D C p)
    (b : Scene J K.back (backwards t) E C (-p)) (up : Higher J K t p)
    (x : FullLeft J K t p) (y : FullRight J K t p) : View.BoxAt K t := by
  by_cases hf : Across t (StraddleF J K p .plane)
  · exact s.opposed up x hf
  by_cases hb : Across t (StraddleB J K p .plane)
  · exact View.box_back_iff.mp (b.opposed up.back y.back hb.back_B)
  obtain ⟨a,at',d,td,m⟩ := missing_of_not_across hf
  obtain ⟨a',at'',d',td',m'⟩ := missing_of_not_across hb
  obtain ⟨L,R,h,q⟩ := s.higher_arc up (inter_mem (Ioo_mem_nhds at' td) (Ioo_mem_nhds at'' td'))
  have lo := q (left_mem_Icc.mpr (h.lt.trans h.tr).le)
  have hi := q (right_mem_Icc.mpr (h.lt.trans h.tr).le)
  apply h.inward
  intro u ut w tw
  obtain ⟨l,ml,v⟩ := frequently_iff.mp x (Ioo_mem_nhdsLT (max_lt h.lt ut))
  obtain ⟨r,mr,z⟩ := frequently_iff.mp y (Ioo_mem_nhdsGT (lt_min h.tr tw))
  refine ⟨l,ml,r,mr,(s.pinned h ⟨(max_lt_iff.mp ml.1).1,ml.2⟩
    ⟨mr.1,(lt_min_iff.mp mr.2).1⟩ v z ?_ ?_).inward ml.2 mr.1⟩
  · exact fun _ i _ j => m' _ ⟨lo.2.1.trans_le i.1,i.2⟩ _ ⟨j.1,j.2.trans_lt hi.2.2⟩
  exact fun _ i _ j => m _ ⟨lo.1.1.trans_le i.1,i.2⟩ _ ⟨j.1,j.2.trans_lt hi.1.2⟩

end
end Tame.Angle
end

/-! ## Intrexagon.AngularRigidity -/
section

/-! # Equality in the secant comparison fixes the central projection -/
namespace Tame.Angle
open Set Filter Topology Placed Chord Support
noncomputable section

variable {p t a b d i j k x y z u v w r : ℝ} {I F : Set ℝ} {A : Pt} {C : Set Pt}
open Graph
namespace Axis
variable {F G : Axis} {X Y : Pt}

theorem gap_zero (F : Axis) (X : Pt) :
    F.gap X = 0 ↔ F.g (shear F.a F.b X).1 = (shear F.a F.b X).2 := by
  rw [gap,div_eq_zero_iff,or_iff_left F.sign,sub_eq_zero,eq_comm]

theorem add_gap (F : Axis) (X : Pt) (r : ℝ) :
    F.gap (X+r • F.axis) = F.gap X + r := by
  rw [gap,gap,translate,axis,up _ F.nz]
  simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,mul_zero,add_zero]
  rw [add_sub_right_comm,add_div,mul_div_cancel_right₀ _ F.sign]

theorem Shows.compatible (h : F.Shows C A) (g : G.Shows C A) (w : F.Agrees G C A)
    (m : A ∈ C) :
    ∀ᶠ X in 𝓝 A, F.gap X ≤ 0 → G.gap X ≤ 0 ∧ (G.gap X = 0 → F.gap X = 0) := by
  have p : ∀ᶠ X in 𝓝 A, 0 ≤ F.gap X * G.gap X := by
    by_contra t
    refine w.not_flip h m (h.agree (G:=G.flip) g ((not_eventually.mp t).mono ?_))
    intro X u
    simpa only [gap,flip,div_neg,mul_neg,neg_pos] using (neg_pos.mpr (lt_of_not_ge u))
  have k (F G : Axis) (a : F.Shows C A) (b : G.Shows C A) :
      ∀ᶠ X in 𝓝 A, F.gap X = 0 → G.gap X = 0 := by
    filter_upwards [a.round.eventually (GraphAt.graph b)] with X y e
    rw [F.round_fix ((gap_zero _ _).mp e)] at y
    exact (gap_zero _ _).mpr y
  filter_upwards [p,k F G h g,k G F g h] with X v a b l
  refine ⟨?_,b⟩
  rcases l.eq_or_lt with e|e
  · exact (a e).le
  exact le_of_not_gt fun z => v.not_gt (mul_neg_of_neg_of_pos e z)

open AffineMap

theorem strict_scale {g : ℝ → ℝ} {α β : ℝ} (f : StrictConvexOn ℝ I g)
    (a : A.1 ∈ I) (d : Y.1 ∈ I) (p : g A.1 = A.2)
    (x : X.2 ≤ g X.1) (y : g Y.1 ≤ Y.2)
    (n : α < β) (b : β < 0)
    (eq : α*(X.1-A.1) = β*(Y.1-A.1))
    (le : α*(X.2-A.2) ≤ β*(Y.2-A.2)) : X = A := by
  have an := n.trans b
  have i := div_pos_of_neg_of_neg b an
  have j := sub_pos.mpr ((div_lt_one_of_neg an).mpr n)
  rw [← sub_eq_zero,← scaled_line an.ne,mul_eq_zero,or_iff_right an.ne,sub_eq_zero] at eq
  rw [← sub_nonpos,← scaled_line an.ne] at le
  have z := sub_nonneg.mp (nonneg_of_mul_nonpos_right le an)
  have q : A.1 = Y.1 := by
    by_contra k
    have l : g (lineMap A.1 Y.1 (β/α)) < lineMap (g A.1) (g Y.1) (β/α) := by
      rw [lineMap_apply_module,lineMap_apply_module]
      exact f.2 a d k j i (sub_add_cancel _ _)
    rw [← eq,p] at l
    exact l.not_ge ((lineMap_mono_right y i.le).trans (z.trans x))
  rw [← q,lineMap_same_apply] at eq
  rw [eq,p] at x
  rw [← q,p] at y
  exact Prod.ext eq (le_antisymm x (by simpa using (lineMap_mono_right y i.le).trans z))

end Axis
end
end Tame.Angle
end

/-! ## Intrexagon.AngularShadowGap -/
section

/-! # Equality at equal abscissas, in an arbitrary oriented chart -/
namespace Tame.Angle
open Set Filter Topology Placed Chord Support
noncomputable section

variable {J : Camera} {K : Knot} {p t a b d i k x y z u v s : ℝ} {F : Set ℝ} {A : Pt}
  {C : Set Pt}
open Graph
namespace Axis
variable {F : Axis} {X Y : Pt} {σ : ℝ}

def frame (F : Axis) (X : Pt) : Pt := ((shear F.a F.b X).1,F.σ*(shear F.a F.b X).2)

theorem frame_inj (F : Axis) : Function.Injective F.frame := by
  intro X Y e
  apply (undo F.a F.nz).injective
  have a := congrArg Prod.fst e
  exact Prod.ext a (mul_left_cancel₀ F.sign (congrArg Prod.snd e))

theorem frame_ct (F : Axis) : Continuous F.frame :=
  (cont_shear _ _).fst.prodMk ((cont_shear _ _).snd.const_mul _)

theorem frame_proj (F : Axis) (A X : Pt) (α : ℝ) :
    F.frame (A+α • (X-A)) = F.frame A + α • (F.frame X-F.frame A) := by
  simp only [frame,shear_eq,map_add,map_smul,map_sub,Prod.fst_add,Prod.snd_add,
    Prod.smul_fst,Prod.smul_snd,Prod.fst_sub,Prod.snd_sub,smul_eq_mul]
  rw [mul_add,mul_left_comm F.σ,mul_sub F.σ]
  rfl

theorem down (F : Axis) (e : F.gap X ≤ 0) :
    (F.frame X).2 ≤ F.σ * F.g (F.frame X).1 := by
  have h := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg F.σ) e
  rw [gap,pow_two,mul_assoc,mul_div_cancel₀ _ F.sign] at h
  rw [mul_sub,sub_nonpos] at h
  exact h

theorem up' (F : Axis) (e : 0 ≤ F.gap X) :
    F.σ * F.g (F.frame X).1 ≤ (F.frame X).2 := by
  have h := mul_nonneg (sq_nonneg F.σ) e
  rw [gap,pow_two,mul_assoc,mul_div_cancel₀ _ F.sign] at h
  rw [mul_sub,sub_nonneg] at h
  exact h

def Lower (F : Axis) (X Y : Pt) :=
  (F.frame X).1 = (F.frame Y).1 ∧ (F.frame X).2 ≤ (F.frame Y).2

theorem Shows.rigid (h : F.Shows C A) (m : A ∈ C) (g : F.Curved A) :
    ∀ᶠ Y in 𝓝 A, 0 ≤ F.gap Y → ∀ X, F.gap X ≤ 0 → ∀ α β : ℝ, α < β → β < 0 →
      F.Lower (A + α • (X-A)) (A + β • (Y-A)) → X = A := by
  obtain ⟨u,v,a,d⟩ := g
  have b := (F.gap_zero A).mpr ((GraphAt.graph h).self_of_nhdsWithin m)
  filter_upwards [F.frame_ct.fst.continuousAt.eventually (Ioo_mem_nhds a.1 a.2)]
    with Y y e X x α β l k s
  have t : (fun z => F.σ * F.g z) (F.frame A).1 = (F.frame A).2 :=
    le_antisymm (F.up' b.ge) (F.down b.le)
  simp only [Lower,frame_proj,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,
    Prod.fst_sub,Prod.snd_sub,add_le_add_iff_left,add_right_inj] at s
  exact F.frame_inj (strict_scale d a y t (F.down x) (F.up' e) l k s.1 s.2)

theorem PlacedOn.above (h : F.PlacedOn J K t p i 1)
    (f : front J K p i) (a : alt J K p t < alt J K p i) (n : depth J K t p < 0) :
    ∀ᶠ x in 𝓝 i, 0 ≤ F.gap (proj J K t x) := by
  have ht := (factor_cont tendsto_const_nhds tendsto_id f t).eventually
    (gt_mem_nhds (factor_negative n f a))
  filter_upwards [h,ht] with x d e
  rw [proj_look,one_mul] at d
  apply nonneg_of_mul_nonneg_right _ (sq_pos_of_ne_zero F.sign)
  rw [gap,pow_two,mul_assoc,mul_div_cancel₀ _ F.sign]
  apply nonneg_of_mul_nonpos_right _ (show factor J K t p x < 0 from e)
  change F.σ*factor J K t p x*_ ≤ 0 at d
  rw [mul_left_comm,← mul_assoc]
  exact d

end Axis
end
end Tame.Angle
end

/-! ## Intrexagon.AngularScreen -/
section

/-! # The comparison with a returning sheet gives a bound for the whole tip -/
namespace Tame.Angle
open Set Filter Topology Placed Chord Support
noncomputable section

variable {J : Camera} {K : Knot} {p t a b c d i j k x y z u v w r s : ℝ} {D F V W : Set ℝ}
  {C : Set Pt}
open Graph
namespace Axis
variable {F : Axis} {σ : ℝ}
open Level

theorem Shows.passes (h : F.Shows C (proj J K t p)) (c : Coverage J K t p D C)
    (m : SameAngle J K t p i) (f : front J K p i) (a : alt J K p t < alt J K p i)
    (v : V ∈ 𝓝 i) :
    (F.frame (proj J K t p)).1 ∈ interior ((fun x => (F.frame (proj J K p x)).1) '' V) := by
  let W := look J F.a F.b
  let g := fun x => (proj W K p x).1
  let q := (proj W K t p).1
  have fi : front W K p i := f
  have e := (fi.near tendsto_const_nhds tendsto_id).1
  have n := (factor_cont tendsto_const_nhds tendsto_id fi t).eventually
    (gt_mem_nhds (factor_negative c.neg f a))
  obtain ⟨l,r,k,s⟩ := mem_nhds_iff_exists_Ioo_subset.mp (inter_mem v (inter_mem e n))
  have d := (GraphAt.lens h c).mates i (Or.inr ((same_look F.a F.nz).mpr m)) (Ioo l r)
    (isOpen_Ioo.mem_nhds k)
  obtain ⟨⟨z,zb,j,jr,dj,pj⟩,w,uw,k',kr,dk,pk⟩ := straddle_of_nhds d
  have less : g k' < q := by
    dsimp only [g,q]
    rw [read (show depth W K t p ≠ 0 from c.neg.ne) dk (s kr).2.1,pk]
    exact add_lt_of_neg_right _ (mul_neg_of_neg_of_pos (s kr).2.2 (sub_pos.mpr uw))
  have more : q < g j := by
    dsimp only [g,q]
    rw [read (show depth W K t p ≠ 0 from c.neg.ne) dj (s jr).2.1,pj]
    exact lt_add_of_pos_right _ (mul_pos_of_neg_of_neg (s jr).2.2 (sub_neg.mpr zb))
  have cont : ContinuousOn g (Ioo l r) := fun _ h =>
    (view_ct (show front W K p _ from (s h).2.1)).fst.continuousWithinAt
  have o : q ∈ interior (g '' V) := by
    apply mem_interior_iff_mem_nhds.mpr
    refine mem_of_superset (Ioo_mem_nhds less more) ?_
    intro u m
    exact image_mono (show Ioo l r ⊆ V from fun _ a => (s a).1)
      (isPreconnected_Ioo.intermediate_value kr jr cont (Ioo_subset_Icc_self m))
  simpa only [g,q,W,proj_look,frame] using o

theorem Shows.screen (h : F.Shows C (proj J K t p)) (c : Coverage J K t p D C)
    (m : SameAngle J K t p i) (b : Bond J K p t i)
    (mem : p ∈ D)
    (test : LimitTest (look J F.a F.b) K t p t i D F.σ)
    (v : V ∈ 𝓝 i) :
    ∀ᶠ y in 𝓝 t, ∃ z ∈ V, F.Lower (proj J K p y) (proj J K p z) := by
  obtain ⟨d,_,S,a,T',g,k⟩ := test
  have e := (k.self_of_nhdsWithin mem).2
  have o := h.passes c m b.high b.lt (inter_mem v g)
  rw [← center c.neg] at o
  have l := F.frame_ct.fst.continuousAt.tendsto.comp (b.low.near tendsto_const_nhds tendsto_id).2.2
  filter_upwards [a,l.eventually (eventually_mem_set.mpr (mem_interior_iff_mem_nhds.mp o))]
    with y u ⟨z,⟨x,w⟩,eq⟩
  have r := (e _ u _ w).2.2
  simp only [frame,Function.comp_apply,id_eq] at eq
  simp only [proj_look,eq,sub_self,abs_zero,mul_zero] at r
  refine ⟨z,x,eq.symm,?_⟩
  rw [mul_sub,sub_nonpos] at r
  exact r

end Axis
end
end Tame.Angle
end

/-! ## Intrexagon.AngularEnvelopeBound -/
section

/-! # A bound for the central germ in one fixed oriented chart -/
namespace Tame.Angle
open Set Filter Topology Placed Chord Support
noncomputable section

variable {J : Camera} {K : Knot} {p t a b c d i j k x y z u v w r s : ℝ} {D F : Set ℝ}
  {A B : Pt} {C : Set Pt}
open Level Graph
variable {F G : Axis}

def Blocks (F : Axis) (A P : Pt) (w : ℝ) :=
  ∀ B, F.gap B ≤ 0 → P = A + w • (B-A) → B = A

theorem Scene.blocks_other (s : Scene J K t D C p) (h : F.Shows C (proj J K t p))
    (g : F.Curved (proj J K t p)) (a : Bond J K p t j) (d : F.PlacedOn J K t p j 1) :
    ∀ᶠ y in 𝓝 j, ∀ w < factor J K t p y,
      Blocks F (proj J K t p) (proj J K p y) w := by
  have m := angle_higher s.world.faithful s.neg a
  have ct : Tendsto (proj J K t) (𝓝 j) (𝓝 (proj J K t p)) := m.2 ▸ angle_ct m.1
  filter_upwards [ct.eventually (h.rigid s.angle g),d.above a.high a.lt s.neg,
    (a.high.near tendsto_const_nhds tendsto_id).1,(depth_ct J K t).continuousAt.eventually_ne m.1,
    (factor_cont tendsto_const_nhds tendsto_id a.high t).eventually
      (gt_mem_nhds (factor_negative s.neg a.high a.lt))]
    with y r q f b l w u B e k
  apply r q B e w _ u l
  rw [← read s.neg.ne b f,← k]
  exact ⟨rfl,le_rfl⟩

theorem Scene.screen_mate (s : Scene J K t D C p) (b : Bond J K p t j)
    (w : ¬ OrdinaryFull J K p t j) (on : OnCone J K t C j)
    (z : ℝ) (l : z < factor J K t p j) :
    ∃ G : Axis, G.Shows C (proj J K t p) ∧ G.Curved (proj J K t p) ∧
      ∀ᶠ y in 𝓝 t, ∀ x < z, Blocks G (proj J K t p) (proj J K p y) x := by
  have v := angle_higher s.world.faithful s.neg b
  obtain ⟨a,d,σ,g,e,h,q⟩ := WeakWith.test (Or.inl ⟨b,w⟩) s.sel v
  have n : σ ≠ 0 := by rcases e with rfl|rfl <;> norm_num
  let G : Axis := ⟨a,d,g,σ,h.nz,n⟩
  have u : G.Shows C (proj J K t p) := h
  have k := (q.behavior s.sel v h n).1
  rw [proj_look] at k
  have r : G.Curved (proj J K t p) := k
  have c : Tendsto (proj J K t) (𝓝 j) (𝓝 (proj J K t p)) := v.2 ▸ angle_ct v.1
  have cf := factor_cont tendsto_const_nhds tendsto_id b.high t
  have f : ∀ᶠ i in 𝓝 j, ∀ B, G.gap B ≤ 0 → ∀ x < z,
      G.Lower (proj J K t p + x • (B-proj J K t p)) (proj J K p i) → B = proj J K t p := by
    filter_upwards [c.eventually (u.rigid s.angle r),cf.eventually (lt_mem_nhds l),
      cf.eventually (gt_mem_nhds (factor_negative s.neg b.high b.lt)),
      (GraphAt.on_cone h v).mp on,(depth_ct J K t).continuousAt.eventually_ne v.1,
      (b.high.near tendsto_const_nhds tendsto_id).1] with i h lt neg k e d B m x xz g
    rw [read s.neg.ne e d] at g
    rw [proj_look] at k
    exact h ((G.gap_zero _).mpr k).ge B m x _ (xz.trans lt) neg g
  refine ⟨G,u,r,?_⟩
  filter_upwards [u.screen s.sel.cover v b s.mem q f] with y ⟨i,e,l⟩ x xz B m k
  rw [k] at l
  exact e B m x xz l

theorem Scene.blocks_tip (s : Scene J K t D C p) (h : F.Shows C (proj J K t p))
    (g : F.Curved (proj J K t p)) (b : Bond J K p t i)
    (cf : ∃ᶠ k in 𝓝 t, Bond J K p t k ∧ ¬ OrdinaryFull J K p t k ∧ OnCone J K t C k) :
    ∀ᶠ r : ℝ × Pt × ℝ in 𝓝 (t,proj J K t p,factor J K t p i),
      F.gap r.2.1 ≤ 0 → proj J K p r.1 = proj J K t p + r.2.2 • (r.2.1 - proj J K t p) →
      r.2.1 = proj J K t p := by
  have f := factor_cont tendsto_const_nhds tendsto_id (faces.mpr s.neg) t
  have lt : factor J K t p i < factor J K t p t := factor_lt s.neg b.low b.high b.lt
  obtain ⟨k,⟨d,u,v⟩,l⟩ := (cf.and_eventually (f.eventually (lt_mem_nhds lt))).exists
  obtain ⟨z,e,pz⟩ := exists_between l
  obtain ⟨G,k,c,w⟩ := s.screen_mate d u v z pz
  have r := h.compatible k (h.curved k s.angle g c) s.angle
  rw [nhds_prod_eq,nhds_prod_eq]
  apply (w.prod_mk (r.prod_mk (eventually_mem_set.mpr (gt_mem_nhds e)))).mono
  exact fun x a m => a.1 _ a.2.2 _ (a.2.1 m).1

end
end Tame.Angle
end

/-! ## Intrexagon.AngularAvoid -/
section

/-! # Local collision test for a one-sided motion -/
namespace Tame.Angle
open Set Filter Topology Placed Chord Support
noncomputable section

variable {J : Camera} {K : Knot} {p t a b d i j k x y z u v w r s L : ℝ} {D F : Set ℝ}
  {A B : Pt} {C : Set Pt}
open Graph Level Turn Stack
variable {l : ℝ}

def Safe (f : ℝ → Strip) (u v : Pt) (x y d : ℝ) :=
  (f y).1 < (f x).1 → 0 ≤ d → (f y).2 = (f x).2 + d • v →
    d = 0 ∧ (f x).2 = u

def WeakReturn (J : Camera) (K : Knot) (t p i : ℝ) (C : Set Pt) :=
  Bond J K p t i ∧ ¬ OrdinaryFull J K p t i ∧ OnCone J K t C i

theorem Scene.safe (s : Scene J K t D C p) {F : Axis}
    (h : F.Shows C (proj J K t p)) (g : F.Curved (proj J K t p))
    (cf : ∃ᶠ k in 𝓝 t, WeakReturn J K t p k C)
    (b : Bond J K p t i) (on : OnCone J K t C i)
    (d : j = t ∨ Bond J K p t j ∧ F.PlacedOn J K t p j 1) :
    ∀ᶠ q : (ℝ × ℝ) × ℝ in 𝓝 ((i,j),(0:ℝ)),
      Safe (Chord.image J K p) (proj J K p t) F.axis q.1.1 q.1.2 q.2 := by
  let A := proj J K t p
  have m := angle_higher s.world.faithful s.neg b
  let L := 𝓝 ((i,j),(0:ℝ))
  let B := fun q : (ℝ × ℝ) × ℝ =>
    proj J K t q.1.1 + (q.2 / factor J K t p q.1.1) • F.axis
  have x : Tendsto (fun q : (ℝ × ℝ) × ℝ => q.1.1) L (𝓝 i) :=
    (continuous_fst.fst).tendsto _
  have y : Tendsto (fun q : (ℝ × ℝ) × ℝ => q.1.2) L (𝓝 j) :=
    (continuous_fst.snd).tendsto _
  have v : Tendsto (fun q : (ℝ × ℝ) × ℝ => q.2) L (𝓝 0) := continuous_snd.tendsto _
  have u := factor_cont tendsto_const_nhds x b.high t
  have neg := factor_negative s.neg b.high b.lt
  have ct : Tendsto B L (𝓝 A) := by
    have k := ((angle_ct m.1).tendsto.comp x).add ((v.div u neg.ne).smul_const F.axis)
    rw [zero_div,zero_smul,add_zero,m.2] at k
    exact k
  have a : ∀ᶠ q in L, alt J K p q.1.2 < alt J K p q.1.1 → F.gap (B q) ≤ 0 →
      proj J K p q.1.2 = A + factor J K t p q.1.1 • (B q-A) → B q = A := by
    rcases d with e|⟨d,n⟩
    · subst j
      exact ((y.prodMk_nhds (ct.prodMk_nhds u)).eventually
        (s.blocks_tip h g b cf)).mono fun _ w _ => w
    filter_upwards [y.eventually (s.blocks_other h g d n),
      (b.high.near tendsto_const_nhds x).1,(d.high.near tendsto_const_nhds y).1]
      with q w f g k
    exact w _ (factor_lt s.neg g f k) _
  filter_upwards [a,x.eventually ((GraphAt.on_cone h m).mp on),u.eventually (gt_mem_nhds neg),
    (b.high.near tendsto_const_nhds x).1,x.eventually ((depth_ct J K t).continuousAt.eventually_ne m.1)]
    with q a e z f d l k r
  have e' : F.gap (proj J K t q.1.1) = 0 := by
    rw [proj_look] at e
    exact (F.gap_zero _).mpr e
  have gn : F.gap (B q) = q.2 / factor J K t p q.1.1 := by
    dsimp only [B]
    rw [F.add_gap,e',zero_add]
  have lt : factor J K t p q.1.1 < 0 := z
  have eq : B q = A := by
    apply a l (gn.trans_le (div_nonpos_of_nonneg_of_nonpos k lt.le))
    change proj J K p q.1.2 = proj J K p q.1.1 + q.2 • F.axis at r
    rw [r,read s.neg.ne d f]
    dsimp only [A,B]
    rw [add_sub_right_comm,smul_add,smul_smul,mul_div_cancel₀ _ lt.ne,add_assoc]
  rw [eq,(F.gap_zero A).mpr ((GraphAt.graph h).self_of_nhdsWithin s.angle)] at gn
  have zero := (div_eq_zero_iff.mp gn.symm).resolve_right lt.ne
  refine ⟨zero,?_⟩
  change proj J K p q.1.1 = proj J K p t
  dsimp only [B,A] at eq
  rw [zero,zero_div,zero_smul,add_zero] at eq
  rw [read s.neg.ne d f,eq,sub_self,smul_zero,add_zero,center s.neg]

end
end Tame.Angle
end

/-! ## Intrexagon.GlideRadius -/
section

/-! # A strictly increasing clearance radius depending only on height -/
namespace Tame.Angle
open Set Filter Topology Metric Turn Stack Flow
noncomputable section

variable {x y a b d : ℝ} {ρ : ℝ → ℝ} {A : Set Z}

structure Radius (A : Set Z) (a : ℝ) (ρ : ℝ → ℝ) : Prop where
  cont : Continuous ρ
  nn : ∀ z, 0 ≤ ρ z
  bound : ∀ z, ρ z ≤ 1
  pos : ∀ z, 0 < ρ z ↔ a < z
  strict : ∀ x y, a < x → x < y → ρ x < ρ y
  safe : ∀ z, a < z → ∀ r ≥ 0, (-z,r) ∈ A → ρ z < r

theorem radius_exists (k : IsCompact A) (m : (-a,0) ∈ A)
    (avoid : ∀ z > a, (-z,0) ∉ A) : ∃ ρ, Radius A a ρ := by
  have n : A.Nonempty := ⟨_,m⟩
  let g (z : ℝ) := infDist (-z,(0:ℝ)) (upward A)
  let w (z : ℝ) := Real.exp (-Real.exp (-z))
  let ρ (z) := w z * min 1 (g z)
  have nn (z : ℝ) : 0 ≤ g z := infDist_nonneg
  have pos (z : ℝ) : 0 < g z ↔ a < z := by
    refine ((upwards_closed k).notMem_iff_infDist_pos (upwards_ne n)).symm.trans ?_
    constructor
    · exact fun p => lt_of_not_ge fun e => p ⟨_,m,neg_le_neg e,rfl⟩
    rintro h ⟨⟨x,y⟩,l,le,e⟩
    change y = 0 at e
    subst y
    change x ≤ -z at le
    exact avoid (-x) (by linarith) (by rwa [neg_neg])
  have wm : StrictMono w := fun x y e =>
    Real.exp_lt_exp.mpr (neg_lt_neg (Real.exp_lt_exp.mpr (neg_lt_neg e)))
  have w0 (z) : 0 < w z := Real.exp_pos _
  have w1 (z) : w z < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos (Real.exp_pos _))
  refine ⟨ρ,⟨?_,fun z => mul_nonneg (w0 z).le (le_min zero_le_one (nn z)),?_,?_,?_,?_⟩⟩
  · have ct : Continuous g := (continuous_infDist_pt _).comp (continuous_neg.prodMk continuous_const)
    have cw : Continuous w := by unfold w; fun_prop
    exact cw.mul (continuous_const.min ct)
  · exact fun z => (mul_le_of_le_one_left (le_min zero_le_one (nn z)) (w1 z).le).trans (min_le_left _ _)
  · intro z
    dsimp only [ρ]
    rw [mul_pos_iff_of_pos_left (w0 z),lt_min_iff,and_iff_right zero_lt_one,pos]
  · intro x y e l
    have d : g x ≤ g y := higher_dist (p:=(-y,0)) (q:=(-x,0)) n rfl (neg_le_neg l.le)
    exact (mul_lt_mul_of_pos_right (wm l) (lt_min zero_lt_one ((pos _).mpr e))).trans_le
      (mul_le_mul_of_nonneg_left (min_le_min le_rfl d) (w0 _).le)
  intro z l r p e
  have b : g z ≤ r := by
    have b : (-z,r) ∈ upward A := ⟨_,e,le_rfl,rfl⟩
    simpa only [dist_prod_same_left,Real.dist_eq,zero_sub,abs_neg,abs_of_nonneg p] using
      (infDist_le_dist_of_mem (x:=(-z,(0:ℝ))) b)
  exact (mul_lt_of_lt_one_left (lt_min zero_lt_one ((pos _).mpr l)) (w1 _)).trans_le
    ((min_le_right _ _).trans b)

end
end Tame.Angle
end

/-! ## Intrexagon.GlideRoom -/
section

/-! # Compactness gives room above every positive threshold -/
namespace Tame.Angle
open Set Filter Topology Metric Turn Stack Flow
noncomputable section

variable {f : ℝ → Strip} {I D H : Set ℝ} {u v : Z} {i j x y t a b d : ℝ} {ρ : ℝ → ℝ} {A : Set Z}

structure Route (f : ℝ → Strip) (I D H : Set ℝ) (t : ℝ) (v : Z) : Prop where
  compact : IsCompact I
  moving : IsCompact D
  fixed : IsCompact H
  cover : D ∪ H = I
  pin : t ∈ H
  meet : ∀ i ∈ D, i ∈ H → i = t
  cont : ContinuousOn f I
  near : ∀ i ∈ I, ContinuousAt f i
  inj : InjOn f I
  visits : ∀ i ∈ D, i ≠ t → (f i).2 = (f t).2 → (f t).1 < (f i).1
  local_safe : ∀ i ∈ D, (f t).1 < (f i).1 → (f i).2 = (f t).2 →
    ∀ j ∈ I, (f j).2 = (f t).2 →
      ∀ᶠ q : (ℝ × ℝ) × ℝ in 𝓝 ((i,j),(0:ℝ)), Safe f (f t).2 v q.1.1 q.1.2 q.2

theorem Route.sub (r : Route f I D H t v) : D ⊆ I := r.cover ▸ subset_union_left
theorem Route.held (r : Route f I D H t v) : H ⊆ I := r.cover ▸ subset_union_right

def ClearRadius (f : ℝ → Strip) (I D H : Set ℝ) (t : ℝ) (v : Z) (ρ : ℝ → ℝ) :=
  ∀ i ∈ D, (f t).1 < (f i).1 → dist (f i).2 (f t).2 ≤ ρ (f i).1 →
    ρ (f i).1 < infDist (f i) (f '' H) ∧
      ∀ j ∈ I, ∀ d ∈ Icc 0 (ρ (f i).1), Safe f (f t).2 v i j d

theorem Route.room (r : Route f I D H t v) :
    ∃ A ρ, Radius A (f t).1 ρ ∧ ClearRadius f I D H t v ρ := by
  let U := (f t).2
  let P := {q : (ℝ × ℝ) × ℝ | Safe f U v q.1.1 q.1.2 q.2}
  let F := ((D ×ˢ I) ×ˢ Icc (0:ℝ) 1)
  let X := F ∩ (interior P)ᶜ
  let g := fun q : (ℝ × ℝ) × ℝ => (-(f q.1.1).1,max (dist (f q.1.1).2 U) q.2)
  let b := fun i => (-(f i).1,max (dist (f i).2 U) (infDist (f i) (f '' H)))
  let A := insert (-(f t).1,(0:ℝ)) ((g '' X) ∪ b '' D)
  have kx : IsCompact X := ((r.moving.prod r.compact).prod isCompact_Icc).inter_right
    isOpen_interior.isClosed_compl
  have cx : ContinuousOn (fun q : (ℝ × ℝ) × ℝ => f q.1.1) X :=
    r.cont.comp continuous_fst.fst.continuousOn (fun _ m => r.sub m.1.1.1)
  have cg : ContinuousOn g X := cx.fst.neg.prodMk fun _ m =>
    ((cx.snd _ m).dist continuousWithinAt_const).max continuous_snd.continuousWithinAt
  have cd := r.cont.mono r.sub
  have cb : ContinuousOn b D := cd.fst.neg.prodMk fun _ m =>
    ((cd.snd _ m).dist continuousWithinAt_const).max
      ((continuous_infDist_pt _).comp_continuousOn cd _ m)
  have cp : IsCompact A :=
    ((kx.image_of_continuousOn cg).union (r.moving.image_of_continuousOn cb)).insert _
  have avoid (z) (l : (f t).1 < z) : (-z,0) ∉ A := by
    rintro (e|⟨⟨⟨i,j⟩,d⟩,⟨⟨⟨mi,mj⟩,md⟩,q⟩,e⟩|⟨i,mi,e⟩)
    · exact l.ne' (neg_injective (congrArg Prod.fst e))
    · simp only [g,Prod.mk.injEq,neg_inj] at e
      have a := max_le_iff.mp e.2.le
      have eq := dist_le_zero.mp a.1
      have eq' := le_antisymm a.2 md.1
      subst d
      apply q
      apply mem_interior_iff_mem_nhds.mpr
      by_cases h : (f j).2 = U
      · exact r.local_safe i mi (l.trans_eq e.1.symm) eq j mj h
      have n : ∀ᶠ w in 𝓝 ((i,j),(0:ℝ)), (f w.1.2).2 ≠ (f w.1.1).2 + w.2 • v := by
        have x := (r.near i (r.sub mi)).comp_of_eq (continuous_fst.fst.continuousAt
          (x := ((i,j),(0:ℝ)))) rfl
        have y := (r.near j mj).comp_of_eq (continuous_fst.snd.continuousAt
          (x := ((i,j),(0:ℝ)))) rfl
        have t := (y.snd.sub (x.snd.add
          (continuous_snd.continuousAt.smul (continuousAt_const (y:=v))))).tendsto
        have t' := t.eventually_ne (show _ ≠ (0:Z) from sub_ne_zero.mpr
          (by simpa [Function.comp_apply,eq] using h))
        exact t'.mono fun _ a => sub_ne_zero.mp a
      exact n.mono fun _ u _ _ e => (u e).elim
    simp only [b,Prod.mk.injEq,neg_inj] at e
    have a := max_le_iff.mp e.2.le
    have cf := r.fixed.image_of_continuousOn (r.cont.mono r.held)
    have n : f i ∈ f '' H := by
      by_contra h
      exact a.2.not_gt ((cf.isClosed.notMem_iff_infDist_pos ⟨_,mem_image_of_mem f r.pin⟩).mp h)
    obtain ⟨j,mj,k⟩ := n
    have u := r.inj (r.held mj) (r.sub mi) k
    exact (l.trans_eq e.1.symm).ne (congrArg (fun i => (f i).1) (r.meet i mi (u ▸ mj)).symm)
  obtain ⟨ρ,s⟩ := radius_exists cp (a:=(f t).1) (Or.inl rfl) avoid
  refine ⟨A,ρ,s,?_⟩
  intro i mi lt u
  constructor
  · have y := s.safe _ lt _ (le_max_of_le_left dist_nonneg) (Or.inr (Or.inr (mem_image_of_mem b mi)))
    exact (lt_max_iff.mp y).resolve_left u.not_gt
  intro j mj d md
  by_contra n
  have mx : ((i,j),d) ∈ X :=
    ⟨⟨⟨mi,mj⟩,md.1,md.2.trans (s.bound _)⟩,fun h => n (interior_subset h)⟩
  exact (s.safe _ lt _ (le_max_of_le_left dist_nonneg)
    (Or.inr (Or.inl (mem_image_of_mem g mx)))).not_ge (max_le u md.2)

end
end Tame.Angle
end

/-! ## Intrexagon.GlideMap -/
section

/-! # Realizing the upward motion inside height-dependent disks -/
namespace Tame.Angle
open Set Filter Topology Metric Turn Stack Flow
noncomputable section

variable {f : ℝ → Strip} {I D H : Set ℝ} {u v : Z} {i j x y t a c : ℝ} {M : Strip ≃ₜ Strip}
  {ρ : ℝ → ℝ} {A : Set Z}

def reach (ρ : ℝ → ℝ) (u : Z) (B : Set Strip) (p : Strip) : ℝ :=
  max 0 (min (ρ p.1 - dist p.2 u) (infDist p B))

theorem reach_cont (s : Radius A a ρ) (u : Z) (B : Set Strip) : Continuous (reach ρ u B) :=
  continuous_const.max (((s.cont.comp continuous_fst).sub
    (continuous_snd.dist continuous_const)).min (continuous_infDist_pt B))

theorem reach_lip (ρ : ℝ → ℝ) (u : Z) (B : Set Strip) (p q : Strip) (h : p.1 = q.1) :
    |reach ρ u B p - reach ρ u B q| ≤ dist p.2 q.2 := by
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simp) ?_)
  refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ ?_)
  · rw [h,sub_sub_sub_cancel_left]
    exact (abs_dist_sub_le q.2 p.2 u).trans_eq (dist_comm _ _)
  have r := (lipschitz_infDist_pt B).dist_le_mul p q
  simpa only [Real.dist_eq,Prod.dist_eq (x := p),h,dist_self,max_eq_right dist_nonneg,
    NNReal.coe_one,one_mul] using r

def step (f : ℝ → Strip) (t c : ℝ) (ρ : ℝ → ℝ) (i : ℝ) : ℝ :=
  c * max 0 (ρ (f i).1 - dist (f i).2 (f t).2)

structure Glide (f : ℝ → Strip) (I D H : Set ℝ) (t : ℝ) (v : Z) (A : Set Z)
    (ρ : ℝ → ℝ) (c : ℝ) (M : Strip ≃ₜ Strip) : Prop where
  route : Route f I D H t v
  radius : Radius A (f t).1 ρ
  clear : ClearRadius f I D H t v ρ
  pos : 0 < c
  small : c ≤ 1
  norm : c * ‖v‖ < 1
  approx : PL.Made M
  height : ∀ p, (M p).1 = p.1
  fix : ∀ i ∈ H, M (f i) = f i
  shift : ∀ i ∈ D, (M (f i)).2 = (f i).2 + step f t c ρ i • v

theorem Route.move (r : Route f I D H t v) :
    ∃ A ρ c M, Glide f I D H t v A ρ c M := by
  obtain ⟨A,ρ,s,g⟩ := r.room
  let c := (2*‖v‖+1)⁻¹
  have pos : 0 < c := by unfold c; positivity
  have e : c * (2*‖v‖+1) = 1 := inv_mul_cancel₀ (by positivity)
  have n := mul_nonneg pos.le (norm_nonneg v)
  have sm : c ≤ 1 := by linarith only [e,n]
  let a := reach ρ (f t).2 (f '' H)
  have bound (x : Strip) : a x ≤ 1 := by
    apply max_le zero_le_one
    exact (min_le_left _ _).trans ((sub_le_self _ dist_nonneg).trans (s.bound _))
  let w : Strip → Z := fun x => (c * a x) • v
  have l (x y : Strip) (h : x.1 = y.1) : 2 * dist (w x) (w y) ≤ dist x.2 y.2 := by
    have j : 2*c*‖v‖ ≤ 1 := by linarith only [e,pos]
    dsimp only [w]
    rw [dist_eq_norm,← sub_smul,norm_smul,Real.norm_eq_abs,← mul_sub,abs_mul,abs_of_pos pos]
    calc
      _ = 2*c*‖v‖ * |a x-a y| := by ring
      _ ≤ _ := (mul_le_of_le_one_left (abs_nonneg _) j).trans (reach_lip _ _ _ x y h)
  have bd (x) : ‖w x‖ ≤ c * ‖v‖ := by
    dsimp only [w]
    rw [norm_smul,Real.norm_of_nonneg (mul_nonneg pos.le (show 0 ≤ a x from le_max_left _ _))]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right pos.le (bound x)) (norm_nonneg _)
  obtain ⟨M,y,m⟩ := horizontal_map (w:=w)
    ((continuous_const.mul (reach_cont s (f t).2 (f '' H))).smul continuous_const) bd l
  refine ⟨A,ρ,c,M,r,s,g,pos,sm,by linarith only [e,pos,n],y,fun x => by rw [m],?_,?_⟩
  · intro i mi
    have z : a (f i) = 0 := by
      dsimp only [a]
      rw [reach,infDist_zero_of_mem (mem_image_of_mem f mi),
        max_eq_left (min_le_right _ _)]
    rw [m]
    change ((f i).1,(f i).2+(c*a (f i)) • v) = f i
    rw [z,mul_zero,zero_smul,add_zero]
  intro i mi
  have x : ρ (f i).1 - dist (f i).2 (f t).2 ≤ infDist (f i) (f '' H) := by
    rcases le_or_gt (ρ (f i).1) (dist (f i).2 (f t).2) with l|l
    · exact (sub_nonpos.mpr l).trans infDist_nonneg
    exact (sub_le_self _ dist_nonneg).trans
      (g i mi ((s.pos _).mp (dist_nonneg.trans_lt l)) l.le).1.le
  rw [m]
  simp only [w,a,reach,step,min_eq_left x]

end
end Tame.Angle
end

/-! ## Intrexagon.GlideStrict -/
section

/-! # A moved upper point cannot acquire a lower opponent -/
namespace Tame.Angle
open Set Filter Topology Metric Turn Stack Flow
noncomputable section

variable {f : ℝ → Strip} {I D H : Set ℝ} {u v : Z} {i j x y t a b c d : ℝ}
  {M : Strip ≃ₜ Strip} {ρ : ℝ → ℝ} {A : Set Z}
variable (g : Glide f I D H t v A ρ c M)
include g

theorem Glide.nn (i) : 0 ≤ step f t c ρ i := mul_nonneg g.pos.le (le_max_left _ _)

theorem Glide.amount (m : j ∈ I) : ∃ r ∈ Icc 0 (step f t c ρ j),
    (M (f j)).2 = (f j).2 + r • v := by
  rw [← g.route.cover] at m
  rcases m with d|d
  · exact ⟨_,⟨g.nn _,le_rfl⟩,g.shift _ d⟩
  exact ⟨0,⟨le_rfl,g.nn _⟩,by rw [g.fix _ d,zero_smul,add_zero]⟩

theorem Glide.inside (d : 0 < step f t c ρ i) :
    dist (f i).2 (f t).2 < ρ (f i).1 := by
  have u := (mul_pos_iff_of_pos_left g.pos).mp d
  exact sub_pos.mp ((lt_max_iff.mp u).resolve_left (lt_irrefl _))

theorem Glide.pos_iff (i) :
    0 < step f t c ρ i ↔ dist (f i).2 (f t).2 < ρ (f i).1 :=
  ⟨g.inside,fun u => mul_pos g.pos (lt_max_of_lt_right (sub_pos.mpr u))⟩

theorem Glide.compare (l : (f j).1 < (f i).1)
    (eq : (f i).2 + step f t c ρ i • v = (f j).2 + d • v)
    (b : d ≤ step f t c ρ j) (p : 0 < d) :
    d < step f t c ρ i := by
  have y := g.inside (p.trans_le b)
  have lt := g.radius.strict _ _ ((g.radius.pos _).mp (dist_nonneg.trans_lt y)) l
  have ll : c * (ρ (f i).1 - dist (f i).2 (f t).2) ≤ step f t c ρ i :=
    mul_le_mul_of_nonneg_left (le_max_right _ _) g.pos.le
  rw [step,max_eq_right (sub_nonneg.mpr y.le)] at b
  by_contra! bad
  have k : (f i).2 - (f j).2 = (d-step f t c ρ i) • v := by
    rw [sub_smul,sub_eq_sub_iff_add_eq_add,add_comm (d • v)]
    exact eq
  have w := dist_triangle (f i).2 (f j).2 (f t).2
  rw [dist_eq_norm (f i).2 (f j).2,k,norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr bad)] at w
  linarith only [b,ll,mul_le_mul_of_nonneg_left w g.pos.le,mul_lt_mul_of_pos_left lt g.pos,
    mul_le_mul_of_nonneg_right g.norm.le (sub_nonneg.mpr bad)]

theorem Glide.clearance (mi : i ∈ D) (ne : i ≠ t) (mj : j ∈ I)
    (l : (f j).1 < (f i).1) (eq : (M (f i)).2 = (M (f j)).2) :
    ρ (f i).1 < dist (f i).2 (f t).2 ∧ (f i).2 = (f j).2 := by
  obtain ⟨d,⟨p,q⟩,k⟩ := g.amount mj
  rw [g.shift i mi,k] at eq
  have z : d ≤ step f t c ρ i :=
    p.eq_or_lt.elim (fun y => y ▸ g.nn i) (fun y => (g.compare l eq q y).le)
  have y : (f j).2 = (f i).2 + (step f t c ρ i-d) • v := by
    rw [sub_smul,← add_sub_assoc,eq,add_sub_cancel_right]
  have o : ρ (f i).1 < dist (f i).2 (f t).2 := by
    by_contra! w
    have a : (f t).1 < (f i).1 := by
      rcases (dist_nonneg (x := (f i).2) (y := (f t).2)).eq_or_lt with h|h
      · exact g.route.visits _ mi ne (dist_eq_zero.mp h.symm)
      exact (g.radius.pos _).mp (h.trans_le w)
    have m : step f t c ρ i ≤ ρ (f i).1 :=
      (mul_le_of_le_one_left (le_max_left _ _) g.small).trans
        (max_le (g.radius.nn _) (sub_le_self _ dist_nonneg))
    have x := (g.clear _ mi a w).2 _ mj _
      ⟨sub_nonneg.mpr z,(sub_le_self _ p).trans m⟩ l (sub_nonneg.mpr z) y
    have v := sub_eq_zero.mp x.1
    have u : 0 < step f t c ρ i :=
      (g.pos_iff _).mpr (by rw [x.2,dist_self]; exact (g.radius.pos _).mpr a)
    exact (g.compare l eq q (u.trans_eq v)).ne v.symm
  have e := le_antisymm (le_of_not_gt fun h => o.not_gt (g.inside h)) (g.nn i)
  have b := p.antisymm (z.trans_eq e)
  rw [e,← b,sub_zero,zero_smul,add_zero] at y
  exact ⟨o,y.symm⟩

end
end Tame.Angle
end

/-! ## Intrexagon.GlideGerms -/
section

/-! # The resulting projection is isolated at the center, with original germs at coincidences -/
namespace Tame.Angle
open Set Filter Topology Metric Turn Stack Flow
noncomputable section

variable {f : ℝ → Strip} {I D H : Set ℝ} {u v : Z} {i j x y t a b c d : ℝ}
  {M : Strip ≃ₜ Strip} {ρ : ℝ → ℝ} {A : Set Z}
variable (g : Glide f I D H t v A ρ c M)
include g

theorem Glide.still (m : i ∈ I) (d : ρ (f i).1 < dist (f i).2 (f t).2) :
    Clear.Still f I M i := by
  have e := (g.radius.cont.continuousAt.tendsto.comp (g.route.near i m).fst.tendsto).eventually_lt
    ((g.route.near i m).snd.tendsto.dist tendsto_const_nhds) d
  filter_upwards [self_mem_nhdsWithin,e.filter_mono nhdsWithin_le_nhds] with j mj h
  rw [← g.route.cover] at mj
  rcases mj with x|x
  · refine Prod.ext (g.height _) ?_
    dsimp only [Function.comp_apply] at h
    rw [g.shift j x,step,max_eq_left (sub_nonpos.mpr h.le),mul_zero,zero_smul,add_zero]
  exact g.fix _ x

theorem Glide.collision (mi : i ∈ D) (ne : i ≠ t) (mj : j ∈ I)
    (l : (f j).1 < (f i).1) (eq : (M (f i)).2 = (M (f j)).2) :
    Clear.Still f I M i ∧ Clear.Still f I M j := by
  obtain ⟨d,e⟩ := g.clearance mi ne mj l eq
  have h : ρ (f j).1 ≤ ρ (f i).1 := by
    rcases lt_or_ge (f t).1 (f j).1 with k|k
    · exact (g.radius.strict _ _ k l).le
    exact (le_of_not_gt fun q => k.not_gt ((g.radius.pos _).mp q)).trans (g.radius.nn _)
  rw [e] at d
  exact ⟨g.still (g.route.sub mi) (by rwa [e]),g.still mj (h.trans_lt d)⟩

theorem Glide.center : M (f t) = f t := g.fix _ g.route.pin

theorem Glide.isolated (mi : i ∈ D) (eq : (M (f i)).2 = (M (f t)).2) : i = t := by
  by_contra ne
  by_cases p : (f t).1 < (f i).1
  · obtain ⟨d,e⟩ := g.clearance mi ne (g.route.held g.route.pin) p eq
    rw [e,dist_self] at d
    exact d.not_ge (g.radius.nn _)
  have z : step f t c ρ i = 0 := by
    refine le_antisymm (le_of_not_gt ?_) (g.nn _)
    exact fun y => p ((g.radius.pos _).mp (dist_nonneg.trans_lt (g.inside y)))
  rw [g.center,g.shift _ mi,z,zero_smul,add_zero] at eq
  exact p (g.route.visits _ mi ne eq)

theorem Glide.original (mi : i ∈ D) (mj : j ∈ D) (n : i ≠ j)
    (e : (M (f i)).2 = (M (f j)).2) : Clear.Still f I M i := by
  have k : i ≠ t := fun h => n (h.trans (g.isolated mj (e.symm.trans (by rw [h]))).symm)
  have k' : j ≠ t := fun h => n (by rw [h]; exact g.isolated mi (e.trans (by rw [h])))
  rcases lt_trichotomy (f j).1 (f i).1 with l|l|l
  · exact (g.collision mi k (g.route.sub mj) l e).1
  · exact (n (g.route.inj (g.route.sub mi) (g.route.sub mj) (M.injective
      (Prod.ext ((g.height _).trans (l.symm.trans (g.height _).symm)) e)))).elim
  exact (g.collision mj k' (g.route.sub mi) l e.symm).2

theorem Glide.thin (conv : OrdConnected I) (old : ∀ v, Thin f I v) (v : Z) :
    Thin (M ∘ f) I v := by
  apply (old v).preserve conv
  intro x m right y ne
  have moved : M (f x) ≠ f x := fun e => ne ((congrArg Prod.snd e).symm.trans y)
  have out : x ∉ H := fun e => moved (g.fix _ e)
  have sub : I ∩ Hᶜ ⊆ D := fun t b =>
    (show t ∈ D ∪ H by rw [g.route.cover]; exact b.1).resolve_right b.2
  have n : Hᶜ ∈ 𝓝[>] x := mem_nhdsWithin_of_mem_nhds (g.route.fixed.isClosed.isOpen_compl.mem_nhds out)
  apply Eventually.frequently
  filter_upwards [inter_mem right n,self_mem_nhdsWithin] with z hz p eq
  exact moved ((g.original (sub ⟨m,out⟩) (sub hz) (show x < z from p).ne
    (y.trans eq.symm)).at_point m)

end
end Tame.Angle
end

/-! ## Intrexagon.GlideMask -/
section

/-! # Transferring a missing direction using the unchanged germs -/
namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear
variable {J : Camera} {K : Knot} {p t a b c d i j k x y z L l r R : ℝ} {f g : ℝ → Strip}
  {M N : Strip ≃ₜ Strip} {u v : Z}

theorem reject_aim {w : Flow.Times} {x : Z}
    (a : f =ᶠ[𝓝 w.1] g) (b : f =ᶠ[𝓝 w.2] g) (m : w ∉ closure (aiming g x)) :
    w ∉ closure (aiming f x) := by
  intro y
  apply m
  apply mem_closure_iff_frequently.mpr
  have c := (continuous_fst.tendsto w).eventually a
  have d := (continuous_snd.tendsto w).eventually b
  exact ((mem_closure_iff_frequently.mp y).and_eventually (c.and d)).mono fun u e => by
    obtain ⟨⟨r,p,s⟩,k,t⟩ := e
    exact ⟨r,p,by rwa [← k,← t]⟩

theorem OrdArc.split_moved (h : OrdArc J K p L t R)
    (sp : Graph.SparsePlane J K p) (miss : Level.Missing (StraddleB J K p .plane) L t R)
    (m : PL.Made M)
    (off : ∀ i ∈ Icc L t, (M (Chord.image J K p i)).2 = proj J K p t → i = t)
    (same : ∀ i ∈ Ico L t, ∀ j ∈ Ioc t R, (M (Chord.image J K p j)).1 < (M (Chord.image J K p i)).1 →
      (M (Chord.image J K p i)).2 = (M (Chord.image J K p j)).2 →
      Still (Chord.image J K p) (Icc L R) M i ∧ Still (Chord.image J K p) (Icc L R) M j)
    (order : OrderedAt ((M ∘ Chord.image J K p) '' Icc L t)
      ((M ∘ Chord.image J K p) '' Icc t R) (M (Chord.image J K p t)).2) :
    ∃ N : Strip ≃ₜ Strip, PL.Made N ∧ OpenHalves (N ∘ Chord.image J K p) L t R ∧
      LowerBy (M ∘ Chord.image J K p) (N ∘ Chord.image J K p) (Icc L t) ∧
      LowerBy (M ∘ Chord.image J K p) (N ∘ Chord.image J K p) (Icc t R) := by
  classical
  let k := Chord.image J K p
  let j := (Icc L R).piecewise (M ∘ k) k
  have eq : EqOn j (M ∘ k) (Icc L R) := fun _ m => piecewise_eq_of_mem _ _ _ m
  have st (i) (u : Still k (Icc L R) M i) : j =ᶠ[𝓝 i] k := by
    filter_upwards [eventually_nhdsWithin_iff.mp u] with x a
    by_cases b : x ∈ Icc L R
    · exact (eq b).trans (a b)
    exact piecewise_eq_of_notMem _ _ _ b
  have hi := h.track
  have tr : Flow.Track j L t R :=
    ⟨h.lt,h.tr,(M.continuous.comp_continuousOn hi.cont).congr eq,
      (M.injective.injOn.comp hi.inj (mapsTo_univ _ _)).congr eq.symm⟩
  have wn (x : Flow.Times) (b : x ∈ faults j L t R) :
      x ∈ faults k L t R ∧ proj J K p x.1 ≠ proj J K p t ∧
        j =ᶠ[𝓝 x.1] k ∧ j =ᶠ[𝓝 x.2] k := by
    have a := hi.left (Ico_subset_Icc_self b.1.1)
    have c := hi.right (Ioc_subset_Icc_self b.1.2)
    obtain ⟨f,g,l⟩ := b
    rw [eq a,eq c] at l g
    obtain ⟨z,u⟩ := same _ f.1 _ f.2 l g
    have n := z.at_point a
    have w := u.at_point c
    refine ⟨⟨f,?_⟩,fun e => f.1.2.ne (off _ (Ico_subset_Icc_self f.1)
      ((congrArg Prod.snd n).trans e)),st _ z,st _ u⟩
    simp only [Function.comp_apply,k,n,w] at g l
    exact ⟨g,l⟩
  have q : Misses j L t R := by
    intro S c inc x xs a
    have orig : S ⊆ insert (t,t) (faults k L t R) :=
      fun y m => (inc m).imp_right fun d => (wn _ d).1
    obtain ⟨sub,v,u⟩ := h.misses_away sp miss _ c orig x xs (wn _ a).1 (wn _ a).2.1
    refine ⟨v,?_⟩
    intro y m
    have d := sub m xs
    subst y
    exact reject_aim (wn _ a).2.2.1 (wn _ a).2.2.2 (u m)
  have mt : t ∈ Icc L R := ⟨h.lt.le,h.tr.le⟩
  have good : OrderedAt (j '' Icc L t) (j '' Icc t R) (j t).2 := by
    rw [eq mt,EqOn.image_eq (eq.mono hi.left),EqOn.image_eq (eq.mono hi.right)]
    exact order
  obtain ⟨G,p,g,a,b⟩ := tr.split good q
  have v (i) (mi : i ∈ Icc L R) : G (j i) = (M.trans G) (k i) := congrArg G (eq mi)
  have w {A : Set ℝ} (s : A ⊆ Icc L R) (b : LowerBy j (G ∘ j) A) :
      LowerBy (M ∘ k) (M.trans G ∘ k) A := by
    obtain ⟨r,c,d⟩ := b.of_eq (eq.mono s)
    exact ⟨r,c,fun _ mi => (v _ (s mi)).symm.trans (d _ mi)⟩
  refine ⟨M.trans G,m.trans p,⟨?_,?_,?_⟩,w hi.left a,w hi.right b⟩
  · exact fun i mi => (congrArg Prod.fst (v i (hi.left (Ico_subset_Icc_self mi)))).symm.trans_lt
      (g.below i mi)
  · exact (congrArg Prod.fst (v t mt)).symm.trans g.zero
  exact fun i mi => (g.above i mi).trans_eq (congrArg Prod.fst (v i (hi.right (Ioc_subset_Icc_self mi))))

end
end Tame.Level
end

/-! ## Intrexagon.GlideOrder -/
section

/-! # From safe motions to separate cuts on the two halves -/
namespace Tame.Angle
open Set Filter Topology Placed Chord Support
noncomputable section

variable {J : Camera} {K : Knot} {p t a b c d i j x y u v w r L R : ℝ} {I : Set ℝ} {A : Pt}
open Graph Level
variable {l : ℝ}
open Turn Stack Flow
variable {M N : Strip ≃ₜ Strip} {f : ℝ → Strip} {S T' : Set ℝ}

theorem PreparedView.of_route {v : Z} (r : Route f (Icc L R) S T' t v)
    (q : ∀ v, Thin f (Icc L R) v) : ∃ M, PreparedView f L t R S M := by
  obtain ⟨A,ρ,c,M,g⟩ := r.move
  exact ⟨M,g.approx,g.height,g.thin ordConnected_Icc q,g.center,fun _ => g.isolated,
    fun _ mi n => g.fix _ ((r.cover.symm ▸ mi : _ ∈ S ∪ T').resolve_left n),
    fun _ m _ d => g.original m d,fun _ m n _ u => g.collision m n u⟩

theorem PreparedView.split (w : PreparedView (Chord.image J K p) L t R S M)
    (h : UpperArc J K p L t R) (sp : SparsePlane J K p)
    (miss : Missing (StraddleB J K p .plane) L t R) (l : Icc L t ⊆ S) :
    ∃ N : Strip ≃ₜ Strip, PL.Made N ∧ OpenHalves (N ∘ Chord.image J K p) L t R ∧
      LowerBy (M ∘ Chord.image J K p) (N ∘ Chord.image J K p) (Icc L t) ∧
      LowerBy (M ∘ Chord.image J K p) (N ∘ Chord.image J K p) (Icc t R) := by
  apply h.split_moved sp miss w.approx
  · exact fun _ mi e => w.iso _ (l mi) (by rw [w.center]; exact e)
  · intro i mi j mj lt
    rw [w.height,w.height] at lt
    exact w.cross _ (l (Ico_subset_Icc_self mi)) mi.2.ne _ (h.track.right (Ioc_subset_Icc_self mj)) lt
  rintro _ ⟨i,mi,rfl⟩ _ ⟨j,mj,rfl⟩ a b
  have eq := w.iso _ (l mi) a
  subst i
  simp only [Function.comp_apply,w.height] at *
  by_cases u : j ∈ S
  · rw [w.iso _ u b]
  have y := h.track.right mj
  rw [w.fixed _ y u,w.center] at b
  have n : j ≠ t := fun e => u (e.symm ▸ l mi)
  exact (h.above _ y n b).le

end
end Tame.Angle
end

/-! ## Intrexagon.GlideReturn -/
section

/-! # Moving a quiet half, or both quiet halves, in one chart -/
namespace Tame.Angle
open Set Filter Topology Placed Chord Support
noncomputable section

variable {J : Camera} {K : Knot} {p t a b c d i j k x y z u v w r s L R : ℝ} {D F V : Set ℝ}
  {C : Set Pt}
open Graph Level
variable {l : ℝ}
open Turn Stack Flow
variable {M N : Strip ≃ₜ Strip} {f : ℝ → Strip} {S T' : Set ℝ}

def AllowsMotion (J : Camera) (K : Knot) (t p : ℝ) (V : Set ℝ) :=
  ∀ {L R : ℝ}, UpperArc J K p L t R → Icc L R ⊆ V →
    ∀ S T' : Set ℝ, IsCompact S → IsCompact T' → S ∪ T' = Icc L R → t ∈ T' →
      (∀ i ∈ S, i ∈ T' → i = t) → (∀ i ∈ S, ¬ Force J K p t i) →
      ∃ M, PreparedView (Chord.image J K p) L t R S M

theorem UpperArc.bond (h : UpperArc J K p L t R) (mi : i ∈ Icc L R)
    (ne : i ≠ t) (e : proj J K p i = proj J K p t) :
    Bond J K p t i :=
  ⟨h.live _ ⟨h.lt.le,h.tr.le⟩,h.live _ mi,e.symm,h.above i mi ne e⟩

theorem Scene.allows (s : Scene J K t D C p) : ∃ V ∈ 𝓝 t, AllowsMotion J K t p V := by
  by_cases w : ∃ᶠ i in 𝓝 t, Bond J K p t i ∧ ¬ OrdinaryFull J K p t i
  · obtain ⟨F,h,k,V,low,on⟩ := s.weak_axis w.exists
    have cf : ∃ᶠ i in 𝓝 t, WeakReturn J K t p i C :=
      (w.and_eventually (eventually_mem_set.mpr low)).mono fun i e =>
        ⟨e.1.1,e.1.2,(on i e.2 e.1.1).2 e.1.2⟩
    refine ⟨V,low,?_⟩
    intro L R d inc S T' cs ct u m q y
    have sub : S ⊆ Icc L R := u ▸ subset_union_left
    refine PreparedView.of_route (v:=F.axis) (T':=T')
      ⟨isCompact_Icc,cs,ct,u,m,q,d.track.cont,?_,d.track.inj,
       fun _ mi => d.above _ (sub mi),?_⟩ (d.core.split.thin d.short d.live)
    · intro i mi
      have z := (d.live i mi).near tendsto_const_nhds tendsto_id
      exact z.2.1.prodMk_nhds z.2.2
    intro i mi l e j mj f
    have b : Bond J K p t i :=
      ⟨d.live _ ⟨d.lt.le,d.tr.le⟩,d.live _ (sub mi),e.symm,l⟩
    apply s.safe h k cf b ((on _ (inc (sub mi)) b).2 (fun x => y _ mi ⟨b,x⟩))
    by_cases z : j = t
    · exact Or.inl z
    have w := d.bond mj z f
    exact Or.inr ⟨w,(on _ (inc mj) w).1⟩
  refine ⟨_,not_frequently.mp w,?_⟩
  intro L R d inc S T' cs ct u m q y
  refine ⟨_,PreparedView.refl (d.core.split.thin d.short d.live) ?_⟩
  intro i mi e
  by_contra ne
  have a : i ∈ Icc L R := u ▸ Or.inl mi
  have b := d.bond a ne e
  exact inc a ⟨b,fun x => y _ mi ⟨b,x⟩⟩

end
end Tame.Angle
end

/-! ## Intrexagon.GlideSplit -/
section

/-! # The two weak-side alternatives reduce to a single right cut -/
namespace Tame.Angle
open Set Filter Topology Placed Chord Support
noncomputable section

variable {J : Camera} {K : Knot} {p t a b d i j k x y z u v w r s L R : ℝ} {D V : Set ℝ}
  {C : Set Pt}
open Graph Level
variable {l : ℝ}
open Turn Stack Flow
variable {M N : Strip ≃ₜ Strip} {f : ℝ → Strip}

def RightRule (J : Camera) (K : Knot) (t p : ℝ) :=
  ∀ {L R : ℝ}, OrdArc J K p L t R → Above J K p t t R → FullRight J K t p →
    ∀ f, OpenHalves f L t R → LowerBy (Chord.image J K p) f (Icc t R) → RightCut f t R

theorem UpperArc.quiet (h : UpperArc J K p L t R) (u : ∀ i ∈ Icc L r, ¬ Force J K p t i)
    (rr : r ≤ R) : QuietAxis J K p L t r := by
  intro i mi j mj _ f e
  have k := Icc_subset_Icc (le_refl L) rr
  exact (h.active _ (k mi) _ (k mj) f e).elim (u _ mi) (u _ mj)

theorem left_neighborhood (x : ¬ FullLeft J K t p) :
    ∀ᶠ i in 𝓝 t, i ≤ t → ¬ Force J K p t i := by
  filter_upwards [eventually_nhdsWithin_iff.mp (not_frequently.mp x)] with i n l
  rcases l.eq_or_lt with rfl|k
  · exact fun f => lt_irrefl _ f.1.lt
  exact n k

theorem right_neighborhood (x : ¬ FullRight J K t p) :
    ∀ᶠ i in 𝓝 t, t ≤ i → ¬ Force J K p t i := by
  filter_upwards [eventually_nhdsWithin_iff.mp (not_frequently.mp x)] with i n l
  rcases l.eq_or_lt with rfl|k
  · exact fun f => lt_irrefl _ f.1.lt
  exact n k

/-- Move the quiet left side once. Include the right side exactly when
its returns are quiet too. In either case the split and the left cut agree. -/
theorem Scene.quiet_left (s : Scene J K t D C p) (up : Higher J K t p)
    (n : ¬ FullLeft J K t p) (miss : ¬ Across t (StraddleB J K p .plane))
    (rule : RightRule J K t p) : View.BoxAt K t := by
  have condition : ∀ᶠ i in 𝓝 t, ¬ FullRight J K t p → t ≤ i → ¬ Force J K p t i := by
    by_cases z : FullRight J K t p
    · exact Eventually.of_forall fun _ w => (w z).elim
    exact (right_neighborhood z).mono fun _ d _ => d
  obtain ⟨V,v,g⟩ := s.allows
  obtain ⟨a,k,b,w,y⟩ := missing_of_not_across miss
  obtain ⟨L,R,h,q⟩ := s.higher_arc up (inter_mem v (inter_mem (Ioo_mem_nhds k w)
    (inter_mem (left_neighborhood n) condition)))
  have absent (i) (m : i ∈ Icc L t) : ¬ Force J K p t i := (q (h.track.left m)).2.2.1 m.2
  have no : Missing (StraddleB J K p .plane) L t R := by
    intro i mi j mj
    exact y i ⟨(q (h.track.left (Ico_subset_Icc_self mi))).2.1.1,mi.2⟩
      j ⟨mj.1,(q (h.track.right (Ioc_subset_Icc_self mj))).2.1.2⟩
  have move := g h (fun _ m => (q m).1)
  obtain ⟨S,M,u,l,side⟩ : ∃ S M, PreparedView (Chord.image J K p) L t R S M ∧
      Icc L t ⊆ S ∧ ((FullRight J K t p ∧ S = Icc L t) ∨
        (Icc t R ⊆ S ∧ QuietAxis J K p L t R)) := by
    by_cases z : FullRight J K t p
    · obtain ⟨M,u⟩ := move (Icc L t) (Icc t R) isCompact_Icc isCompact_Icc
        (Icc_union_Icc_eq_Icc h.lt.le h.tr.le) (left_mem_Icc.mpr h.tr.le)
        (fun _ a b => a.2.antisymm b.1) absent
      exact ⟨_,M,u,Subset.rfl,.inl ⟨z,rfl⟩⟩
    have all (i) (m : i ∈ Icc L R) : ¬ Force J K p t i :=
      (le_total i t).elim (q m).2.2.1 ((q m).2.2.2 z)
    have mt : t ∈ Icc L R := ⟨h.lt.le,h.tr.le⟩
    obtain ⟨M,u⟩ := move (Icc L R) {t} isCompact_Icc isCompact_singleton
      (union_eq_self_of_subset_right (singleton_subset_iff.mpr mt)) rfl (fun _ _ e => e) all
    exact ⟨_,M,u,h.track.left,.inr ⟨h.track.right,h.quiet all le_rfl⟩⟩
  obtain ⟨N,m,o,lo,r⟩ := u.split h s.dust.sparse no l
  apply h.toOrdArc.box_of_cuts u.thin m lo r o
    (u.left h.toOrdArc s.dust (h.quiet absent h.tr.le) l o lo)
  rcases side with ⟨z,rfl⟩|⟨i,k⟩
  · have fixed : EqOn (M ∘ Chord.image J K p) (Chord.image J K p) (Icc t R) := by
      intro i mi
      rcases mi.1.eq_or_lt with d|d
      · subst i; exact u.center
      exact u.fixed i (h.track.right mi) (fun g => d.not_ge g.2)
    exact rule h.toOrdArc (fun i mi => h.above i (h.track.right mi)) z _ o (r.of_eq fixed)
  exact u.right h.toOrdArc s.dust k i o r

end
end Tame.Angle
end

/-! ## Intrexagon.GroundRight -/
section

/-! # A full central return on the positive half supplies the right cut -/
namespace Tame.Angle
open Set Filter Topology Placed Chord Support
noncomputable section

variable {J : Camera} {K : Knot} {p t a c d i j k x y z u v w r s L R : ℝ} {D E V : Set ℝ}
  {C U : Set Pt}
open Graph Level
variable {l : ℝ}
open Turn Stack Flow
variable {f : ℝ → Strip}

theorem Scene.right_closed (s : Scene J K t D C p)
    (h : OrdArc J K p L t R) (mr : r ∈ Ioo t R) (a : Force J K p t r)
    (op : OpenHalves f L t R) (low : LowerBy (Chord.image J K p) f (Icc t R)) :
    ClosedMotion f t r R belowPlane := by
  have sub : Icc t R ⊆ Icc L R := h.track.right
  have d : SplitAt t r R (Ico t r) (Ioc r R) := Or.inl ⟨rfl,rfl⟩
  have v := h.plain sub Subset.rfl low
  have k := d.pieces mr v.cont v.inj
  have mt := left_mem_Icc.mpr h.tr.le
  have nr := h.off r (sub (Ioo_subset_Icc_self mr))
  have pr := op.above r (Ioo_subset_Ioc_self mr)
  have fr : HalfFrame f t r R t (Ico t r) (Ioc r R) belowPlane := by
    refine ⟨mr,d,k,v.thin,below_closed,below_safe,pr.not_ge,?_,?_,?_⟩
    · exact fun i m v => m.1.eq_of_not_lt (fun g => (op.above i ⟨g,m.2⟩).not_ge v) |>.symm
    · exact fun _ _ y _ => le_trans y pr.le
    exact fun _ m y => ((op.above _ ⟨mr.1.trans m.1,m.2⟩).not_ge y).elim
  have tr : Traced J K p f (Icc t R) (Ico t r) (Ioc r R) := by
    apply v.traced k (fun _ m => h.off _ (sub m))
    intro i mi j mj lt g
    have ti := mi.1.lt_of_ne (fun eq => by
      subst i
      exact (op.above _ ⟨mr.1.trans mj.1,mj.2⟩).not_ge (lt.le.trans op.zero.le))
    exact h.core.guard h.toTarget h.lt.le ti mi.2 mj.1 mj.2
      a.1 g nr a.2
  have w := tr.errors k s.dust.sparse
  have land : Landing f t r R := by
    refine ⟨mr,k.cont,k.inj,fr.thin,?_,op.zero,op.above⟩
    obtain ⟨V,g,q⟩ := w.small
    refine ⟨V,g,?_⟩
    rw [← Clear.adverse_bad k] at q
    rintro _ ⟨j,mj,i,mi,⟨u,v,a⟩,e,y⟩
    exact q ⟨j,mj,i,mi,⟨u,Ioo_subset_Ico_self v,a⟩,e,y⟩
  have eq : (f r).2 = (f t).2 := (low.fixed land.marks.2).trans (a.1.same.symm.trans (low.fixed mt).symm)
  apply land.close fr eq w
  intro i mi y o
  apply land.solo_gap eq s.dust.sparse mi y o
  intro E c n e
  have z : ∀ j ∈ E, Bond J K p t j ∧ Bond J K p j i ∧ ¬ OrdinaryFull J K p j i := by
    intro j mj
    obtain ⟨m,u,l⟩ := e j mj
    have tj := v.ordered _ (land.exterior m) _ mt
      (op.zero.trans_lt (op.above j ⟨mr.1.trans_le m.1,m.2⟩)) u
    have ji := v.ordered _ (land.inner mi) _ (land.exterior m) l (y.trans u.symm)
    refine ⟨tj,ji,?_⟩
    rcases m.1.eq_or_lt with q|q
    · subst j
      have right := h.protect_right h.core h.lt.le le_rfl mr.1 mr.2.le (a.forward nr) nr
      exact (s.unprotected ji tj (s.protect tj ji mi right (Or.inl (Ioc_mem_nhdsGT mr.2)))).elim
    exact h.core.guard h.toTarget h.lt.le mi.1 mi.2 q m.2 a.1 ji nr a.2
  obtain ⟨U,side,arm,edge⟩ := s.compact_barrier c n z
  have et : (f t).2 = proj J K p t := low.fixed mt
  refine ⟨U,et.symm ▸ side,?_,?_⟩
  · intro j mj
    filter_upwards [self_mem_nhdsWithin,(arm j mj).filter_mono nhdsWithin_le_nhds] with x m g
    exact (low.fixed m).symm ▸ g
  filter_upwards [isOpen_Ioo.mem_nhds mi,edge] with x v g
  have f0 : (f x).2 = proj J K p x := low.fixed (land.inner v)
  rwa [f0]

theorem Scene.right_rule (s : Scene J K t D C p) : RightRule J K t p := by
  intro L R h _ o f op low δ pos
  obtain ⟨r,m,a⟩ := frequently_iff.mp o (Ioo_mem_nhdsGT (lt_min h.tr (lt_add_of_pos_right t pos)))
  exact ⟨r,m,(s.right_closed h ⟨m.1,(lt_min_iff.mp m.2).1⟩ a op low).right δ pos⟩

end
end Tame.Angle
end

/-! ## Intrexagon.AngularOnlyHigher -/
section

/-! # The angular alternative with only higher returns -/
namespace Tame.Angle
open Set Filter Topology Placed Chord Support
noncomputable section

variable {J : Camera} {K : Knot} {p t b c i x y z s L R : ℝ} {D E : Set ℝ} {C : Set Pt}
open Graph Level
open Turn Stack Flow
variable {f : ℝ → Strip}

theorem Scene.only_higher (s : Scene J K t D C p)
    (b : Scene J K.back (backwards t) E C (-p)) (up : Higher J K t p) :
    View.BoxAt K t := by
  have backward (x : ¬ FullLeft J K t p) : Across t (StraddleB J K p .plane) :=
    by_contra fun z => s.fail (s.quiet_left up x z s.right_rule)
  have forward (y : ¬ FullRight J K t p) : Across t (StraddleF J K p .plane) := by
    by_contra z
    exact b.fail (b.quiet_left up.back
      (fun n => y (by simpa only [back_twice,neg_neg,back_back] using n.back))
      (fun e => z (by simpa only [back_twice,neg_neg,back_back] using e.back_B)) b.right_rule)
  by_cases x : FullLeft J K t p
  · exact s.both_full b up x (by_contra fun y => s.fail (s.opposed up x (forward y)))
  have z := backward x
  have y : ¬ FullRight J K t p := fun r => b.fail (b.opposed up.back r.back z.back_B)
  obtain ⟨L,R,h,c⟩ := s.higher_arc up (inter_mem (left_neighborhood x) (right_neighborhood y))
  have q := h.quiet (r:=R) (fun i m => (le_total i t).elim (c m).1 (c m).2) le_rfl
  exact h.both s.dust s.rev q z (forward y)

end
end Tame.Angle
end

/-! ## Intrexagon.MixedHull -/
section

/-! # Opposite height types put the center inside the projected hull -/
namespace Tame.Angle
open Set Filter Topology Placed Chord Support
noncomputable section

variable {J : Camera} {K : Knot} {p t a b d i j k x y z u v w r s : ℝ} {D : Set ℝ} {A B : Pt}
  {C H : Set Pt}
open Graph Level
variable {l : ℝ}
open Turn Stack Flow
variable {f : ℝ → Strip} {S : Set ℝ}

theorem angle_lower (f : Faithful J) (n : depth J K t p < 0)
    (l : Bond J K p i t) : SameAngle J K t p i := by
  apply Central.angle ⟨l.low,l.same⟩ f n
  intro h
  exact l.lt.ne (by simp only [alt,ray,h])

theorem factor_positive (n : depth J K t p < 0) (fi : front J K p i)
    (h : alt J K p i < alt J K p t) : 0 < factor J K t p i := by
  have l := factor_lt n fi (faces.mpr n) h
  simpa only [factor,depth_self,zero_mul] using l

theorem Scene.two_sides (s : Scene J K t D C p) (a : Bond J K p i t)
    (b : Bond J K p t j) (h : Convex ℝ H)
    (hi : ∀ᶠ x in 𝓝 i, proj J K p x ∈ H)
    (hj : ∀ᶠ x in 𝓝 j, proj J K p x ∈ H) :
    proj J K p t ∈ interior H := by
  have ai := angle_lower s.world.faithful s.neg a
  have aj := angle_higher s.world.faithful s.neg b
  have k := s.thick ai a.low h hi
  have y : proj J K t p ∈ H := (a.same.trans (center s.neg)) ▸ hi.self_of_nhds
  rw [center s.neg]
  by_contra m
  obtain ⟨φ,v⟩ := supports_at h k m
  let A := proj J K t p
  let S := H ∩ {X | φ X = φ A}
  have cs : Convex ℝ S := h.inter (convex_hyperplane φ.isLinear (φ A))
  have hit : ∀ᶠ B in 𝓝[C] A, ∃ a : ℝ, a ≠ 0 ∧ A + a • (B-A) ∈ S := by
    have fi := (a.low.near tendsto_const_nhds tendsto_id).1
    have fj := (b.high.near tendsto_const_nhds tendsto_id).1
    have pi := (factor_cont tendsto_const_nhds tendsto_id a.low t).eventually
      (lt_mem_nhds (factor_positive s.neg a.low a.lt))
    have pj := (factor_cont tendsto_const_nhds tendsto_id b.high t).eventually
      (gt_mem_nhds (factor_negative s.neg b.high b.lt))
    filter_upwards [s.sel.cover.others ai (inter_mem hi (inter_mem fi pi)),
      s.sel.cover.others aj (inter_mem hj (inter_mem fj pj))] with B ⟨x,⟨hx,fx,px⟩,dx,ex⟩ ⟨z,⟨hz,fz,pz⟩,dz,ez⟩
    have ax : A + factor J K t p x • (B-A) ∈ H := by
      rw [← ex]; exact read s.neg.ne dx fx ▸ hx
    have az : A + factor J K t p z • (B-A) ∈ H := by
      rw [← ez]; exact read s.neg.ne dz fz ▸ hz
    refine ⟨_,px.ne',ax,?_⟩
    have g : φ (B-A) = 0 := by
      have u : φ _ ≤ φ A := v.le _ ax
      have w : φ _ ≤ φ A := v.le _ az
      rw [map_add,map_smul,smul_eq_mul,add_le_iff_nonpos_right] at u w
      exact le_antisymm (nonpos_of_mul_nonpos_right u px) (nonneg_of_mul_nonpos_right w pz)
    change φ _ = φ A
    rw [map_add,map_smul,g,smul_zero,add_zero]
  obtain ⟨x,xs⟩ := s.spanning cs ⟨y,rfl⟩ hit
  exact (v.lt _ (interior_mono inter_subset_left xs)).ne (interior_subset xs).2

end
end Tame.Angle
end

/-! ## Intrexagon.MixedTypes -/
section

/-! # Each side admits at most one height type in the mixed case -/
namespace Tame.Angle
open Set Filter Topology Placed Chord Support
noncomputable section

variable {J : Camera} {K : Knot} {p t a b c d i j k x y u v w s L R : ℝ} {D : Set ℝ} {B : Pt}
  {C : Set Pt}
open Graph Level
variable {l : ℝ}
open Turn Stack Flow
variable {f : ℝ → Strip}

def LowLeft (J : Camera) (K : Knot) (t p : ℝ) :=
  ∃ᶠ i in 𝓝[<] t, Force J K p i t
def LowRight (J : Camera) (K : Knot) (t p : ℝ) :=
  ∃ᶠ i in 𝓝[>] t, Force J K p i t

theorem LowRight.back (h : LowRight J K t p) : LowLeft J K.back (backwards t) (-p) :=
  (back_nhds t).1.frequently (h.mono fun _ v => ⟨v.1.back,ordinary_back v.2⟩)

theorem Scene.mixed_down (s : Scene J K t D C p) (m : ¬ Higher J K t p)
    (b : Bond J K p i t) : Force J K p i t :=
  ⟨b,by_contra fun w => m (weak_central s.sel (angle_lower s.world.faithful s.neg b)
    (Or.inr ⟨b,w⟩)).1⟩

theorem Scene.mixed_up (s : Scene J K t D C p) (m : ¬ Higher J K t p)
    (b : Bond J K p t i) : Force J K p t i :=
  ⟨b,by_contra fun w => m (weak_central s.sel (angle_higher s.world.faithful s.neg b)
    (Or.inl ⟨b,w⟩)).1⟩

theorem either_side {P : ℝ → Prop} (h : ∃ᶠ i in 𝓝 t, P i) (e : ¬ P t) :
    (∃ᶠ i in 𝓝[<] t, P i) ∨ (∃ᶠ i in 𝓝[>] t, P i) := by
  by_contra! w
  obtain ⟨i,a,b,c⟩ := (h.and_eventually ((eventually_nhdsWithin_iff.mp w.1).and
    (eventually_nhdsWithin_iff.mp w.2))).exists
  rcases lt_trichotomy i t with l|rfl|l
  · exact b l a
  · exact e a
  exact c l a

theorem Scene.mixed_types (s : Scene J K t D C p) (m : ¬ Higher J K t p) :
    (LowLeft J K t p ∨ LowRight J K t p) ∧ (FullLeft J K t p ∨ FullRight J K t p) := by
  have f := faces.mpr s.neg
  have v : ∀ᶠ i in 𝓝 t, front J K p i := (f.near tendsto_const_nhds tendsto_id).1
  constructor
  · apply either_side (P:=fun i => Force J K p i t) _ (fun u => lt_irrefl _ u.1.lt)
    intro e
    apply m
    filter_upwards [v,e] with i fi no a
    rcases lt_or_gt_of_ne a.1 with n|n
    · exact n
    have l : alt J K p i < alt J K p t := by
      apply (inv_lt_inv₀ fi f).mpr
      rw [depth_change J K t,depth_change J K t,depth_self]
      exact sub_lt_sub_right n _
    exact (no (s.mixed_down m ⟨fi,f,(a.central s.neg fi).2,l⟩)).elim
  apply either_side (P:=fun i => Force J K p t i) _ (fun u => lt_irrefl _ u.1.lt)
  apply (s.sel.same.and_eventually v).mono
  rintro i ⟨⟨l,e⟩,fi⟩
  have b : SameAngle J K t p i := ⟨l.ne,e⟩
  exact s.mixed_up m ⟨f,fi,(b.central s.neg fi).2.symm,(factor_above s.neg fi).mpr l⟩

theorem Scene.one_left (s : Scene J K t D C p) (l : LowLeft J K t p) (u : FullLeft J K t p) :
    False := by
  obtain ⟨L,R,h,_⟩ := s.around univ_mem
  obtain ⟨x,⟨lx,xt⟩,a⟩ := frequently_iff.mp l (Ioo_mem_nhdsLT h.lt)
  obtain ⟨v,w,⟨vt,tw⟩,m⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    ((alt_ct a.1.high).eventually (lt_mem_nhds a.1.lt))
  obtain ⟨b,⟨g,bt⟩,q⟩ := frequently_iff.mp u (Ioo_mem_nhdsLT (max_lt xt vt))
  obtain ⟨xb,vb⟩ := max_lt_iff.mp g
  obtain ⟨i,mi,c⟩ := frequently_iff.mp l (Ioo_mem_nhdsLT bt)
  obtain ⟨j,mj,d⟩ := frequently_iff.mp u (Ioo_mem_nhdsLT bt)
  have n := h.off b ⟨(lx.trans xb).le,bt.le.trans h.tr.le⟩
  have guard := h.protect_left h.core (lx.trans xb).le bt le_rfl h.tr.le (q.B n) n
  apply guard b t bt Subset.rfl x ⟨lx.le,xb⟩ (fun y hy => m ⟨vb.trans_le hy.1,hy.2.trans_lt tw⟩)
  rw [a.1.same]
  exact s.two_sides c.1 d.1 (convex_convexHull ℝ _)
    ((eventually_mem_set.mpr (isOpen_Ioo.mem_nhds mi)).mono fun _ e =>
      in_body _ _ _ (Ioo_subset_Icc_self e))
    ((eventually_mem_set.mpr (isOpen_Ioo.mem_nhds mj)).mono fun _ e =>
      in_body _ _ _ (Ioo_subset_Icc_self e))

end
end Tame.Angle
end

/-! ## Intrexagon.MixedArc -/
section

/-! # A common ordinary arc with lower contacts on the left and higher contacts on the right -/
namespace Tame.Angle
open Set Filter Topology Placed Chord Support
noncomputable section

variable {J : Camera} {K : Knot} {p t a b d i j k x y u v w r s L R : ℝ} {D E V : Set ℝ}
  {A B : Pt} {C : Set Pt}
open Graph Level
variable {l : ℝ}
open Turn Stack Flow
variable {M : Strip ≃ₜ Strip} {f : ℝ → Strip}

structure MixedArc (J : Camera) (K : Knot) (p L t R : ℝ) : Prop extends OrdArc J K p L t R where
  low : ∀ i ∈ Ico L t, proj J K p i = proj J K p t → Force J K p i t
  high : ∀ i ∈ Ioc t R, proj J K p i = proj J K p t → Force J K p t i
  missing : Missing (StraddleB J K p .plane) L t R

theorem Scene.mixed_arc (s : Scene J K t D C p)
    (b : Scene J K.back (backwards t) E C (-p)) (m : ¬ Higher J K t p)
    (l : LowLeft J K t p) (r : FullRight J K t p) (v : V ∈ 𝓝 t) :
    ∃ L R, MixedArc J K p L t R ∧ Icc L R ⊆ V := by
  have left : ¬ FullLeft J K t p := s.one_left l
  have right : ¬ LowRight J K t p := fun g => b.one_left g.back r.back
  have rv := eventually_nhdsWithin_iff.mp (not_frequently.mp right)
  obtain ⟨A,B,h,_⟩ := s.around univ_mem
  obtain ⟨x,⟨ax,xt⟩,g⟩ := frequently_iff.mp l (Ioo_mem_nhdsLT h.lt)
  obtain ⟨L,R,y,d⟩ := s.around (inter_mem v (inter_mem (Ioo_mem_nhds xt h.tr)
    (inter_mem (left_neighborhood left) rv)))
  have mt := y.live _ ⟨y.lt.le,y.tr.le⟩
  refine ⟨L,R,⟨y,?_,?_,?_⟩,fun _ q => (d q).1⟩
  · intro i u e
    have mi := y.track.left (Ico_subset_Icc_self u)
    rcases (y.diff_alt y.core.faithful u.1 u.2 y.tr.le e).lt_or_gt with k|k
    · exact s.mixed_down m ⟨y.live _ mi,mt,e,k⟩
    exact ((d mi).2.2.1 u.2.le (s.mixed_up m ⟨mt,y.live _ mi,e.symm,k⟩)).elim
  · intro i u e
    have mi := y.track.right (Ioc_subset_Icc_self u)
    rcases (y.diff_alt y.core.faithful y.lt.le u.1 u.2 e.symm).lt_or_gt with k|k
    · exact s.mixed_up m ⟨mt,y.live _ mi,e.symm,k⟩
    exact ((d mi).2.2.2 u.1 (s.mixed_down m ⟨y.live _ mi,mt,e,k⟩)).elim
  intro i mi j mj e
  have u := y.track.left (Ico_subset_Icc_self mi)
  have w := y.track.right (Ioc_subset_Icc_self mj)
  exact h.core.guard h.toTarget ax.le (d u).2.1.1 mi.2 mj.1 (d w).2.1.2.le
    g.1 e.bond s.off g.2 (e.ordinary (y.off _ u))

theorem MixedArc.order (h : MixedArc J K p L t R) : CentralOrder J K p L t R := by
  rintro _ ⟨i,mi,rfl⟩ _ ⟨j,mj,rfl⟩ a b
  have l : alt J K p i ≤ alt J K p t := mi.2.eq_or_lt.elim
    (fun e => (congrArg _ e).le) (fun g => (h.low _ ⟨mi.1,g⟩ a).1.lt.le)
  have r : alt J K p t ≤ alt J K p j := mj.1.eq_or_lt.elim
    (fun e => (congrArg _ e).le) (fun g => (h.high _ ⟨g,mj.2⟩ b).1.lt.le)
  exact l.trans r

def LeftRule (J : Camera) (K : Knot) (p L t R : ℝ) :=
  ∀ f, OpenHalves f L t R → LowerBy (Chord.image J K p) f (Icc L t) → LeftCut f L t

theorem MixedArc.box (h : MixedArc J K p L t R) (s : Scene J K t D C p)
    (r : FullRight J K t p) (rule : LeftRule J K p L t R) : View.BoxAt K t := by
  obtain ⟨M,ap,op,left,right⟩ := h.track.split h.order (h.misses s.dust.sparse h.missing h.order)
  have a : Above J K p t t R := fun i m n e => (h.high _ ⟨m.1.lt_of_ne n.symm,m.2⟩ e).1.lt
  have cut := s.right_rule h.toOrdArc a r _ op right
  exact h.toOrdArc.box_of_cuts (h.core.split.thin h.short h.live) ap left right op
    (rule _ op left) cut

end
end Tame.Angle
end

/-! ## Intrexagon.MixedSelect -/
section

/-! # Late backward pairs cannot approach a fixed earlier point -/
namespace Tame.Angle
open Set Filter Topology Placed Chord Support
noncomputable section

variable {J : Camera} {K : Knot} {p t a b d i j k x y z u v w r L R : ℝ}
open Graph Level
variable {l : ℝ}
open Turn Stack Flow

theorem MixedArc.before (h : MixedArc J K p L t R) (li : L ≤ i) (ij : i < j)
    (jt : j ≤ t) (q : StraddleB J K p .plane i j) : j < t := by
  refine jt.lt_of_ne ?_
  rintro rfl
  exact q.bond.lt.not_gt (h.low _ ⟨li,ij⟩ q.bond.same.symm).1.lt

theorem MixedArc.late (h : MixedArc J K p L t R) (xt : x < t) :
    ∃ v ∈ Ioo x t, ∀ j ∈ Icc v t, ∀ i ∈ Icc L x, ¬ StraddleB J K p .plane i j := by
  apply late_exclusion xt
  intro i mi f
  have it := mi.2.trans_lt xt
  exact (h.before mi.1 it le_rfl (h.limitB mi.1 it h.tr.le f)).false

def Forward (J : Camera) (K : Knot) (p L b t : ℝ) :=
  ∃ a ∈ Ico L b, TerminalF J K p .plane (Icc L t) a b

def OftenForward (J : Camera) (K : Knot) (p L t : ℝ) :=
  ∃ᶠ b in 𝓝[<] t, Forward J K p L b t

theorem MixedArc.fixed (h : MixedArc J K p L t R) (mx : x ∈ Ico L t)
    (v : ∃ᶠ i in 𝓝[<] t, Force J K p x i) : OftenForward J K p L t := by
  obtain ⟨w,⟨xw,wt⟩,g⟩ := h.late mx.2
  apply (v.and_eventually (eventually_mem_set.mpr (Ioo_mem_nhdsLT wt))).mono
  rintro i ⟨a,wi,it⟩
  have xi := xw.trans wi
  have y := h.off i ⟨mx.1.trans xi.le,it.le.trans h.tr.le⟩
  refine ⟨x,⟨mx.1,xi⟩,⟨sub_lt_sub_left xi _,a.forward y⟩,?_⟩
  intro j mj k mk d e
  have l := h.earlier (h.track.left mj) e.other.1
  exact g k ⟨wi.le.trans e.other.2,mk.2⟩ j ⟨mj.1,l⟩ d.active

end
end Tame.Angle
end

/-! ## Intrexagon.MixedMax -/
section

/-! # Late backward pairs expand unless a forward cut already works -/
namespace Tame.Angle
open Set Filter Topology Placed Chord Support
noncomputable section

variable {J : Camera} {K : Knot} {p t a b c d i j k x y z u v w L R : ℝ}
open Graph Level
variable {l : ℝ}
open Turn Stack Flow
variable {f : ℝ → Strip}

def Backward (J : Camera) (K : Knot) (p L b t : ℝ) :=
  ∃ d ∈ Ioo b t, TerminalB J K p .plane (Ico L t) b d

def OftenBackward (J : Camera) (K : Knot) (p L t : ℝ) :=
  ∃ᶠ i in 𝓝[<] t, Backward J K p L i t

def OftenFree (J : Camera) (K : Knot) (p L t : ℝ) :=
  ∃ᶠ i in 𝓝[<] t, proj J K p i ≠ proj J K p t ∧ OrdinaryCut J K p L i t

theorem MixedArc.options (h : MixedArc J K p L t R)
    (n : ¬ OftenForward J K p L t) (w : ¬ OftenBackward J K p L t) :
    OftenFree J K p L t := by
  intro missed
  obtain ⟨x,xt,near⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp
    (inter_mem (Ioo_mem_nhdsLT h.lt) (inter_mem (not_frequently.mp n)
      (inter_mem (not_frequently.mp w) missed)))
  obtain ⟨v,⟨xv,vt⟩,away⟩ := h.late xt
  have lv := (near ⟨xv,vt⟩).1.1
  obtain ⟨l,⟨vl,lt⟩,ne,skip⟩ := h.skip lv.le vt h.tr.le (proj J K p t)
  have ll := lv.trans vl
  apply (near ⟨xv.trans vl,lt⟩).2.2.2
  refine ⟨ne,ll,lt,h.off _ ⟨ll.le,lt.le.trans h.tr.le⟩,skip,?_⟩
  intro i mi j mj g
  have ij := g.bond.apart (mi.2.trans mj.1)
  have jt := h.before mi.1 ij mj.2 g
  obtain ⟨a,ma,b,mb,ai,jb,c⟩ := h.expand (Ico_subset_Icc_self.trans h.track.left)
    ⟨mi.1,ij.trans jt⟩ ⟨mi.1.trans ij.le,jt⟩ ij (.inl g)
  have ab := ai.trans_lt (ij.trans_le jb)
  rcases c with c|c
  · have xa := lt_of_not_ge (fun e => away b ⟨vl.le.trans (mj.1.trans jb),mb.2.le⟩
      a ⟨ma.1,e⟩ c.active)
    exact (near ⟨xa,ab.trans mb.2⟩).2.2.1 ⟨b,⟨ab,mb.2⟩,c⟩
  apply (near ⟨xv.trans (vl.trans_le (mj.1.trans jb)),mb.2⟩).2.1
  refine ⟨a,⟨ma.1,ab⟩,c.pair,?_⟩
  intro u mu v mv e
  have vt := h.before mu.1 e.lt mv.2 e.active
  exact c.stop u ⟨mu.1,e.lt.trans vt⟩ v ⟨mv.1,vt⟩ e

end
end Tame.Angle
end

/-! ## Intrexagon.MixedRestore -/
section

/-! # Restoring the high terminal segment after a lower cut -/
namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear
variable {J : Camera} {K : Knot} {p t a b c d i j k x y z L l R : ℝ} {f : ℝ → Strip} {δ ε : ℝ}
  {M N : Strip ≃ₜ Strip} {u v : Z}

abbrev LowerMotion (f : ℝ → Strip) (L b c : ℝ) :=
  OrderedMotion f (Icc L b) (Icc b c) abovePlane

theorem LowerMotion.restore (a : LowerMotion f L b c) (εp : 0 < ε)
    (gap : ∀ i ∈ Icc L b, ∀ j ∈ Icc c t, (f i).1 + ε + ε ≤ (f j).1) :
    LowerMotion f L b t := by
  intro δ pos
  obtain ⟨M,m,k,v,u⟩ := a _ (lt_min pos εp)
  have mv (i) : |(M (f i)).1 - (f i).1| < ε := by
    have z := (k (f i)).trans_le (min_le_right _ _)
    rw [Prod.dist_eq,Real.dist_eq] at z
    exact (max_lt_iff.mp z).1
  refine ⟨M,m,fun x => (k x).trans_le (min_le_left _ _),v,?_⟩
  intro i mi j mj
  rcases le_total j c with l|l
  · exact u i mi j ⟨mj.1,l⟩
  intro _
  change (M (f i)).1 ≤ (M (f j)).1
  linarith only [gap i mi j ⟨l,mj.2⟩,(abs_lt.mp (mv i)).2,(abs_lt.mp (mv j)).1]

theorem trim_end (h : OrdArc J K p L t R) (m : b ∈ Ioo L t)
    (op : OpenHalves f L t R) (ct : ContinuousOn f (Icc L t)) :
    ∃ c ∈ Ioo b t, proj J K p c ≠ proj J K p b ∧ ∃ ε > 0,
      ∀ i ∈ Icc L b, ∀ j ∈ Icc c t, (f i).1 + ε + ε ≤ (f j).1 := by
  obtain ⟨x,mx,v⟩ := isCompact_Icc.exists_isMaxOn ⟨L,left_mem_Icc.mpr m.1.le⟩
    (ct.fst.mono (Icc_subset_Icc_right m.2.le))
  have l := op.below x ⟨mx.1,mx.2.trans_lt m.2⟩
  let ε := -(f x).1/3
  have q : (f x).1 + ε + ε < (f t).1 := by rw [op.zero]; unfold ε; linarith
  have a := (ct.fst t (right_mem_Icc.mpr h.lt.le)).eventually (lt_mem_nhds q)
  obtain ⟨u,w,⟨ut,tw⟩,e⟩ := mem_nhds_iff_exists_Ioo_subset.mp (eventually_nhdsWithin_iff.mp a)
  obtain ⟨c,⟨y,z⟩,d,_⟩ := h.skip (m.1.le.trans (le_max_left _ _)) (max_lt m.2 ut) h.tr.le
    (proj J K p b)
  obtain ⟨bc,uc⟩ := max_lt_iff.mp y
  refine ⟨c,⟨bc,z⟩,d,ε,by unfold ε; linarith,?_⟩
  intro i mi j mj
  exact (add_le_add_left (add_le_add_left (v mi) ε) ε).trans
    (e ⟨uc.trans_le mj.1,mj.2.trans_lt tw⟩ ⟨(m.1.trans bc).le.trans mj.1,mj.2⟩).le

end
end Tame.Level
end

/-! ## Intrexagon.MixedLower -/
section

/-! # Terminal forward pairs and free cuts on the lower side -/
namespace Tame.Angle
open Set Filter Topology Placed Chord Support
noncomputable section

variable {J : Camera} {K : Knot} {p t a b c d i j k x y z u v w s L R : ℝ} {D : Set ℝ}
  {C : Set Pt}
open Graph Level
open Turn Stack Flow
variable {M : Strip ≃ₜ Strip} {f : ℝ → Strip}

theorem lower_motion (h : OrdArc J K p L t R) (dust : CleanPlane J K p)
    (m : b ∈ Ioo L t) (g : Forward J K p L b t ∨ OrdinaryCut J K p L b t)
    (op : OpenHalves f L t R) (low : LowerBy (Chord.image J K p) f (Icc L t)) :
    LowerMotion f L b t := by
  have post := h.plain h.track.left Subset.rfl low
  obtain ⟨c,⟨bc,ct⟩,ne,ε,pos,gap⟩ := trim_end h m op post.cont
  apply LowerMotion.restore _ pos gap
  have u : Icc L c ⊆ Icc L t := Icc_subset_Icc_right ct.le
  have sub : Icc L c ⊆ Icc L R := u.trans h.track.left
  have cut : b ∈ Ioo L c := ⟨m.1,bc⟩
  have v : OrdArc J K p L c R := ⟨⟨m.1.trans bc,ct.trans h.tr,h.rp,h.pl,h.live⟩,h.core,h.off,h.bounds⟩
  have avoid (i) (mi : i ∈ Icc L c) : f i ∉ abovePlane := (op.below i ⟨mi.1,mi.2.trans_lt ct⟩).not_ge
  have src : CutSource J K p .plane L b c (Ico L b) (Ioc b c) := by
    rcases g with ⟨a,y,q⟩|z
    · exact .forward y ⟨q.pair,fun _ x _ y => q.stop _ (u x) _ (u y)⟩
    exact .ordinary rfl ⟨z.ab,bc,z.away,z.skips,
      fun _ mi _ mj => z.miss _ mi _ (Icc_subset_Icc_right ct.le mj)⟩
  have mc := right_mem_Icc.mpr (m.1.trans bc).le
  have diff : (f c).2 ≠ (f b).2 := fun e =>
    ne ((low.fixed (u mc)).symm.trans (e.trans (low.fixed (Ioo_subset_Icc_self m))))
  obtain ⟨fr,o⟩ := (h.plain sub u low).opens v dust (.inl ⟨rfl,rfl⟩) cut src diff
    above_closed above_safe (.inr ⟨bc,le_rfl⟩) (fun _ x y => (avoid _ x y).elim)
    (fun y => (avoid _ mc y).elim)
  simpa only [insert_right_Ico cut.1.le,insert_left_Ioc cut.2.le] using fr.finish_ordered Tip.repaired o

theorem MixedArc.lower (h : MixedArc J K p L t R) (s : Scene J K t D C p)
    (g : OftenForward J K p L t ∨ OftenFree J K p L t) : LeftRule J K p L t R := by
  have q : ∃ᶠ b in 𝓝[<] t, Forward J K p L b t ∨ OrdinaryCut J K p L b t :=
    g.elim (fun v => v.mono fun _ e => Or.inl e) (fun v => v.mono fun _ e => Or.inr e.2)
  intro f op low δ pos
  obtain ⟨b,m,y⟩ := frequently_iff.mp q (Ioo_mem_nhdsLT (max_lt h.lt (sub_lt_self _ pos)))
  obtain ⟨M,a,k,z,o⟩ := lower_motion h.toOrdArc s.dust ⟨(max_lt_iff.mp m.1).1,m.2⟩ y op low δ pos
  exact ⟨b,m,M,a,k,fun _ i => z i,Or.inl o⟩

end
end Tame.Angle
end

/-! ## Intrexagon.MixedTriangle -/
section

/-! # Three pairwise weak lower returns cannot all leave the cone -/
namespace Tame.Angle
open Set Filter Topology Placed Chord Support
noncomputable section

variable {J : Camera} {K : Knot} {p t a b c d i j k x y z u v w r s L R : ℝ} {D F V : Set ℝ}
  {A : Pt} {C H U : Set Pt}
open Graph Level
variable {l : ℝ}
open Turn Stack Flow
variable {f : ℝ → Strip} {S T' : Set ℝ}

theorem Axis.Agrees.trans {A : Pt} {F G H : Axis} (u : F.Agrees G C A) (v : G.Agrees H C A) :
    F.Agrees H C A := by
  obtain ⟨U,a,b⟩ := u
  obtain ⟨V,k,q⟩ := v
  refine ⟨U ∩ V,inter_mem a k,?_⟩
  intro x m y n e
  have p := mul_pos (b x m.1 y n.1 e) (q x m.2 y n.2 e)
  apply pos_of_mul_pos_right _ (sq_nonneg (G.col (x-y)))
  linarith only [p]

theorem Scene.lower_sides (s : Scene J K t D C p)
    (a : Bond J K p i t) (b : Bond J K p j t)
    (d : Bond J K p i j) (w : ¬ OrdinaryFull J K p i j) :
    ∃ F : Axis, F.Shows C (proj J K t p) ∧ F.PlacedOn J K t p i 1 ∧ F.PlacedOn J K t p j (-1) := by
  have si := angle_lower s.world.faithful s.neg a
  have sj := angle_lower s.world.faithful s.neg b
  obtain ⟨x,y,m,S,T',n,h⟩ := persistent s.regular s.neg d w
  obtain ⟨g,q⟩ := h.graph n s.sel.cover (Or.inr si) (Or.inr sj) (s.broad x y n)
  obtain ⟨u,v,_⟩ := h.sides q s.sel.cover si sj d
  refine ⟨⟨x,y,g,1,n,one_ne_zero⟩,q,?_,?_⟩
  · simpa only [Axis.PlacedOn,mul_one] using u
  simpa only [Axis.PlacedOn,mul_one] using v

def LowerWeak (J : Camera) (K : Knot) (p i j : ℝ) :=
  Bond J K p i j ∧ ¬ OrdinaryFull J K p i j

theorem Scene.triangle (s : Scene J K t D C p)
    (a : Bond J K p i t) (b : Bond J K p j t) (c : Bond J K p k t)
    (u : LowerWeak J K p i j) (v : LowerWeak J K p i k) (d : LowerWeak J K p j k)
    (x : ¬ OnCone J K t C i) (y : ¬ OnCone J K t C k) : OnCone J K t C j := by
  obtain ⟨F,f,fi,fj⟩ := s.lower_sides a b u.1 u.2
  obtain ⟨G,g,gi,gk⟩ := s.lower_sides a c v.1 v.2
  obtain ⟨H,h,hj,hk⟩ := s.lower_sides b c d.1 d.2
  have q := f.same_side g (angle_lower s.world.faithful s.neg a) a.low one_ne_zero fi gi x
  have w := g.same_side h (angle_lower s.world.faithful s.neg c) c.low
    (neg_ne_zero.mpr one_ne_zero) gk hk y
  exact f.opposite h (angle_lower s.world.faithful s.neg b) b.low (neg_ne_zero.mpr one_ne_zero)
    fj (by rwa [neg_neg]) (q.trans w) s.angle

theorem MixedArc.weak_after (h : MixedArc J K p L t R) (n : ¬ OftenForward J K p L t)
    (m : i ∈ Ico L t) (a : Bond J K p i t) :
    ∀ᶠ j in 𝓝[<] t, Bond J K p j t → LowerWeak J K p i j := by
  have z : ¬ ∃ᶠ j in 𝓝[<] t, Force J K p i j := fun u => n (h.fixed m u)
  filter_upwards [not_frequently.mp z,((alt_ct a.high).eventually
    (lt_mem_nhds a.lt)).filter_mono nhdsWithin_le_nhds] with j q l b
  have g : Bond J K p i j := ⟨a.low,b.low,a.same.trans b.same.symm,l⟩
  exact ⟨g,fun w => q ⟨g,w⟩⟩

theorem MixedArc.on_cone (h : MixedArc J K p L t R) (s : Scene J K t D C p)
    (n : ¬ OftenForward J K p L t) :
    ∀ᶠ i in 𝓝[<] t, Bond J K p i t → OnCone J K t C i := by
  by_contra z
  have w : ∃ᶠ i in 𝓝[<] t, i ∈ Ioo L t ∧ Bond J K p i t ∧ ¬ OnCone J K t C i :=
    ((not_eventually.mp z).and_eventually (eventually_mem_set.mpr (Ioo_mem_nhdsLT h.lt))).mono
      fun _ e => ⟨e.2,not_imp.mp e.1⟩
  obtain ⟨i,mi,a,p⟩ := w.exists
  have u := h.weak_after n (Ioo_subset_Ico_self mi) a
  obtain ⟨j,⟨mj,b,q⟩,d⟩ := (w.and_eventually u).exists
  obtain ⟨k,⟨_,c,r⟩,e,f⟩ := (w.and_eventually (u.and (h.weak_after n (Ioo_subset_Ico_self mj) b))).exists
  exact q (s.triangle a b c (d b) (e c) (f c) p r)

end
end Tame.Angle
end

/-! ## Intrexagon.MixedBarrier -/
section

/-! # A common open region for all lower exterior contacts -/
namespace Tame.Angle
open Set Filter Topology Placed Chord Support
noncomputable section

variable {J : Camera} {K : Knot} {p t a b c d i j x v w s : ℝ} {D E : Set ℝ} {C U : Set Pt}
open Graph Level
open Engulf

theorem lower_reciprocal (n : depth J K t p < 0)
    (b : Bond J K p i j) (a : Bond J K p j t) :
    reciprocal J K t p i < reciprocal J K t p j :=
  (inv_lt_inv₀ (factor_positive n b.low (b.lt.trans a.lt)) (factor_positive n b.high a.lt)).mpr
    (factor_lt n b.low b.high b.lt)

theorem Scene.lower_cover (s : Scene J K t D C p)
    (a : Bond J K p i t) (c : IsCompact E) (n : E.Nonempty)
    (w : ∀ j ∈ E, LowerWeak J K p j i) :
    ∃ U, Side U (proj J K p t) ∧ (∀ j ∈ E, ∀ᶠ x in 𝓝 j, proj J K p x ∈ closure U) ∧
      ∀ᶠ x in 𝓝 i, proj J K p x ∉ U ∧
        (proj J K p x ∈ closure U → proj J K p x ∈ weak J K p (ordinary J K p)) := by
  have si := angle_lower s.world.faithful s.neg a
  refine s.cover_barriers c n si a.low ?_
  intro j v
  obtain ⟨d,b⟩ := w j v
  have jt : Bond J K p j t := ⟨d.low,a.high,d.same.trans a.same,d.lt.trans a.lt⟩
  exact s.barrier d b (angle_lower s.world.faithful s.neg jt) si
    (factor_positive s.neg jt.low jt.lt).ne' (lower_reciprocal s.neg d a)

end
end Tame.Angle
end

/-! ## Intrexagon.MixedWeak -/
section

/-! # Away from forward cuts the late lower returns are pairwise weak -/
namespace Tame.Angle
open Set Filter Topology Placed Chord Support
noncomputable section

variable {J : Camera} {K : Knot} {p t a b c d i j k x y u v w r s L R : ℝ} {D E F : Set ℝ}
  {C : Set Pt}
open Graph Level
variable {l : ℝ}
open Turn Stack Flow
variable {f : ℝ → Strip}

def LowQuiet (J : Camera) (K : Knot) (p L t : ℝ) :=
  ∀ i ∈ Ico L t, ∀ j ∈ Ico L t, proj J K p i = proj J K p t →
    Bond J K p i j → ¬ OrdinaryFull J K p i j

theorem MixedArc.convex_frame (h : MixedArc J K p L t R) (s : Scene J K t D C p)
    (l : LowLeft J K t p) (n : ¬ OftenForward J K p L t) :
    ∃ F : Axis, F.Shows C (proj J K t p) ∧ F.Curved (proj J K t p) := by
  obtain ⟨i,⟨⟨a,_⟩,v⟩,ni⟩ := (l.and_eventually (h.on_cone s n)).and_eventually
    (eventually_mem_set.mpr (Ioo_mem_nhdsLT h.lt)) |>.exists
  obtain ⟨j,⟨b,_⟩,w⟩ := (l.and_eventually (h.weak_after n (Ioo_subset_Ico_self ni) a)).exists
  obtain ⟨d,y⟩ := w b
  obtain ⟨u,k,_,_,_,g,_,q,_,_,o⟩ := weak_order s.sel
    (angle_lower s.world.faithful s.neg a) (angle_lower s.world.faithful s.neg b) d y (Or.inl (v a))
  have lt := lower_reciprocal s.neg d b
  have o' := (o.resolve_right (fun r => lt.not_gt r.1)).2
  rw [proj_look] at o'
  refine ⟨⟨u,k,g,1,q.nz,one_ne_zero⟩,q,?_⟩
  simpa only [Axis.Curved,one_mul] using q.strict s.angle s.view.rich s.view.faithful o'

theorem MixedArc.quiet_arc (h : MixedArc J K p L t R) (s : Scene J K t D C p)
    (b : Scene J K.back (backwards t) E C (-p)) (m : ¬ Higher J K t p)
    (l : LowLeft J K t p) (r : FullRight J K t p) (n : ¬ OftenForward J K p L t) :
    ∃ L' R', MixedArc J K p L' t R' ∧ LowQuiet J K p L' t := by
  obtain ⟨F,f,c⟩ := h.convex_frame s l n
  obtain ⟨L',R',k,d⟩ := s.mixed_arc b m l r (eventually_nhdsWithin_iff.mp (h.on_cone s n))
  have on (i) (mi : i ∈ Ico L' t) (v : Bond J K p i t) : OnCone J K t C i :=
    d (k.track.left (Ico_subset_Icc_self mi)) mi.2 v
  refine ⟨L',R',k,?_⟩
  intro i mi j mj e v
  have a := (k.low _ mi e).1
  have w := (k.low _ mj (v.same.symm.trans e)).1
  have x := angle_lower s.world.faithful s.neg a
  have y := angle_lower s.world.faithful s.neg w
  exact f.comparison s.angle c s.neg x y v (Or.inl (factor_positive s.neg w.low w.lt))
    (f.on_side x (on i mi a) 1) (f.on_side y (on j mj w) (-1))

theorem Backward.off (g : Backward J K p L b t) (h : MixedArc J K p L t R)
    (q : LowQuiet J K p L t) (m : b ∈ Ioo L t) : proj J K p b ≠ proj J K p t := by
  obtain ⟨d,y,w⟩ := g
  intro e
  exact q d ⟨(m.1.trans y.1).le,y.2⟩ b (Ioo_subset_Ico_self m) (w.active.bond.same.trans e)
    w.active.bond (w.active.ordinary (h.off _ (h.track.left (Ioo_subset_Icc_self m))))

end
end Tame.Angle
end

/-! ## Intrexagon.UpperData -/
section

/-! # Data for a backward comparison with the last parameter temporarily omitted -/
namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear
variable {J : Camera} {K : Knot} {p t a b c d i j k x y z L l : ℝ} {f g : ℝ → Strip} {δ : ℝ}
  {M : Strip ≃ₜ Strip} {u v : Z}
open Engulf

structure Pending (J : Camera) (K : Knot) (p : ℝ) (f : ℝ → Strip) (L b t : ℝ) : Prop
    extends Ascent f L b t where
  off : ordinate J K p b ≠ 0
  apart : (f t).2 ≠ (f b).2
  traces : Traced J K p f (Icc L t) (Ioo b t) (Ico L b)
  fiber : CutFiber J K p f (Icc L t) (Ioc b t) (Ico L b) b

structure LocalStep (f : ℝ → Strip) (L b t : ℝ) (M : Strip ≃ₜ Strip) : Prop where
  height : ∀ x, (M x).1 = x.1
  thin : ∀ v, Thin (M ∘ f) (Icc L t) v
  center : M (f t) = f t
  cut : ∀ᶠ v in 𝓝 (f b).2, ∀ x : Strip, x.2 = v → M x = x
  kept : ∀ i ∈ Icc L t, ∀ j ∈ Icc L t, adverse f (Ioo b t) (Ico L b) i j →
    (M (f i)).2 = (M (f j)).2 → Still f (Icc L t) M i ∧ Still f (Icc L t) M j

theorem Ascent.open_pieces (h : Ascent f L b t) :
    Pieces f (Icc L t) (Ioo b t) (Ico L b) :=
  ⟨isCompact_Icc,h.cont,h.inj,h.inner,Ico_subset_Icc_self.trans h.exterior⟩

theorem Pending.errors (h : Pending J K p f L b t) (dust : Graph.CleanPlane J K p) :
    WeakErrors f (Icc L t) (Ioo b t) (Ico L b) :=
  h.traces.errors h.open_pieces dust.sparse

theorem LocalStep.at_cut (u : LocalStep f L b t M) : M (f b) = f b :=
  u.cut.self_of_nhds _ rfl

theorem LocalStep.survive (u : LocalStep f L b t M) (c : ContinuousOn f (Icc L t))
    (m : i ∈ Icc L t) (e : ((M ∘ f) i).2 = ((M ∘ f) b).2) :
    (f i).2 = (f b).2 ∧ Still f (Icc L t) M i := by
  simp only [Function.comp_apply,u.at_cut] at e
  have d := M.injective (u.cut.self_of_nhds _ e)
  have x : (f i).2 = (f b).2 := (congrArg Prod.snd d).symm.trans e
  refine ⟨x,?_⟩
  have k : Tendsto (fun j => (f j).2) (𝓝[Icc L t] i) (𝓝 (f b).2) := x ▸ c.snd i m
  exact (k.eventually u.cut).mono fun _ y => y _ rfl

theorem Pending.next (h : Pending J K p f L b t) (u : LocalStep f L b t M)
    (dust : Graph.CleanPlane J K p) : Pending J K p (M ∘ f) L b t := by
  have k := h.open_pieces
  have d := k.mapped M
  have tr : Traced J K p (M ∘ f) (Icc L t) (Ioo b t) (Ico L b) := by
    intro i mi j mj l e
    simp only [Function.comp_apply,u.height] at l
    obtain ⟨y,x⟩ := u.kept _ (k.last mj) _ (k.first mi) ⟨mj,mi,l⟩ e.symm
    simp only [Function.comp_apply,y.at_point (k.last mj),x.at_point (k.first mi)] at e
    have s := h.traces _ mi _ mj l e
    exact ⟨s.aligned,s.off,s.weak,s.high.still x,s.low.still y⟩
  have small := (tr.errors d dust.sparse).small
  rw [← adverse_bad d] at small
  refine ⟨⟨h.cut,d.cont,d.inj,u.thin,small,(u.height _).trans h.zero,
    fun _ m => (u.height _).trans_lt (h.negative _ m)⟩,h.off,?_,tr,fun e => (h.off e).elim,?_⟩
  · simpa only [Function.comp_apply,u.center,u.at_cut] using h.apart
  intro _ i mi e
  obtain ⟨v,w⟩ := u.survive h.cont mi e
  obtain ⟨a,g⟩ := h.fiber.2 h.off i mi v
  refine ⟨a.still w,?_⟩
  intro j mj y l
  simp only [Function.comp_apply,u.height] at l
  exact g j mj (u.survive h.cont mj y).1 l

theorem LocalStep.near_cut (h : EqOn M id (wall (f t).2 δ))
    (z : δ < dist (f b).2 (f t).2) :
    ∀ᶠ v in 𝓝 (f b).2, ∀ x : Strip, x.2 = v → M x = x := by
  filter_upwards [(continuous_id.dist continuous_const).continuousAt.eventually
    (lt_mem_nhds z)] with v w x e
  exact h (show x.2 ∉ ball (f t).2 δ from fun m => w.not_gt (e ▸ m))

end
end Tame.Level
end

/-! ## Intrexagon.UpperClear -/
section

/-! # Clearing open conflicts over the terminal projection -/
namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear
variable {J : Camera} {K : Knot} {p t a b d i j k x y L l r : ℝ} {f g : ℝ → Strip} {P V : Set ℝ}
  {δ ε : ℝ} {M : Strip ≃ₜ Strip} {u v : Z}
open Engulf

def Unblocked (f : ℝ → Strip) (L b t : ℝ) :=
  (f t).2 ∉ ErrorFootprint f (Ioo b t) (Ico L b)

def Prepares (f : ℝ → Strip) (P : (ℝ → Strip) → Prop) :=
  ∀ ε > 0, ∃ M : Strip ≃ₜ Strip, PL.Made M ∧ Stack.Small M ε ∧ EqOn M id abovePlane ∧
    P (M ∘ f)

theorem Pending.unblock (h : Pending J K p f L b t) (dust : Graph.CleanPlane J K p)
    (w : ∀ i ∈ Ioo b t, (f i).2 = (f t).2 →
      (∃ j ∈ Icc L b, (f j).2 = (f t).2 ∧ (f j).1 < (f i).1) →
      ∃ V ∈ 𝓝 i, SkyAt f L b t t {t} V) :
    Prepares f (fun g => Pending J K p g L b t ∧ Unblocked g L b t) := by
  intro ε a
  obtain ⟨δ,p,l⟩ := exists_between (lt_min (dist_pos.mpr h.apart.symm) (half_pos a))
  obtain ⟨far,sm⟩ := lt_min_iff.mp l
  obtain ⟨M,g,fixed,marks,rigid⟩ := solo_repair (F := abovePlane) (b:=t) (l:=b) (r:=t) (X:={t})
    h.open_pieces (h.errors dust) h.thin ⟨rfl,singleton_subset_iff.mpr h.marks.1⟩ p
    (fun mi _ _ => mi) (fun i mi y j mj e lt => w i mi y ⟨j,Ico_subset_Icc_self mj,e,lt⟩)
  have step : LocalStep f L b t M :=
    ⟨g.height,g.thin,marks t rfl,LocalStep.near_cut g.fixed far,rigid⟩
  exact ⟨M,g.approx,fun x => (wall_small g.fixed g.height p x).trans (by linarith),
    fixed,h.next step dust,g.clear⟩

end
end Tame.Level
end

/-! ## Intrexagon.UpperSweep -/
section

/-! # A sweep near the final projection and away from the backward cut -/
namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear
variable {J : Camera} {K : Knot} {p t a b c d i j k x y z L l r : ℝ} {f g : ℝ → Strip}
  {D V : Set ℝ} {ε : ℝ} {M : Strip ≃ₜ Strip} {u v : Z}

def InOrderNear (f : ℝ → Strip) (L b t : ℝ) :=
  ∀ᶠ v in 𝓝 (f t).2, v ∉ ErrorFootprint f (Ioo b t) (Ico L b)

theorem Pending.uniform (h : Pending J K p f L b t) (dust : Graph.CleanPlane J K p)
    (k : u ∉ ({(f t).2,(f b).2} : Set Z)) :
    UniformAt f (Icc L t) (adverse f (Ioo b t) (Ico L b)) u := by
  obtain ⟨a,r⟩ := interval_ranks (s:=L) (t:=t) (show u ≠ (f b).2 from fun e => k (.inr e))
  have d : Disjoint (Ioo b t) (Ico L b) := disjoint_left.mpr fun _ x y => x.1.not_gt y.2
  refine weak_uniform h.open_pieces d ?_ a (h.errors dust).cones
  intro i mi
  have it := mi.1.2.lt_of_ne (fun e => k (Or.inl (mi.2.symm.trans (by rw [e]))))
  filter_upwards [r i mi,self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds it)]
    with j z mj jt
  exact ⟨fun m => ⟨(z.mp ⟨m.1,mj.2⟩).1,it⟩,fun m => ⟨(z.mpr ⟨m.1,mi.1.2⟩).1,jt⟩⟩

theorem Pending.sweep (h : Pending J K p f L b t) (dust : Graph.CleanPlane J K p)
    (o : Unblocked f L b t) :
    Prepares f (fun g => Pending J K p g L b t ∧ InOrderNear g L b t) := by
  let S := adverse f (Ioo b t) (Ico L b)
  obtain ⟨U,V,ou,ov,dis,a,c,cov⟩ := h.small.separate isClosed_singleton isClosed_singleton
    (disjoint_singleton.mpr h.apart)
  have mt : (f t).2 ∈ U := a rfl
  have mb : (f b).2 ∈ V := c rfl
  have cl := compact_bad isCompact_Icc h.cont S
  have td := thin_closure isCompact_Icc h.cont h.small
    ((finite_singleton (f b).2).insert (f t).2) (fun _ => h.uniform dust)
  have plan (v) (m : v ∈ closure (bad f (Icc L t) S) ∩ (U \ {(f t).2})) :
      UniformAt f (Icc L t) S v ∧ Clear.Free f (Icc L t) abovePlane v := by
    have n : v ≠ (f t).2 := m.2.2
    refine ⟨h.uniform dust (fun e => e.elim n fun x =>
      disjoint_left.mp dis m.2.1 ((show v = (f b).2 from x).symm ▸ mb)),?_⟩
    intro i mi e
    rcases mi.1.2.eq_or_lt with eq|l
    · subst i; exact n mi.2.symm
    exact (h.negative _ ⟨mi.1.1,l⟩).not_ge e
  intro ε pos
  obtain ⟨D,d,M,g,sm⟩ := global_sweep (h.cut.1.trans h.cut.2) h.cont h.inj h.thin above_closed
    h.small cl td (ou.sdiff isClosed_singleton) plan pos
  have fixed (x : Strip) (m : x.2 ∈ V) : M x = x :=
    g.outside _ (fun y => disjoint_left.mp dis (d y).1 m)
  have ct : M (f t) = f t := g.fixed h.zero.ge
  have past {i j} (mi : i ∈ Icc L t) (mj : j ∈ Icc L t) (y : S i j)
      (e : (M (f i)).2 = (M (f j)).2) :
      M (f i) = f i ∧ M (f j) = f j ∧ (f i).2 ∈ V ∧ (f j).2 ∈ V := by
    obtain ⟨x,z,q⟩ := g.remaining i mi j mj y e
    rw [x,z] at e
    have bad' : (f i).2 ∈ bad f (Icc L t) S := ⟨i,mi,j,mj,y,rfl,e.symm⟩
    have n : (f i).2 ≠ (f t).2 := by
      intro u
      exact o ⟨j,⟨y.2.1,i,y.1,y.2.2,e.symm⟩,e.symm.trans u⟩
    have t' : (f i).2 ∈ V := (cov bad').resolve_left (fun b => q ⟨subset_closure bad',b,n⟩)
    exact ⟨x,z,t',e ▸ t'⟩
  have step : LocalStep f L b t M := by
    refine ⟨g.height,g.thin h.thin ordConnected_Icc,ct,?_,?_⟩
    · filter_upwards [ov.mem_nhds mb] with v m x e
      exact fixed x (e.symm ▸ m)
    intro i mi j mj y e
    obtain ⟨_,_,s,t⟩ := past mi mj y e
    exact ⟨((h.cont.snd i mi).eventually (ov.mem_nhds s)).mono (fun _ => fixed _),
      ((h.cont.snd j mj).eventually (ov.mem_nhds t)).mono (fun _ => fixed _)⟩
  refine ⟨_,g.approx,sm,g.fixed,h.next step dust,?_⟩
  unfold InOrderNear
  rw [Function.comp_apply,ct]
  filter_upwards [ou.mem_nhds mt] with v z
  rintro ⟨j,⟨mj,i,mi,l,e⟩,rfl⟩
  simp only [Function.comp_apply,g.height] at l
  obtain ⟨_,y,_,w⟩ := past (h.open_pieces.last mi) (h.open_pieces.first mj) ⟨mi,mj,l⟩ e.symm
  simp only [Function.comp_apply,y] at z
  exact disjoint_left.mp dis z w

end
end Tame.Level
end

/-! ## Intrexagon.UpperTip -/
section

/-! # The last parameter is a single tip above the exterior visits -/
namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear
variable {J : Camera} {K : Knot} {p t a b c d i j k x y z L l r : ℝ} {f g : ℝ → Strip} {u v : Z}
open Tip

structure TipGap (f : ℝ → Strip) (L b t l a c r : ℝ) : Prop where
  cut : b ∈ Ioo L t
  hit : (f t).2 ∈ shadow f (Icc L b)
  la : l < a
  cr : c < r
  neg : r < 0
  all : ∀ j ∈ Icc L b, (f j).1 < c
  near : ∀ j ∈ Icc L b, (f j).2 = (f t).2 → a < (f j).1
  low : ∀ i ∈ Ico b t, (f i).2 = (f t).2 → (f i).1 < l

theorem Ascent.closed_inner (h : Ascent f L b t) : Icc b t ⊆ Icc L t :=
  Icc_subset_Icc h.cut.1.le le_rfl

theorem Pending.tip_gap (h : Pending J K p f L b t) (o : InOrderNear f L b t)
    (hit : (f t).2 ∈ shadow f (Icc L b)) :
    ∃ l a c r, TipGap f L b t l a c r := by
  have comp := visits_compact isCompact_Icc (h.cont.mono h.exterior) (f t).2
  have vn : (visits f (Icc L b) (f t).2).Nonempty := by
    obtain ⟨i,m,e⟩ := hit
    exact ⟨i,m,e⟩
  obtain ⟨j,mj,p⟩ := comp.exists_isMinOn vn (h.cont.fst.mono (fun _ v => h.exterior v.1))
  obtain ⟨k,mk,q⟩ := isCompact_Icc.exists_isMaxOn ⟨j,mj.1⟩ (h.cont.fst.mono h.exterior)
  obtain ⟨c,kc,cn⟩ := exists_between (h.negative k ⟨mk.1,mk.2.trans_lt h.cut.2⟩)
  obtain ⟨r,cr,rn⟩ := exists_between cn
  have jb := mj.1.2.lt_of_ne (fun d => h.apart (mj.2.symm.trans (by rw [d])))
  have miss : f j ∉ f '' Icc b t := by
    rintro ⟨i,m,e⟩
    exact jb.not_ge ((h.inj (h.closed_inner m) (h.exterior mj.1) e) ▸ m.1)
  obtain ⟨ρ,u,y⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((isCompact_Icc.image_of_continuousOn (h.cont.mono h.closed_inner)).isClosed.isOpen_compl.mem_nhds miss)
  obtain ⟨a,la,aj⟩ := exists_between (sub_lt_self (f j).1 u)
  refine ⟨_,_,_,_,h.cut,hit,la,cr,rn,fun _ m => (q m).trans_lt kc,
    fun i m e => aj.trans_le (p (show i ∈ visits f (Icc L b) (f t).2 from ⟨m,e⟩)),?_⟩
  intro i mi e
  have bi := mi.1.lt_of_ne (fun d => h.apart (e.symm.trans (by rw [d])))
  have ord : (f i).1 ≤ (f j).1 := le_of_not_gt fun v =>
    (show (f t).2 ∉ ErrorFootprint f (Ioo b t) (Ico L b) from o.self_of_nhds)
      ⟨i,⟨⟨bi,mi.2⟩,j,⟨mj.1.1,jb⟩,v,e.trans mj.2.symm⟩,e⟩
  by_contra! n
  apply y _ (mem_image_of_mem f (Ico_subset_Icc_self mi))
  rw [mem_closedBall,Prod.dist_eq,e,mj.2,dist_self,max_le_iff,Real.dist_eq,
    abs_of_nonpos (sub_nonpos.mpr ord)]
  exact ⟨by linarith,u.le⟩

structure ShortEnd (f : ℝ → Strip) (b t l r : ℝ) (E X : Set Z) : Prop where
  tip : SoleTip X (f t).2
  once : E ∩ X ⊆ {(f t).2}
  near : ∃ ρ > 0, ∀ i ∈ Icc b t, dist (f i).2 (f t).2 < ρ →
    (f i).1 < l ∨ (r < (f i).1 ∧ (f i).2 ∈ X)

theorem Pending.tip (h : Pending J K p f L b t) (o : InOrderNear f L b t)
    (g : TipGap f L b t l a c r) :
    ∃ X, ShortEnd f b t l r (shadow f (Icc L b)) X := by
  have k := h.cont.mono h.closed_inner
  have mt := right_mem_Icc.mpr h.cut.2.le
  obtain ⟨j,mj,e⟩ := g.hit
  have lr := g.la.trans ((g.near j mj e).trans ((g.all _ mj).trans g.cr))
  have z : r < (f t).1 := g.neg.trans_eq h.zero.symm
  have gap : ∀ᶠ i in 𝓝[Icc b t] t, b < i ∧ r < (f i).1 ∧
      (f i).2 ∉ ErrorFootprint f (Ioo b t) (Ico L b) ∧ (f i).2 ≠ (f b).2 :=
    Filter.Eventually.and (mem_nhdsWithin_of_mem_nhds (lt_mem_nhds h.cut.2))
      (((k.fst t mt).eventually (lt_mem_nhds z)).and
        (((k.snd t mt).eventually o).and ((k.snd t mt).eventually_ne h.apart)))
  obtain ⟨x,y,xy,d,n,w⟩ := Tip.window h.cut.2 mt gap
  have yt := (d (right_mem_Icc.mpr xy.le)).2.antisymm (mem_of_mem_nhdsWithin mt n).2
  subst y
  let X := shadow f (Icc x t)
  refine ⟨X,⟨fun i => (f i).2,x,t,t,xy,Or.inr rfl,k.snd.mono d,rfl,rfl,?_⟩,?_,?_⟩
  · intro i mi a
    exact mi.2.eq_or_lt.resolve_right fun it =>
      lr.not_gt ((w i mi).2.1.trans (g.low i ⟨(w i mi).1.le,it⟩ a))
  · rintro _ ⟨⟨v,mv,y⟩,i,mi,rfl⟩
    rcases mi.2.eq_or_lt with a|a
    · subst i; rfl
    have u := (w i mi)
    have vb := mv.2.lt_of_ne (fun e => u.2.2.2 (y.symm.trans (by rw [e])))
    exact (u.2.2.1 ⟨i,⟨⟨u.1,a⟩,v,⟨mv.1,vb⟩,
      (g.all v mv).trans (g.cr.trans u.2.1),y.symm⟩,rfl⟩).elim
  apply Tip.localize (p:=fun i => (f i).1 < l ∨ (r < (f i).1 ∧ (f i).2 ∈ X)) isCompact_Icc k.snd
  intro i mi e
  rcases mi.2.eq_or_lt with q|q
  · subst i
    exact (eventually_mem_set.mpr n).mono fun j m => Or.inr ⟨(w _ m).2.1,j,m,rfl⟩
  exact ((k.fst i mi).eventually (gt_mem_nhds (g.low i ⟨mi.1,q⟩ e))).mono fun _ a => Or.inl a

end
end Tame.Level
end

/-! ## Intrexagon.UpperPush -/
section

/-! # Extending a planar separation over the band of exterior heights -/
namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear
variable {J : Camera} {K : Knot} {p t a b c d i j k x y z L l r : ℝ} {f g : ℝ → Strip} {δ : ℝ}
  {M : Strip ≃ₜ Strip} {u v : Z}
open Tip
variable {G : Z ≃ₜ Z} {X : Set Z} {ρ : ℝ}

structure EndPush (f : ℝ → Strip) (L b t l a c r ρ : ℝ) (X : Set Z)
    (G : Z ≃ₜ Z) (M : Strip ≃ₜ Strip) : Prop where
  shuttle : Shuttle M (f t).2 l r ρ
  tiny : ρ < dist (f b).2 (f t).2
  ext : ∀ j ∈ Icc L b, dist (f j).2 (f t).2 < ρ → (f j).1 ∈ Ioo a c
  core : ∀ i ∈ Icc b t, dist (f i).2 (f t).2 < ρ →
    (f i).1 < l ∨ (r < (f i).1 ∧ (f i).2 ∈ X)
  acts : ∀ x : Strip, x.1 ∈ Ioo a c → (M x).2 = G x.2
  separate : ∀ j ∈ Icc L b, G (f j).2 ∉ X
  tip : (f t).2 ∈ X

theorem Pending.push (h : Pending J K p f L b t) (o : InOrderNear f L b t)
    (g : TipGap f L b t l a c r) (p : 0 < δ) :
    ∃ ρ > 0, ρ < δ/2 ∧ ∃ X G M, EndPush f L b t l a c r ρ X G M := by
  obtain ⟨X,y⟩ := h.tip o g
  let E := shadow f (Icc L b)
  have k := h.cont.mono h.exterior
  have comp : IsCompact E := isCompact_Icc.image_of_continuousOn k.snd
  have conn : IsPreconnected E := isPreconnected_Icc.image _ k.snd
  obtain ⟨i,mi,ne⟩ := Tip.separates (h.thin (f t).2) h.cut.1 h.exterior
  have more : ∃ v ∈ E, v ≠ (f t).2 := ⟨_,⟨i,mi,rfl⟩,ne⟩
  obtain ⟨α,pa,near⟩ := Tip.localize (p := fun i => (f i).1 ∈ Ioo a c)
    (v := (f t).2) isCompact_Icc k.snd
    (fun j m e => (k.fst j m).eventually (Ioo_mem_nhds (g.near j m e) (g.all j m)))
  obtain ⟨β,pb,core⟩ := y.near
  obtain ⟨ρ,pos,m⟩ := exists_between (lt_min (lt_min pa pb)
    (lt_min (half_pos p) (dist_pos.mpr h.apart.symm)))
  obtain ⟨⟨v,w⟩,d,z⟩ := (lt_min_iff.mp m).imp lt_min_iff.mp lt_min_iff.mp
  obtain ⟨G,ag,sp,clear⟩ := Tip.separate comp conn g.hit more y.tip y.once ρ pos
  obtain ⟨s,t',q,full,off⟩ := cutoff g.la g.cr
  obtain ⟨M,ap,e⟩ := sp.taper ag pos t' (fun x => (q x).1)
  refine ⟨ρ,pos,d,X,G,M,⟨ap,?_,?_,?_⟩,z,fun _ m u => near _ m (u.trans v),
    fun _ m u => core _ m (u.trans w),?_,fun j m => clear _ ⟨j,m,rfl⟩,?_⟩
  · intro x
    rw [e,tube]
  · intro x n
    rw [e,tube,off _ n]
    simp [pinch]
  · intro x n
    rw [e,tube,sp.pinch_fixed (by rw [abs_of_nonneg (q _).1]; exact (q _).2) n]
  · intro x u
    rw [e,tube,full _ (Ioo_subset_Icc_self u),pinch_one]
  obtain ⟨g',x,y',z',xz,v',_,rfl,k',_⟩ := y.tip
  exact ⟨y',v'.elim (fun e => e ▸ left_mem_Icc.mpr xz.le) (fun e => e ▸ right_mem_Icc.mpr xz.le),k'⟩

theorem EndPush.inner (u : EndPush f L b t l a c r ρ X G M)
    (m : i ∈ Icc b t) : M (f i) = f i := by
  rcases lt_or_ge (dist (f i).2 (f t).2) ρ with d|d
  · exact u.shuttle.out _ (fun y => (u.core i m d).elim (fun e => e.not_gt y.1)
      (fun e => e.1.not_gt y.2))
  exact u.shuttle.stop _ d

theorem EndPush.thin (u : EndPush f L b t l a c r ρ X G M) (h : Ascent f L b t) :
    ∀ v, Thin (M ∘ f) (Icc L t) v := by
  apply thin_of_changed ordConnected_Icc h.thin
  intro i mi n
  have ib := lt_of_not_ge fun z => n (u.inner ⟨z,mi.2⟩)
  have d := lt_of_not_ge (fun v => n (u.shuttle.stop _ v))
  have y := u.ext i ⟨mi.1,ib.le⟩ d
  exact ⟨G,((h.cont.fst i mi).eventually (isOpen_Ioo.mem_nhds y)).mono fun _ => u.acts _⟩

end
end Tame.Level
end

/-! ## Intrexagon.UpperFinish -/
section

/-! # The last parameter can now be included in every comparison -/
namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear
variable {J : Camera} {K : Knot} {p t a b c d i j k x y z L l r R : ℝ} {f g : ℝ → Strip} {ε : ℝ}
  {M : Strip ≃ₜ Strip} {u v : Z}
open Tip
variable {G : Z ≃ₜ Z} {X : Set Z} {ρ : ℝ}

def Sealed (f : ℝ → Strip) (L b t : ℝ) :=
  (f t).2 ∉ shadow f (Icc L b)

theorem EndPush.sealed (u : EndPush f L b t l a c r ρ X G M) (p : 0 < ρ)
    (bt : b < t) : Sealed (M ∘ f) L b t := by
  rintro ⟨j,mj,e⟩
  simp only [Function.comp_apply,u.inner (right_mem_Icc.mpr bt.le)] at e
  rcases lt_or_ge (dist (f j).2 (f t).2) ρ with d|d
  · rw [u.acts _ (u.ext _ mj d)] at e
    exact u.separate j mj (e.symm ▸ u.tip)
  rw [u.shuttle.stop _ d] at e
  exact d.not_gt (by rw [e,dist_self]; exact p)

theorem EndPush.step (u : EndPush f L b t l a c r ρ X G M)
    (h : Ascent f L b t) (la : l < a)
    (z : ∀ v ∈ closedBall (f t).2 ρ, v ∉ ErrorFootprint f (Ioo b t) (Ico L b)) :
    LocalStep f L b t M := by
  have wall' : EqOn M id (wall (f t).2 ρ) := fun _ n => u.shuttle.stop _ (not_lt.mp n)
  refine ⟨u.shuttle.vertical,u.thin h,u.inner (right_mem_Icc.mpr h.cut.2.le),
    LocalStep.near_cut wall' u.tiny,?_⟩
  rintro j mj i mi ⟨q,d,e⟩ y
  rw [u.inner (Ioo_subset_Icc_self d)] at y
  have far : ρ ≤ dist (f j).2 (f t).2 := by
    by_contra! m
    have a' := u.ext j (Ico_subset_Icc_self q) m
    have s := u.shuttle.stays m
    rw [y] at s
    rcases u.core i (Ioo_subset_Icc_self d) s with v|v
    · exact la.not_ge (a'.1.trans (e.trans v)).le
    rw [u.acts _ a'] at y
    exact u.separate j (Ico_subset_Icc_self q) (y.symm ▸ v.2)
  rw [u.shuttle.stop _ far] at y
  have gt : ρ < dist (f i).2 (f t).2 := lt_of_not_ge fun n =>
    z _ n ⟨i,⟨d,j,q,e,y.symm⟩,rfl⟩
  have fixed {j : ℝ} (m : j ∈ Icc L t) (a : ρ < dist (f j).2 (f t).2) :
      Still f (Icc L t) M j := by
    filter_upwards [((h.cont.snd j m).dist tendsto_const_nhds).eventually (lt_mem_nhds a)]
      with k v using u.shuttle.stop _ v.le
  exact ⟨fixed mj (y.symm ▸ gt),fixed mi gt⟩

theorem Pending.seal (h : Pending J K p f L b t) (dust : Graph.CleanPlane J K p)
    (o : InOrderNear f L b t) :
    Prepares f (fun g => Pending J K p g L b t ∧ Sealed g L b t) := by
  intro ε a
  by_cases hit : (f t).2 ∈ shadow f (Icc L b)
  swap
  · exact ⟨Homeomorph.refl _,(PL.linear (ContinuousLinearEquiv.refl ℝ Strip)).made,
      fun _ => (dist_self _).trans_lt a,fun _ _ => rfl,h,hit⟩
  obtain ⟨l,x,c,r,g⟩ := h.tip_gap o hit
  obtain ⟨γ,p,v⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (eventually_iff.mp o)
  obtain ⟨ρ,pos,q,X,G,M,u⟩ := h.push o g (lt_min a p)
  have le := q.le.trans (half_le_self (lt_min a p).le)
  have z : ∀ y ∈ closedBall (f t).2 ρ, y ∉ ErrorFootprint f (Ioo b t) (Ico L b) :=
    fun _ n => v (closedBall_subset_closedBall (le.trans (min_le_right _ _)) n)
  exact ⟨M,u.shuttle.approx,fun w => (u.shuttle.small (lt_min a p) q.le w).trans_le (min_le_left _ _),
    fun _ m => u.shuttle.out _ (fun y => g.neg.not_ge (le_trans m y.2.le)),
    h.next (u.step h.toAscent g.la z) dust,u.sealed pos h.cut.2⟩

theorem Pending.close (h : Pending J K p f L b t) (v : OrdArc J K p L t R)
    (dust : Graph.CleanPlane J K p) (src : Angle.Backward J K p L b t)
    (off : proj J K p b ≠ proj J K p t) (e : Sealed f L b t) :
    ClosedMotion f L b t abovePlane := by
  have d : SplitAt L b t (Ioc b t) (Ico L b) := .inr ⟨rfl,rfl⟩
  have k := d.pieces h.cut h.cont h.inj
  have lock : ∀ i ∈ Icc L t, f i ∈ abovePlane → i = t :=
    fun _ m a => m.2.eq_or_lt.resolve_right (fun l => (h.negative _ ⟨m.1,l⟩).not_ge a)
  have fr : HalfFrame f L b t t (Ioc b t) (Ico L b) abovePlane := by
    refine ⟨h.cut,d,k,h.thin,above_closed,above_safe,(h.negative b (Ioo_subset_Ico_self h.cut)).not_ge,
      lock,?_,?_⟩
    · intro i m a eq
      exact (h.apart ((congrArg (fun x => (f x).2) (lock _ (k.first m) a)).symm.trans eq)).elim
    intro i m a
    exact ((m.2.trans h.cut.2).ne (lock _ (k.last m) a)).elim
  have tr : Traced J K p f (Icc L t) (Ioc b t) (Ico L b) := by
    intro i mi j mj l eq
    rcases mi.2.eq_or_lt with z|z
    · subst i; exact (e ⟨_,Ico_subset_Icc_self mj,eq.symm⟩).elim
    exact h.traces i ⟨mi.1,z⟩ _ mj l eq
  have data : OrdinaryData J K p L t R L b t f (Ioc b t) (Ico L b) abovePlane := by
    refine ⟨v.toTarget,v.core,dust,.inl ⟨rfl,rfl⟩,.inr ⟨rfl,rfl,off.symm,src⟩,
      fr,.inl h.zero.ge,?_,fun _ => h.apart,tr,tr.errors k dust.sparse,h.fiber⟩
    rintro _ ⟨i,⟨_,j,mj,_,eq⟩,a⟩
    exact e ⟨j,Ico_subset_Icc_self mj,eq.symm.trans a⟩
  exact fr.finish Tip.repaired (Clear.prepared.clear data)

end
end Tame.Level
end

/-! ## Intrexagon.MixedUpper -/
section

/-! # Composition of the three local preparations for a backward cut -/
namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear
variable {J : Camera} {K : Knot} {p t a b c d i j k x y z L l R : ℝ} {f g : ℝ → Strip}
  {D : Set ℝ} {δ : ℝ} {M N : Strip ≃ₜ Strip} {u v : Z}

theorem Prepares.close {T : (ℝ → Strip) → Prop} (a : Prepares f T)
    (k : ∀ g, T g → ClosedMotion g L b t abovePlane) : ClosedMotion f L b t abovePlane := by
  intro δ p
  obtain ⟨M,x,s,e,v⟩ := a _ (half_pos p)
  obtain ⟨N,y,w,j,o⟩ := k _ v _ (half_pos p)
  exact ⟨_,x.trans y,small_pair s w,fixed_trans e j,o⟩

end
end Tame.Level

namespace Tame.Angle
open Set Filter Topology Placed Chord Support
noncomputable section

variable {J : Camera} {K : Knot} {p t a b c d i j k x y z u v w s L R : ℝ} {D E : Set ℝ}
  {C U : Set Pt}
open Graph Level
variable {l : ℝ}
open Turn Stack Flow
variable {f : ℝ → Strip}

theorem MixedArc.upper_motion (h : MixedArc J K p L t R) (s : Scene J K t D C p)
    (q : LowQuiet J K p L t) (m : b ∈ Ioo L t) (src : Backward J K p L b t)
    (op : OpenHalves f L t R) (low : LowerBy (Chord.image J K p) f (Icc L t)) :
    ClosedMotion f L b t abovePlane := by
  have sub := h.track.left
  have ne := src.off h q m
  have k : Pieces f (Icc L t) (Ioo b t) (Ico L b) := by
    apply Pieces.lower _ low
    exact ⟨isCompact_Icc,h.track.cont.mono sub,h.track.inj.mono sub,
      fun _ v => ⟨(m.1.trans v.1).le,v.2.le⟩,fun _ v => ⟨v.1,(v.2.trans m.2).le⟩⟩
  have same (i) : SameView J K p f (Icc L t) i :=
    (eventually_mem_set.mpr self_mem_nhdsWithin).mono fun _ m => low.fixed m
  have see {i j} (mi : i ∈ Icc L t) (mj : j ∈ Icc L t)
      (lt : (f j).1 < (f i).1) (e : (f i).2 = (f j).2) : Bond J K p j i := by
    have eq := (low.fixed mj).symm.trans (e.symm.trans (low.fixed mi))
    exact ⟨h.live _ (sub mj),h.live _ (sub mi),eq,(low.before mj mi eq).mp lt⟩
  have tr : Traced J K p f (Icc L t) (Ioo b t) (Ico L b) := by
    obtain ⟨d,y,g⟩ := src
    intro i mi j mj lt e
    have a := see (k.first mi) (k.last mj) lt e
    have w := h.no_opposition g ⟨mj.1,mj.2.trans m.2⟩ ⟨(m.1.trans mi.1).le,mi.2⟩ mj.1
      mj.2 mi.1 (mi.2.trans h.tr).le (y.2.trans h.tr).le a
    exact ⟨a,h.off _ (sub (k.first mi)),w,same i,same j⟩
  have off := h.off b (sub (Ioo_subset_Icc_self m))
  have mt := right_mem_Icc.mpr h.lt.le
  have et : (f t).2 = proj J K p t := low.fixed mt
  have data : Pending J K p f L b t := by
    have small := (tr.errors k s.dust.sparse).small
    rw [← Clear.adverse_bad k] at small
    refine ⟨⟨m,k.cont,k.inj,?_,small,op.zero,op.below⟩,off,?_,tr,fun v => (off v).elim,?_⟩
    · exact fun z => thin_on (fun _ m => (low.fixed m).symm)
        ((h.core.split.thin h.short h.live z).mono sub)
    · exact fun e => ne ((low.fixed (Ioo_subset_Icc_self m)).symm.trans (e.symm.trans et))
    exact fun _ i mi e => ⟨same i,fun _ mj z lt => see mi mj lt (e.trans z.symm)⟩
  suffices u : Prepares f (fun g => Pending J K p g L b t ∧ Unblocked g L b t) by
    exact u.close fun _ d => (d.1.sweep s.dust d.2).close fun _ g =>
      (g.1.seal s.dust g.2).close fun _ v => v.1.close h.toOrdArc s.dust src ne v.2
  apply data.unblock s.dust
  intro i mi y o
  apply data.solo_gap s.dust.sparse mi y o
  intro E c n e
  have z : i ∈ Ico L t := ⟨(m.1.trans mi.1).le,mi.2⟩
  have a := (h.low i z ((low.fixed (k.first mi)).symm.trans (y.trans et))).1
  have w (j) (mj : j ∈ E) : LowerWeak J K p j i := by
    obtain ⟨d,u,l⟩ := e j mj
    have v := see (k.first mi) (data.exterior d) l (y.trans u.symm)
    exact ⟨v,q _ ⟨d.1,d.2.trans_lt m.2⟩ i z (v.same.trans a.same) v⟩
  obtain ⟨U,side,arm,edge⟩ := s.lower_cover a c n w
  refine ⟨U,et.symm ▸ side,?_,?_⟩
  · intro j mj
    filter_upwards [self_mem_nhdsWithin,(arm j mj).filter_mono nhdsWithin_le_nhds] with x m g
    exact (low.fixed m).symm ▸ g
  filter_upwards [isOpen_Ioo.mem_nhds mi,edge] with x v g
  have f0 : (f x).2 = proj J K p x := low.fixed (k.first v)
  rwa [f0]

theorem MixedArc.upper (h : MixedArc J K p L t R) (s : Scene J K t D C p)
    (q : LowQuiet J K p L t) (g : OftenBackward J K p L t) : LeftRule J K p L t R := by
  intro f op low δ pos
  obtain ⟨b,m,y⟩ := frequently_iff.mp g (Ioo_mem_nhdsLT (max_lt h.lt (sub_lt_self _ pos)))
  refine ⟨b,m,(h.upper_motion s q ⟨(max_lt_iff.mp m.1).1,m.2⟩ y op low).left δ pos⟩

end
end Tame.Angle
end

/-! ## Intrexagon.AngularMixed -/
section

/-! # Opposite sides for the two height types and the resulting boxes -/
namespace Tame.Angle
open Set Filter Topology Placed Chord Support
noncomputable section

variable {J : Camera} {K : Knot} {p t b k z r s L R : ℝ} {D E : Set ℝ} {C : Set Pt}
open Graph Level
variable {l : ℝ}
open Turn Stack Flow

theorem Scene.oriented (s : Scene J K t D C p)
    (b : Scene J K.back (backwards t) E C (-p)) (m : ¬ Higher J K t p)
    (l : LowLeft J K t p) (r : FullRight J K t p) : View.BoxAt K t := by
  obtain ⟨L,R,h,_⟩ := s.mixed_arc b m l r univ_mem
  by_cases n : OftenForward J K p L t
  · exact h.box s r (h.lower s (.inl n))
  obtain ⟨L',R',k,q⟩ := h.quiet_arc s b m l r n
  apply k.box s r
  by_cases n' : OftenForward J K p L' t
  · exact k.lower s (.inl n')
  by_cases z : OftenBackward J K p L' t
  · exact k.upper s q z
  exact k.lower s (.inr (k.options n' z))

theorem Scene.mixed (s : Scene J K t D C p)
    (b : Scene J K.back (backwards t) E C (-p)) (m : ¬ Higher J K t p) :
    View.BoxAt K t := by
  obtain ⟨l|l,r|r⟩ := s.mixed_types m
  · exact (s.one_left l r).elim
  · exact s.oriented b m l r
  · have g : Scene J K.back.back (backwards (backwards t)) D C (- -p) := by
      simpa only [back_twice,neg_neg,back_back] using s
    apply View.box_back_iff.mp
    exact b.oriented g (fun n => m (by simpa only [back_twice,neg_neg,back_back]
      using n.back)) l.back r.back
  · exact (b.one_left l.back r.back).elim

end
end Tame.Angle
end

/-! ## Intrexagon.AngularFinish -/
section

/-! # A failure of the local box condition forces planar windows -/
namespace Tame.Angle
open Set Filter Topology Placed Chord Support
noncomputable section

variable {J : Camera} {K : Knot} {p t b z w s : ℝ} {I D V : Set ℝ} {C : Set Pt}

theorem signed_box_trace : View.SignedBoxTrace := by
  intro K t no fail I w
  by_contra h
  have z : Bent K t I := fun V sub win hv => h ⟨V,sub,win,hv⟩
  obtain ⟨J,D,C,p,s,b⟩ := both_scenes w z no fail
  exact fail ((em (Higher J K t p)).elim (s.only_higher b) (s.mixed b))

theorem box_trace : View.BoxTrace :=
  fun K t no => signed_box_trace K t (fun h => no h.inscribed)

end
end Tame.Angle
end

end
