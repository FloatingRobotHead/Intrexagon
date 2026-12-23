module

public import Intrexagon.Consequences.Sheets

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/- Glue local angle charts with discrete fiber Fin 3. The coordinate changes are
locally constant by stable. A continuous lift of the angle transports a label. -/

namespace IndependentWeave
open Set Filter Topology
noncomputable section

abbrev Chart := Bool × (X → ℝ)
def dom (i : Chart) := interior {x | valid x i.1 (i.2 x) ∧ ContinuousAt i.2 x}
lemma charts (x : X) : ∃ i, x ∈ dom i := by
  obtain ⟨i,h⟩ := regions x
  obtain ⟨f,hf⟩ := branch (nonZ h)
  refine ⟨(i,f ∘ coord i),mem_interior_iff_mem_nhds.mpr ?_⟩
  filter_upwards [near h,(cc i).continuousAt.eventually hf] with y v e
  exact ⟨⟨v,e.2⟩,e.1.comp (cc i).continuousAt⟩

def L (i : Chart) (x : X) := label x i.1 (i.2 x)
lemma transition {Y : Type} [TopologicalSpace Y] {g : Y → X} {y : Y}
    (cg : ContinuousAt g y) {i : Chart} (h : g y ∈ dom i)
    {k : Bool} {a : Y → ℝ} (ca : ContinuousAt a y)
    (v : ∀ t, valid (g t) k (a t)) :
    ∀ᶠ t in 𝓝 y, L i (g t) * (label (g t) k (a t))⁻¹ =
      L i (g y) * (label (g y) k (a y))⁻¹ := by
  have d : ∀ᶠ t in 𝓝 y, valid (g t) i.1 ((i.2 ∘ g) t) :=
    (cg.eventually (mem_interior_iff_mem_nhds.mp h)).mono fun t ht => ht.1
  exact stable ca ((interior_subset h).2.comp cg) (Eventually.of_forall v) d

def cover : FiberBundleCore Chart X (Fin 3) where
  baseSet := dom
  isOpen_baseSet _ := isOpen_interior
  indexAt x := (charts x).choose
  mem_baseSet_at x := (charts x).choose_spec
  coordChange i j x v := (L j x * (L i x)⁻¹) v
  coordChange_self := by intro i x _ v; rw [mul_inv_cancel]; rfl
  coordChange_comp := by
    intro i j k x _ v
    rw [← Equiv.Perm.mul_apply,mul_assoc,← mul_assoc (L j x)⁻¹,inv_mul_cancel,one_mul]
  continuousOn_coordChange := by
    intro i j p hp
    have ai := interior_subset hp.1.1
    have aj := interior_subset hp.1.2
    have eq : ∀ᶠ x in 𝓝 p.1, L j x * (L i x)⁻¹ = L j p.1 * (L i p.1)⁻¹ :=
      stable (g:=id) ai.2 aj.2
        (Eventually.mono (mem_interior_iff_mem_nhds.mp hp.1.1) fun _ h => h.1)
        (Eventually.mono (mem_interior_iff_mem_nhds.mp hp.1.2) fun _ h => h.1)
    apply ContinuousAt.continuousWithinAt
    apply (continuousAt_const (y := (L j p.1 * (L i p.1)⁻¹) p.2)).congr
    filter_upwards [continuousAt_fst.eventually eq,continuousAt_snd.eventually
      (isOpen_discrete ({p.2} : Set (Fin 3)) |>.mem_nhds (mem_singleton _))] with q e f
    change q.2 = p.2 at f
    rw [e,f]

lemma cov : IsCoveringMap cover.proj :=
  IsFiberBundle.isCoveringMap (F:=Fin 3) fun x =>
    ⟨cover.localTrivAt x,cover.mem_baseSet_at x⟩
def code (x : X) := L (cover.indexAt x) x
def sheet (x : X) (i : Bool) (a : ℝ) (v : Fin 3) : cover.TotalSpace :=
  ⟨x,(code x * (label x i a)⁻¹) v⟩
lemma trace {Y : Type} [TopologicalSpace Y] {g : Y → X} (cg : Continuous g)
    {i : Bool} {a : Y → ℝ} (ca : Continuous a) (h : ∀ y, valid (g y) i (a y)) (v : Fin 3) :
    Continuous fun y => sheet (g y) i (a y) v := by
  refine continuous_iff_continuousAt.mpr fun y => ?_
  let j := cover.indexAt (g y)
  have d : g y ∈ dom j := cover.mem_baseSet_at _
  apply ((cover.localTriv j).toOpenPartialHomeomorph.continuousAt_iff_continuousAt_comp_left ?_).2
  swap
  · exact cg.continuousAt (isOpen_interior.mem_nhds d)
  apply (cg.continuousAt.prodMk (continuousAt_const (y := (L j (g y) * (label (g y) i (a y))⁻¹) v))).congr
  filter_upwards [transition cg.continuousAt d ca.continuousAt h] with t e
  change (_,_) = (g t,(L j (g t) * (code (g t))⁻¹) ((code (g t) * (label (g t) i (a t))⁻¹) v))
  rw [← Equiv.Perm.mul_apply,mul_assoc,← mul_assoc (code (g t))⁻¹,inv_mul_cancel,one_mul,e]

abbrev Fiber (x : X) := ↥(cover.proj ⁻¹' {x})
def ink (x : X) (i : Bool) (a : ℝ) : Fin 3 ≃ Fiber x where
  toFun v := ⟨sheet x i a v,rfl⟩
  invFun y := (code x * (label x i a)⁻¹).symm y.val.snd
  left_inv v := Equiv.symm_apply_apply _ _
  right_inv := by
    rintro ⟨⟨y,v⟩,e⟩
    change y = x at e
    subst y
    exact Subtype.ext (congrArg (fun u => Bundle.TotalSpace.mk (F:=Fin 3) (E:=cover.Fiber) x u)
      ((code x * (label x i a)⁻¹).apply_symm_apply v))

open scoped unitInterval
lemma run {x : X} {p : Path x x} {i : Bool} {a : I → ℝ} (ca : Continuous a)
    (h : ∀ t, valid (p t) i (a t)) (e : a 1 = a 0 + 1) (v : Fin 3) :
    cov.monodromy (.mk p) (ink x i (a 0) v) = ink x i (a 0) ((step i)⁻¹ v) := by
  let lift : C(I,cover.TotalSpace) := ⟨_,trace p.continuous ca h v⟩
  apply Subtype.ext
  rw [cov.monodromy_eq_apply_one (Γ:=lift) (γ:=p) rfl (by
    change sheet (p 0) i (a 0) v = sheet x i (a 0) v
    rw [p.source])]
  change sheet (p 1) i (a 1) v = sheet x i (a 0) _
  rw [p.target,e,← Int.cast_one (R:=ℝ)]
  unfold sheet
  rw [shift,zpow_one,mul_inv_rev,← mul_assoc,Equiv.Perm.mul_apply]

end
