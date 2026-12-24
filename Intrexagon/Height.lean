module

public import Tame.Statement
public import Intrexagon.Balance
public import Mathlib.Topology.Order.Compact

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Vertical
open Set Filter Topology
noncomputable section
variable {T : Type*} [TopologicalSpace T] [CompactSpace T] [Nonempty T]

variable {M : Type*} [MetricSpace M]

def penalty (f : T → M) (z h : T → ℝ) (u : M) (a b : ℝ) (i : T) :=
  dist (f i) u + max (z i-a) 0 + max (b-h i) 0

def cost (f : T → M) (z h : T → ℝ) (u : M) (a b : ℝ) :=
  sInf (range (penalty f z h u a b))

structure Data (f : T → M) (z h : T → ℝ) : Prop where
  cf : Continuous f
  cz : Continuous z
  ch : Continuous h
  order : ∀ i j, f i = f j → (z i ≤ z j ↔ h i ≤ h j)

namespace Data
variable {f : T → M} {z h : T → ℝ}
omit [CompactSpace T] [Nonempty T] in
theorem swap (d : Data f z h) : Data f h z :=
  ⟨d.cf,d.ch,d.cz,fun i j e => (d.order i j e).symm⟩

omit [Nonempty T] in
private theorem compact (d : Data f z h) (u : M) (a b : ℝ) :
    IsCompact (range (penalty f z h u a b)) := by
  have := d.cf
  have := d.cz
  have := d.ch
  apply isCompact_range
  unfold penalty
  fun_prop

omit [Nonempty T] in
theorem cost_cont (d : Data f z h) {X : Type*} [TopologicalSpace X]
    {u : X → M} {a b : X → ℝ} (cu : Continuous u) (ca : Continuous a) (cb : Continuous b) :
    Continuous (fun x => cost f z h (u x) (a x) (b x)) := by
  unfold cost
  simp_rw [← image_univ]
  apply isCompact_univ.continuous_sInf (f := fun x => penalty f z h (u x) (a x) (b x))
  have := d.cf
  have := d.cz
  have := d.ch
  change Continuous (fun p : X × T => penalty f z h (u p.1) (a p.1) (b p.1) p.2)
  unfold penalty
  fun_prop

private theorem attained (d : Data f z h) (u : M) (a b : ℝ) :
    ∃ i, penalty f z h u a b i = cost f z h u a b :=
  (d.compact u a b).sInf_mem (range_nonempty _)

omit [Nonempty T] in
private theorem bound (d : Data f z h) (u : M) (a b : ℝ) (i : T) :
    cost f z h u a b ≤ penalty f z h u a b i :=
  csInf_le (d.compact u a b).bddBelow (mem_range_self _)

theorem nonneg (d : Data f z h) (u : M) (a b : ℝ) : 0 ≤ cost f z h u a b := by
  obtain ⟨i,e⟩ := d.attained u a b
  rw [← e]
  exact add_nonneg (add_nonneg dist_nonneg (le_max_right _ _)) (le_max_right _ _)

theorem cost_zero (d : Data f z h) {u : M} {a b : ℝ} :
    cost f z h u a b = 0 ↔ ∃ i, f i = u ∧ z i ≤ a ∧ b ≤ h i := by
  constructor
  · intro e
    obtain ⟨i,hit⟩ := d.attained u a b
    rw [e] at hit
    unfold penalty at hit
    have nd : 0 ≤ dist (f i) u := dist_nonneg
    have l := le_max_right (z i-a) (0:ℝ)
    have r := le_max_right (b-h i) (0:ℝ)
    refine ⟨i,dist_eq_zero.mp (by linarith),?_,?_⟩
    · linarith [le_max_left (z i-a) (0:ℝ)]
    · linarith [le_max_left (b-h i) (0:ℝ)]
  · rintro ⟨i,rfl,li,ri⟩
    refine le_antisymm ((d.bound _ _ _ i).trans ?_) (d.nonneg _ _ _)
    simp [penalty,sub_nonpos.mpr li,sub_nonpos.mpr ri]

theorem increasing (d : Data f z h) (u : M) (a : ℝ) :
    Monotone (cost f z h u a) := by
  intro b c bc
  obtain ⟨i,e⟩ := d.attained u a c
  refine (d.bound u a b i).trans (le_trans ?_ e.le)
  exact add_le_add le_rfl (max_le_max (sub_le_sub bc le_rfl) le_rfl)

theorem decreasing (d : Data f z h) (u : M) (b : ℝ) :
    Antitone (fun a => cost f z h u a b) := by
  intro a c ac
  obtain ⟨i,e⟩ := d.attained u a b
  refine (d.bound u c b i).trans (le_trans ?_ e.le)
  exact add_le_add (add_le_add le_rfl (max_le_max (sub_le_sub_left ac _) le_rfl)) le_rfl

theorem upper (d : Data f z h) (u : M) (a b R : ℝ) :
    ∃ s, 0 ≤ s ∧ R ≤ cost f z h u a (b+s) := by
  obtain ⟨M,le⟩ := (isCompact_range d.ch).bddAbove
  let s := max 0 (R+M-b)
  refine ⟨s,le_max_left _ _,?_⟩
  obtain ⟨i,e⟩ := d.attained u a (b+s)
  rw [← e]
  apply le_add_of_nonneg_of_le (add_nonneg dist_nonneg (le_max_right _ _))
  apply le_max_of_le_left
  have : h i ≤ M := le (mem_range_self i)
  linarith [show R+M-b ≤ s from le_max_right _ _]

theorem lower (d : Data f z h) (u : M) (a b R : ℝ) :
    ∃ s, s ≤ 0 ∧ R ≤ cost f z h u (b+s) a := by
  obtain ⟨M,le⟩ := (isCompact_range d.cz).bddBelow
  let s := min 0 (M-b-R)
  refine ⟨s,min_le_left _ _,?_⟩
  obtain ⟨i,e⟩ := d.attained u (b+s) a
  rw [← e]
  apply le_add_of_le_of_nonneg _ (le_max_right _ _)
  apply le_add_of_nonneg_of_le dist_nonneg
  apply le_max_of_le_left
  have : M ≤ z i := le (mem_range_self i)
  linarith [show s ≤ M-b-R from min_le_right _ _]

theorem prices {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (d : Data f z h) (u : E → M) (l : E →L[ℝ] ℝ)
    (cu : Continuous u) :
    Prices (fun x r => cost f z h (u x) (l x) (l x+r))
      (fun x r => cost f h z (u x) (l x+r) (l x)) := by
  have c := cu.comp (continuous_fst (Y := ℝ))
  have v := l.continuous.comp (continuous_fst (Y := ℝ))
  refine ⟨d.cost_cont c v (v.add continuous_snd),
    d.swap.cost_cont c (v.add continuous_snd) v,fun _ _ => d.nonneg _ _ _,
    fun _ _ => d.swap.nonneg _ _ _,
    fun x _ _ e => d.increasing (u x) (l x) (add_le_add le_rfl e),
    fun x _ _ e => d.swap.decreasing (u x) (l x) (add_le_add le_rfl e),
    ?_,fun x => d.upper (u x) (l x) (l x),fun x => d.swap.lower (u x) (l x) (l x)⟩
  intro x r s rs ar br
  obtain ⟨i,ix,iz,ih⟩ := d.cost_zero.mp ar
  obtain ⟨j,jx,jh,jz⟩ := d.swap.cost_zero.mp br
  have := (d.order i j (ix.trans jx.symm)).mp (iz.trans jz)
  linarith

end Data
end
end Tame.Vertical

end
