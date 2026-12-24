module

public import Tame.Displacement
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Tactic.FunProp
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Order.Fin.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FinCases

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

noncomputable section

namespace Tame.Model

def ξ (μ s : ℝ) := μ * s - μ * (s - 1) / 4

def X (μ s : ℝ) := ξ μ s / s

def frac (s : ℝ) := (s - 1) / s

def dir (p μ κ b d : ℝ) : Fin 6 → ℝ × ℝ
  | 0 => (1 / b, 0)
  | 1 => ((1 - κ) * frac b, κ * frac d)
  | 2 => (p + X μ b, p - X μ d)
  | 3 => (1 - p - X μ b, 1 - p + X μ d)
  | 4 => (κ * frac b, (1 - κ) * frac d)
  | 5 => (0, 1 / d)

theorem bounds_X {μ s : ℝ} (hm : 0 < μ) (hs : 1 < s) :
    3 * μ / 4 < X μ s ∧ X μ s < μ := by
  have h : 0 < s := by linarith
  unfold X ξ
  rw [lt_div_iff₀ h, div_lt_iff₀ h]
  constructor
  · linarith
  · linarith [mul_pos hm (sub_pos.mpr hs)]

theorem bounds_frac {s : ℝ} (hs : 1 < s) : 0 < frac s ∧ frac s < 1 := by
  have h : 0 < s := by linarith
  exact ⟨div_pos (by linarith) h, (div_lt_iff₀ h).mpr (by linarith)⟩

structure Sectors (f : Fin 6 → ℝ × ℝ) : Prop where
  Vx : 0 < (f 0).1
  Vy : (f 0).2 = 0
  Uy : 0 < (f 1).2
  U : 3 * (f 1).2 < (f 1).1
  Zlo : (f 2).1 < 3 * (f 2).2
  Zhi : (f 2).2 < (f 2).1
  Wlo : (f 3).1 < (f 3).2
  Whi : (f 3).2 < 3 * (f 3).1
  Ax : 0 < (f 4).1
  A : 3 * (f 4).1 < (f 4).2
  Dx : (f 5).1 = 0
  Dy : 0 < (f 5).2

theorem sectors {p μ κ b d : ℝ} (_hp : 0 < p) (_hp' : p < 1)
    (hm : 0 < μ) (hmp : 2 * μ < p) (hm' : 2 * μ < 1 - p)
    (hk : 0 < κ) (hb : 1 < b) (hd : 1 < d)
    (hkb : 4 * κ < (b - 1) / b) (hkd : 4 * κ < (d - 1) / d) :
    Sectors (dir p μ κ b d) := by
  obtain ⟨xb, xb'⟩ := bounds_X hm hb
  obtain ⟨xd, xd'⟩ := bounds_X hm hd
  obtain ⟨fb, fb'⟩ := bounds_frac hb
  obtain ⟨fd, fd'⟩ := bounds_frac hd
  change 4 * κ < frac b at hkb
  change 4 * κ < frac d at hkd
  have ub := mul_lt_of_lt_one_right hk fb'
  have ud := mul_lt_of_lt_one_right hk fd'
  constructor <;> simp only [dir]
  · exact one_div_pos.mpr (by linarith)
  · exact mul_pos hk fd
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · exact mul_pos hk fb
  · linarith
  · exact one_div_pos.mpr (by linarith)

def angle (v : ℝ × ℝ) := v.2 / (v.1 + v.2)

theorem angle_lt {v w : ℝ × ℝ} (p : 0 < v.1 + v.2) (q : 0 < w.1 + w.2) :
    angle v < angle w ↔ v.2 * w.1 < v.1 * w.2 := by
  rw [angle,angle,div_lt_div_iff₀ p q,mul_add,mul_add,mul_comm w.2,mul_comm w.2,
    add_lt_add_iff_right]

def Ordered (f : Fin 6 → ℝ × ℝ) : Prop :=
  ∀ i j : Fin 6, i < j → 0 < (f i).1 * (f j).2 - (f j).1 * (f i).2

theorem ordered_of_adjacent {f : Fin 6 → ℝ × ℝ}
    (p : ∀ i, 0 < (f i).1 + (f i).2)
    (step : ∀ i : Fin 5, (f i.castSucc).2 * (f i.succ).1 <
        (f i.castSucc).1 * (f i.succ).2) : Ordered f := by
  have inc : StrictMono (fun i => angle (f i)) :=
    Fin.strictMono_iff_lt_succ.mpr fun i => (angle_lt (p _) (p _)).mpr (step i)
  intro i j lt
  rw [mul_comm (f j).1]
  exact sub_pos.mpr ((angle_lt (p i) (p j)).mp (inc lt))

theorem ordered_between_axes {f : Fin 6 → ℝ × ℝ}
    (vx : 0 < (f 0).1) (vy : (f 0).2 = 0)
    (ux : 0 < (f 1).1) (uy : 0 < (f 1).2)
    (zx : 0 < (f 2).1) (zy : 0 < (f 2).2)
    (wx : 0 < (f 3).1) (wy : 0 < (f 3).2)
    (ax : 0 < (f 4).1) (ay : 0 < (f 4).2)
    (dx : (f 5).1 = 0) (dy : 0 < (f 5).2)
    (uz : (f 1).2 * (f 2).1 < (f 1).1 * (f 2).2)
    (zw : (f 2).2 * (f 3).1 < (f 2).1 * (f 3).2)
    (wa : (f 3).2 * (f 4).1 < (f 3).1 * (f 4).2) : Ordered f := by
  have a : (f 0).2 * (f 1).1 < (f 0).1 * (f 1).2 := by
    rw [vy,zero_mul]; exact mul_pos vx uy
  have b : (f 4).2 * (f 5).1 < (f 4).1 * (f 5).2 := by
    rw [dx,mul_zero]; exact mul_pos ax dy
  apply ordered_of_adjacent <;> simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
  · exact ⟨by rw [vy,add_zero]; exact vx, add_pos ux uy, add_pos zx zy, add_pos wx wy,
      add_pos ax ay, by change 0 < (f 5).1 + (f 5).2; rw [dx,zero_add]; exact dy⟩
  exact ⟨a,uz,zw,wa,b⟩

theorem Sectors.ordered {f : Fin 6 → ℝ × ℝ} (h : Sectors f) : Ordered f := by
  have gap {x y : ℝ} (a : x < y) (b : y < 3 * x) : 0 < x := by linarith
  have zy := gap h.Zhi h.Zlo
  have wx := gap h.Wlo h.Whi
  have zx := zy.trans h.Zhi
  have wy := wx.trans h.Wlo
  have ux := (mul_pos (by norm_num : (0 : ℝ) < 3) h.Uy).trans h.U
  have ay := (mul_pos (by norm_num : (0 : ℝ) < 3) h.Ax).trans h.A
  refine ordered_between_axes h.Vx h.Vy ux h.Uy zx zy wx wy h.Ax ay h.Dx h.Dy ?_ ?_ ?_
  · refine (mul_lt_mul_of_pos_left h.Zlo h.Uy).trans ?_
    rw [← mul_assoc,mul_comm _ 3]
    exact mul_lt_mul_of_pos_right h.U zy
  · exact (mul_lt_mul_of_pos_right h.Zhi wx).trans (mul_lt_mul_of_pos_left h.Wlo zx)
  · refine (mul_lt_mul_of_pos_right h.Whi h.Ax).trans ?_
    rw [mul_assoc,mul_left_comm]
    exact mul_lt_mul_of_pos_left h.A wx

theorem Sectors.det {f : Fin 6 → ℝ × ℝ} (h : Sectors f) (i j : Fin 6) (hij : i < j) :
    (f i).1 * (f j).2 > (f i).2 * (f j).1 := by
  rw [mul_comm (f i).2]
  exact sub_pos.mp (h.ordered _ _ hij)

theorem Sectors.second_pos {f : Fin 6 → ℝ × ℝ} (sec : Sectors f)
    {i : Fin 6} (hi : 0 < i) : 0 < (f i).2 := by
  have d := sec.det 0 i hi
  rw [sec.Vy,zero_mul] at d
  exact pos_of_mul_pos_right d sec.Vx.le

theorem Sectors.first_pos {f : Fin 6 → ℝ × ℝ} (sec : Sectors f)
    {i : Fin 6} (hi : i < 5) : 0 < (f i).1 := by
  have d := sec.det i 5 hi
  rw [sec.Dx,mul_zero] at d
  exact pos_of_mul_pos_left d sec.Dy.le

theorem Sectors.first {f : Fin 6 → ℝ × ℝ} (h : Sectors f) (i : Fin 6) :
    0 ≤ (f i).1 ∧ 0 ≤ (f i).2 ∧ 0 < (f i).1 + (f i).2 := by
  rcases (Fin.zero_le i).eq_or_lt with e|hi
  · rw [← e,h.Vy,add_zero]
    exact ⟨h.Vx.le,le_rfl,h.Vx⟩
  have y := h.second_pos hi
  have x : 0 ≤ (f i).1 := by
    rcases (Fin.le_last i).lt_or_eq with lt|e
    · exact (h.first_pos lt).le
    exact (congrArg (fun j => (f j).1) e).trans h.Dx |>.symm.le
  exact ⟨x,y.le,add_pos_of_nonneg_of_pos x y⟩

abbrev Point := ℝ × ℝ × ℝ

def V (μ κ b : ℝ) : Point := (b, ξ μ b, (1 - 2 * κ) * (b - 1))

def D (μ κ d : ℝ) : Point := (d, -ξ μ d, -(1 - 2 * κ) * (d - 1))

def vertex (p : ℝ) (v w : Point) : Fin 6 → Point
  | 0 => v
  | 1 => (0,0,-1)
  | 2 => (1,1-p,0)
  | 3 => (1,-p,0)
  | 4 => (0,0,1)
  | 5 => w

def frame (p : ℝ) (h : Fin 6 → ℝ) (q : Point) : ℝ :=
  1/2 * (h 4 + h 1) +
    (q.1 * ((1-p)*h 3 + p*h 2 - 1/2 * (h 4 + h 1)) +
      q.2.1 * (h 2 - h 3) + q.2.2 * (1/2 * (h 4 - h 1)))

def changed (p b d : ℝ) (v w : Point) : Fin 6 → ℝ × ℝ
  | 0 => (1/b, 0)
  | 1 => ((v.1 - 1 + v.2.2)/(2*b), (w.1 - 1 + w.2.2)/(2*d))
  | 2 => ((p*v.1 + v.2.1)/b, (p*w.1 + w.2.1)/d)
  | 3 => (((1-p)*v.1 - v.2.1)/b, ((1-p)*w.1 - w.2.1)/d)
  | 4 => ((v.1 - 1 - v.2.2)/(2*b), (w.1 - 1 - w.2.2)/(2*d))
  | 5 => (0, 1/d)

theorem changed_nominal (p μ κ b d : ℝ) (hb : b ≠ 0) (hd : d ≠ 0) :
    changed p b d (V μ κ b) (D μ κ d) = dir p μ κ b d := by
  have lo (s : ℝ) : (s - 1 - (1 - 2*κ)*(s - 1))/(2*s) = κ * frac s := by
    rw [div_mul_eq_div_div,frac,← mul_div_assoc]
    congr 1
    ring
  have hi (s : ℝ) : (s - 1 + (1 - 2*κ)*(s - 1))/(2*s) = (1-κ) * frac s := by
    rw [div_mul_eq_div_div,frac,← mul_div_assoc]
    congr 1
    ring
  funext i
  fin_cases i <;> simp only [changed,V,D,dir,neg_mul,sub_neg_eq_add,← sub_eq_add_neg,hi,lo] <;>
    simp [add_div,sub_div,mul_div_cancel_right₀ _ hb,mul_div_cancel_right₀ _ hd,X]

def row (r : Fin 6 → ℝ) (h : Fin 6 → ℝ) : ℝ :=
  -r 1*h 1 + r 2*h 2 + r 3*h 3 - r 4*h 4 - (r 0*h 0 + r 5*h 5)

def kernel (f : Fin 6 → ℝ × ℝ) (h : Fin 6 → ℝ) : Prop :=
  row (fun i => (f i).1) h = 0 ∧ row (fun i => (f i).2) h = 0

open Filter Topology

theorem Sectors.stable {α : Type*} [TopologicalSpace α] {a : α}
    {F : α → Fin 6 → ℝ × ℝ} (ha : Sectors (F a))
    (hc : ∀ i, ContinuousAt (fun t => F t i) a)
    (hv : ∀ t, (F t 0).2 = 0) (hd : ∀ t, (F t 5).1 = 0) :
    ∀ᶠ t in 𝓝 a, Sectors (F t) := by
  have x (i : Fin 6) : ContinuousAt (fun t => (F t i).1) a := (hc i).fst
  have y (i : Fin 6) : ContinuousAt (fun t => (F t i).2) a := (hc i).snd
  have c (r : ℝ) : ContinuousAt (fun _ : α => r) a := continuousAt_const
  filter_upwards [(c 0).eventually_lt (x 0) ha.Vx, (c 0).eventually_lt (y 1) ha.Uy,
    ((c 3).mul (y 1)).eventually_lt (x 1) ha.U,
    (x 2).eventually_lt ((c 3).mul (y 2)) ha.Zlo, (y 2).eventually_lt (x 2) ha.Zhi,
    (x 3).eventually_lt (y 3) ha.Wlo, (y 3).eventually_lt ((c 3).mul (x 3)) ha.Whi,
    (c 0).eventually_lt (x 4) ha.Ax, ((c 3).mul (x 4)).eventually_lt (y 4) ha.A,
    (c 0).eventually_lt (y 5) ha.Dy] with t vx uy u zl zh wl wh ax a dy
  exact ⟨vx,hv t,uy,u,zl,zh,wl,wh,ax,a,hd t,dy⟩

def moved (p μ κ : ℝ) (q : ℝ × ℝ) (e : Point × Point) :=
  changed p q.1 q.2 (V μ κ q.1 + e.1) (D μ κ q.2 + e.2)

theorem changed_tendsto (p : ℝ) {α : Type*} {l : Filter α}
    {B D : α → ℝ} {v y : α → Point} {B₀ D₀ : ℝ} {v₀ y₀ : Point}
    (hb : Tendsto B l (𝓝 B₀)) (hd : Tendsto D l (𝓝 D₀))
    (hv : Tendsto v l (𝓝 v₀)) (hy : Tendsto y l (𝓝 y₀))
    (b0 : B₀ ≠ 0) (d0 : D₀ ≠ 0) (i : Fin 6) :
    Tendsto (fun a => changed p (B a) (D a) (v a) (y a) i) l
      (𝓝 (changed p B₀ D₀ v₀ y₀ i)) := by
  have hc : ContinuousAt (fun z : ℝ × ℝ × Point × Point =>
      changed p z.1 z.2.1 z.2.2.1 z.2.2.2 i) (B₀,D₀,v₀,y₀) := by
    fin_cases i <;> simp [changed] <;> fun_prop (disch := simp [b0, d0])
  exact hc.tendsto.comp (hb.prodMk_nhds (hd.prodMk_nhds (hv.prodMk_nhds hy)))

theorem uniform_stability {p μ κ : ℝ} (hp : 0 < p) (hp' : p < 1)
    (hm : 0 < μ) (hmp : 2 * μ < p) (hm' : 2 * μ < 1 - p)
    (hk : 0 < κ) (K : Set (ℝ × ℝ)) (hK : IsCompact K)
    (stations : ∀ q ∈ K, 1 < q.1 ∧ 1 < q.2 ∧ 4*κ < frac q.1 ∧ 4*κ < frac q.2) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ q ∈ K, ∀ e : Point × Point, dist e 0 < ε →
      Sectors (moved p μ κ q e) := by
  have all : ∀ᶠ e in 𝓝 (0 : Point × Point), ∀ q ∈ K, Sectors (moved p μ κ q e) := by
    apply hK.eventually_forall_of_forall_eventually
    intro q hq
    obtain ⟨hb,hd,hkb,hkd⟩ := stations q hq
    have b := (zero_lt_one.trans hb).ne'
    have d := (zero_lt_one.trans hd).ne'
    refine Sectors.stable (F := fun z : (Point × Point) × (ℝ × ℝ) => moved p μ κ z.2 z.1) ?_ ?_ (fun _ => rfl) (fun _ => rfl)
    · simp only [moved,Prod.fst_zero,Prod.snd_zero,add_zero,changed_nominal _ _ _ _ _ b d]
      exact sectors hp hp' hm hmp hm' hk hb hd hkb hkd
    intro i
    let a : (Point × Point) × (ℝ × ℝ) := (0,q)
    have f := continuous_snd.tendsto a
    have r : Continuous (fun z : (Point × Point) × (ℝ × ℝ) => V μ κ z.2.1 + z.1.1) := by
      unfold V ξ
      fun_prop
    have s : Continuous (fun z : (Point × Point) × (ℝ × ℝ) => D μ κ z.2.2 + z.1.2) := by
      unfold D ξ
      fun_prop
    exact changed_tendsto p f.fst_nhds f.snd_nhds (r.tendsto a) (s.tendsto a) b d i
  obtain ⟨ε,pos,h⟩ := Metric.eventually_nhds_iff.mp all
  exact ⟨ε,pos,fun q hq e he => h he q hq⟩

def orient (i : Fin 6) : ℝ := if i = 2 ∨ i = 3 then 1 else -1

theorem orient_ne (i : Fin 6) : orient i ≠ 0 := by
  unfold orient
  split <;> norm_num

theorem row_sum (r h : Fin 6 → ℝ) :
    row r h = ∑ i, h i * (orient i * r i) := by
  rw [row, sub_add_eq_sub_sub, sub_eq_add_neg _ (r 0*h 0), add_comm _ (-(r 0*h 0))]
  simp [Fin.sum_univ_succ, orient, sub_eq_add_neg, mul_comm, add_assoc]

theorem Sectors.kernel_pair {f : Fin 6 → ℝ × ℝ} (h : Sectors f)
    {c : Fin 6 → ℝ} (hk : kernel f c) {i j : Fin 6} (hij : i < j)
    (hs : ∀ k, k ≠ i → k ≠ j → c k = 0) : ∀ k, c k = 0 := by
  have nd := (sub_pos.mpr (h.det i j hij)).ne'
  obtain ⟨r,b⟩ := hk
  rw [row_sum,Displacement.sum_pair_reduction hij.ne hs,← mul_assoc,← mul_assoc] at r b
  have eq : Displacement.pairMix (f i) (f j) (c i * orient i) (c j * orient j) = 0 :=
    Prod.ext r b
  obtain ⟨ei,ej⟩ := Displacement.cramer_unique nd eq
  simp only [Displacement.det,Prod.fst_zero,Prod.snd_zero,mul_zero,zero_mul,sub_zero,zero_div] at ei ej
  intro k
  by_cases hi : k = i
  · rw [hi]; exact (mul_eq_zero.mp ei.symm).resolve_right (orient_ne i)
  by_cases hj : k = j
  · rw [hj]; exact (mul_eq_zero.mp ej.symm).resolve_right (orient_ne j)
  exact hs k hi hj

end Tame.Model

end
