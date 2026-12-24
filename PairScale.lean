module

public import PairSpace

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.PairArc
open Set Filter
open scoped Topology
noncomputable section

def shift (a b x : ℝ) :=
  x + min 1 (max (-1) (x/a)) * (b-a)

private theorem shift_neg {a : ℝ} (b : ℝ) (ha : 0 < a) {x : ℝ} (hx : x ≤ -a) :
    shift a b x = x - (b-a) := by
  have e : x / a ≤ -1 := (div_le_iff₀ ha).mpr (by simpa using hx)
  unfold shift
  rw [max_eq_left e,min_eq_right (by norm_num : (-1:ℝ) ≤ 1)]
  ring

private theorem shift_pos {a : ℝ} (b : ℝ) (ha : 0 < a) {x : ℝ} (hx : a ≤ x) :
    shift a b x = x + (b-a) := by
  have e : 1 ≤ x / a := (one_le_div ha).mpr hx
  unfold shift
  rw [min_eq_left (e.trans (le_max_right _ _)),one_mul]

private theorem shift_mid {a : ℝ} (b : ℝ) (ha : 0 < a) {x : ℝ}
    (hl : -a ≤ x) (hr : x ≤ a) : shift a b x = (x/a)*b := by
  have e : -1 ≤ x / a := (le_div_iff₀ ha).mpr (by simpa using hl)
  unfold shift
  rw [max_eq_right e,min_eq_right ((div_le_one ha).mpr hr)]
  field_simp
  ring

private theorem shift_inv {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (he : a = 0 ↔ b = 0) (x : ℝ) : shift b a (shift a b x) = x := by
  rcases ha.eq_or_lt with hz|p
  · simp [shift,he.mp hz.symm,hz.symm]
  have q : 0 < b := hb.lt_of_ne fun e => p.ne' (he.mpr e.symm)
  by_cases l : x ≤ -a
  · rw [shift_neg b p l,shift_neg a q (by linarith)]
    ring
  by_cases r : a ≤ x
  · rw [shift_pos b p r,shift_pos a q (by linarith)]
    ring
  have lo : -1 ≤ x/a := (le_div_iff₀ p).mpr (by linarith)
  have hi : x/a ≤ 1 := (div_le_one p).mpr (by linarith)
  rw [shift_mid b p (by linarith) (by linarith),
    shift_mid a q (by simpa using mul_le_mul_of_nonneg_right lo q.le)
      (by simpa using mul_le_mul_of_nonneg_right hi q.le)]
  field_simp

private theorem shift_cont {X : Type*} [TopologicalSpace X] {a b x : X → ℝ}
    (ca : Continuous a) (cb : Continuous b) (cx : Continuous x)
    (zero : ∀ p, a p = 0 → b p = 0) : Continuous fun p => shift (a p) (b p) (x p) := by
  unfold shift
  apply cx.add
  apply continuous_iff_continuousAt.mpr
  intro p
  by_cases h : a p = 0
  · rw [ContinuousAt]
    simp only [h,zero p h,sub_self,mul_zero]
    apply squeeze_zero_norm (a := fun t => |b t - a t|)
    · intro t
      rw [Real.norm_eq_abs,abs_mul]
      apply mul_le_of_le_one_left (abs_nonneg _)
      exact abs_le.mpr ⟨le_min (by norm_num) (le_max_left _ _),min_le_left _ _⟩
    · have lim := (cb.sub ca).abs.tendsto p
      simpa only [Pi.sub_apply,h,zero p h,sub_self,abs_zero] using! lim
  exact (continuousAt_const.min (continuousAt_const.max
    (cx.continuousAt.div ca.continuousAt h))).mul (cb.sub ca).continuousAt

def adj (a b : ℝ) (z : ℂ) : ℂ := z + ↑(shift a b z.re - z.re)

private theorem adj_cont {X : Type*} [TopologicalSpace X] {a b : X → ℝ} {z : X → ℂ}
    (ca : Continuous a) (cb : Continuous b) (cz : Continuous z)
    (zero : ∀ p, a p = 0 → b p = 0) : Continuous fun p => adj (a p) (b p) (z p) := by
  have cre := Complex.continuous_re.comp cz
  exact cz.add (Complex.continuous_ofReal.comp ((shift_cont ca cb cre zero).sub cre))

private theorem adj_inv {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (he : a = 0 ↔ b = 0) (z : ℂ) : adj b a (adj a b z) = z := by
  have h : ∀ u v : ℝ, ∀ w : ℂ, (adj u v w).re = shift u v w.re :=
    fun _ _ _ => by simp [adj]
  apply Complex.ext
  · rw [h,h,shift_inv ha hb he]
  simp [adj]

private theorem adj_real {a b : ℝ} (ha : 0 ≤ a) (he : a = 0 → b = 0) :
    adj a b ↑a = ↑b ∧ adj a b (-↑a) = -↑b := by
  rcases ha.eq_or_lt with e|p
  · simp [adj,shift,e.symm,he e.symm]
  unfold adj
  rw [Complex.ofReal_re,Complex.neg_re,Complex.ofReal_re,shift_pos b p le_rfl,shift_neg b p le_rfl]
  push_cast
  constructor <;> ring

theorem scale (r R : ℝ → ℝ) (cr : Continuous r) (cR : Continuous R)
    (pr : ∀ t, 0 ≤ r t) (pR : ∀ t, 0 ≤ R t) (zero : ∀ t, r t = 0 ↔ R t = 0) :
    Motion (curve (fun t => (r t : ℂ)) (fun t => -(r t : ℂ)))
      (curve (fun t => (R t : ℂ)) (fun t => -(R t : ℂ))) := by
  let b (s : Time) (t : ℝ) := (1-s.val) * r t + s.val * R t
  have cb : Continuous (fun z : Time × E => b z.1 z.2.1) := by unfold b; fun_prop
  have pb (s : Time) (t : ℝ) : 0 ≤ b s t :=
    add_nonneg (mul_nonneg (sub_nonneg.mpr s.2.2) (pr t)) (mul_nonneg s.2.1 (pR t))
  have zb (s : Time) (t : ℝ) : r t = 0 ↔ b s t = 0 := by
    constructor
    · intro h
      simp [b,h,(zero t).mp h]
    · intro h
      by_contra e
      have p : 0 < r t := (pr t).lt_of_ne (Ne.symm e)
      have q : 0 < R t := (pR t).lt_of_ne (fun k => e ((zero t).mpr k.symm))
      apply (ne_of_gt (show 0 < b s t from ?_)) h
      rcases s.2.1.eq_or_lt with l|l
      · simpa [b,← l] using p
      exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr s.2.2) p.le) (mul_pos l q)
  let F (s : Time) (x : E) : E := (x.1,adj (r x.1) (b s x.1) x.2)
  let G (s : Time) (x : E) : E := (x.1,adj (b s x.1) (r x.1) x.2)
  have cf : Continuous fun z : Time × E => F z.1 z.2 :=
    continuous_snd.fst.prodMk (adj_cont (cr.comp continuous_snd.fst) cb continuous_snd.snd
      (fun z => (zb z.1 z.2.1).mp))
  have cg : Continuous fun z : Time × E => G z.1 z.2 :=
    continuous_snd.fst.prodMk (adj_cont cb (cr.comp continuous_snd.fst) continuous_snd.snd
      (fun z => (zb z.1 z.2.1).mpr))
  refine Motion.of_inverse F G cf cg
    (fun s x => Prod.ext rfl (adj_inv (pr x.1) (pb s x.1) (zb s x.1) x.2))
    (fun s x => Prod.ext rfl (adj_inv (pb s x.1) (pr x.1) (zb s x.1).symm x.2)) ?_ ?_
  · intro x
    simp [F,b,adj,shift]
  apply image_curve <;> intro t
  · simp only [F,show b 1 t = R t by simp [b],(adj_real (pr t) (zero t).mp).1]
  · simp only [F,show b 1 t = R t by simp [b],(adj_real (pr t) (zero t).mp).2]

end
end Tame.PairArc

end
