module

public import Crossings

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Hull
open Set
def Wave (a b c d : ℝ) : Prop :=
  (0 < a ∧ b ≤ 0 ∧ 0 < c ∧ d ≤ 0) ∨
  (0 ≤ a ∧ b < 0 ∧ 0 ≤ c ∧ d < 0) ∨
  (a < 0 ∧ 0 ≤ b ∧ c < 0 ∧ 0 ≤ d) ∨
  (a ≤ 0 ∧ 0 < b ∧ c ≤ 0 ∧ 0 < d)

def FourCuts (K : Knot) (H : Space →ₗ[ℝ] ℝ) (s : ℝ) : Prop :=
  ∃ a b c d : ℝ, a < b ∧ b < c ∧ c < d ∧ d < a+1 ∧
    Wave (H (K.curve a)-s) (H (K.curve b)-s) (H (K.curve c)-s) (H (K.curve d)-s)

def secondHull (K : Knot) : Set Space :=
  {x | ∀ H : Space →ₗ[ℝ] ℝ, H ≠ 0 → FourCuts K H (H x)}

def Good (h : Fin 6 → ℝ) : Prop :=
  ∃ i j k l, i < j ∧ j < k ∧ k < l ∧ Wave (h i) (h j) (h k) (h l)

theorem transfer {K : Knot} {t : Fin 6 → ℝ} (ord : StrictMono t)
    (width : t 5 < t 0 + 1) {H : Space →ₗ[ℝ] ℝ} {s : ℝ}
    (g : Good (fun i => H (K.curve (t i))-s)) : FourCuts K H s := by
  obtain ⟨i,j,k,l,a,b,c,w⟩ := g
  exact ⟨_,_,_,_,ord a,ord b,ord c,
    (ord.monotone (show l ≤ 5 by omega)).trans_lt
      (width.trans_le (add_le_add_left (ord.monotone (Fin.zero_le i)) 1)),w⟩
end Tame.Hull
namespace Tame.Solid
open Direct Hull Set Topology Filter
noncomputable section
abbrev Dir := Space →L[ℝ] ℝ
abbrev SixH := Fin 6 → ℝ
def alt (h : SixH) := ∃ i j k l, i < j ∧ j < k ∧ k < l ∧
  0 < h i ∧ h j < 0 ∧ 0 < h k ∧ h l < 0
def strict (h : SixH) := alt h ∨ alt (-h)
def ht (v : V6) (x : Space) (H : Dir) : SixH := fun i => H (v i) - H x
def robust (v : V6) (x : Space) :=
  ∀ H ∈ Metric.sphere (0 : Dir) 1, strict (ht v x H)

def repair (h : SixH) (d : ℝ) := 0 < d ∧
  ((0 < h 0 ∧ h 1 < 0 ∧ 0 < h 2) ∨ (0 < h 3 ∧ h 4 < 0 ∧ 0 < h 5))
def ready (h : SixH) (d : ℝ) := strict h ∨ repair h d ∨ repair (-h) (-d)

lemma uniform (v : V6) (x d : Space)
    (a : ∀ H ∈ Metric.sphere (0 : Dir) 1, ready (ht v x H) (H d)) :
    ∀ᶠ y in 𝓝 x, ∀ H ∈ Metric.sphere (0 : Dir) 1, ready (ht v y H) (H d) := by
  have op : IsOpen {p : Space × Dir | ready (ht v p.1 p.2) (p.2 d)} := by
    simp only [ready,strict,alt,repair,ht,Pi.neg_apply,ofPred_exists,ofPred_and,ofPred_or]
    repeat' first | (apply isOpen_iUnion; intro) | apply IsOpen.inter | apply IsOpen.union
    all_goals exact isOpen_lt (by fun_prop) (by fun_prop)
  exact (isCompact_sphere (0 : Dir) 1).eventually_forall_of_forall_eventually
    fun H m => op.eventually_mem (show (x,H) ∈ _ from a H m)

def low (h : SixH) := (h 0 ≤ 0 ∨ h 1 ≤ 0 ∨ h 2 ≤ 0) ∧ (h 3 ≤ 0 ∨ h 4 ≤ 0 ∨ h 5 ≤ 0)
lemma fix {h k : SixH} {r d : ℝ} (l : low h) (a : repair k d) (p : 0 < r)
    (e : ∀ i, k i = h i - r*d) : strict k := by
  have neg (i) (b : h i ≤ 0) : k i < 0 := by rw [e]; exact sub_neg.mpr (b.trans_lt (mul_pos p a.1))
  rcases a.2 with ⟨u,v,w⟩|⟨u,v,w⟩
  · left
    rcases l.2 with b|b|b
    all_goals exact ⟨0,1,2,_,by decide,by decide,by decide, u,v,w,neg _ b⟩
  right
  simp only [alt,Pi.neg_apply,neg_pos,neg_neg_iff_pos]
  rcases l.1 with b|b|b
  all_goals exact ⟨_,3,4,5,by decide,by decide,by decide,neg _ b,u,v,w⟩

lemma negStrict {h : SixH} (hs : strict (-h)) : strict h := by simpa [strict,or_comm] using hs

lemma thicken {v : V6} (x d : Space) {P : Space → Prop}
    (extra : ∀ᶠ y in 𝓝 x, P y)
    (hyp : ∀ H ∈ Metric.sphere (0 : Dir) 1, ready (ht v x H) (H d) ∧ low (ht v x H)) :
    (interior {y | robust v y ∧ P y}).Nonempty := by
  have a : Tendsto (fun r : ℝ => x + r • d) (𝓝[>] 0) (𝓝 x) := by
    simpa using! (continuous_const.add (continuous_id.smul continuous_const) :
      Continuous fun r : ℝ => x + r • d).continuousWithinAt (x:=0) (s:=Ioi 0) |>.tendsto
  obtain ⟨r,p,extraY,b⟩ := (eventually_mem_nhdsWithin.and (a.eventually
    (extra.eventually_nhds.and (uniform v x d fun H m => (hyp H m).1)))).exists
  let y := x + r • d
  have sy : robust v y := by
    intro H m
    have eq (i) : ht v y H i = ht v x H i - r * H d := by simp [ht,y]; ring
    rcases b H m with t|t|t
    · exact t
    · exact fix (hyp H m).2 t p eq
    apply negStrict
    have mh : -H ∈ Metric.sphere (0 : Dir) 1 := by simpa [Metric.mem_sphere] using m
    apply fix (hyp (-H) mh).2 t p
    intro i
    simp [ht]; ring
  refine ⟨y,mem_interior_iff_mem_nhds.mpr ?_⟩
  filter_upwards [extraY,uniform v y 0 (fun H h => Or.inl (sy H h))] with z vz hz
  exact ⟨fun H m => by simpa [ready,repair] using hz H m,vz⟩

lemma blocks {h : SixH} (a : 0 < h 0 ∨ 0 < h 1) (b : h 1 < 0 ∨ h 2 < 0)
    (c : 0 < h 3 ∨ 0 < h 4) (d : h 4 < 0 ∨ h 5 < 0) : alt h := by
  rcases a with a|a <;> rcases b with b|b <;> rcases c with c|c <;> rcases d with d|d
  all_goals first | exact False.elim (lt_asymm a b) | exact False.elim (lt_asymm c d) |
    exact ⟨_,_,_,_,by decide,by decide,by decide,a,b,c,d⟩

def mid (a b c : ℝ) :=
  (a < b ∧ b < c) ∨ (a = b ∧ b = c) ∨ (c < b ∧ b < a)
lemma projected {A B C : Space} (H : Form) (s : ℝ) (h : Sbtw ℝ A B C) :
    mid (H A-s) (H B-s) (H C-s) := by
  obtain ⟨⟨t,⟨l,r⟩,rfl⟩,_⟩ := sbtw_iff_mem_image_Ioo_and_ne.mp h
  rw [AffineMap.lineMap_apply_module, ← show edge A C t = (1-t) • A + t • C by rfl,edgeH]
  rcases lt_trichotomy (H A) (H C) with p|p|p
  · exact .inl ⟨by linarith [mul_lt_mul_of_pos_left p l],
      by linarith [mul_lt_mul_of_pos_left p (sub_pos.mpr r)]⟩
  · exact .inr (.inl ⟨by rw [p]; ring,by rw [p]; ring⟩)
  exact .inr (.inr ⟨by linarith [mul_lt_mul_of_pos_left p (sub_pos.mpr r)],
    by linarith [mul_lt_mul_of_pos_left p l]⟩)

lemma algebra {h : SixH} {i p q j : ℝ}
    (ai : mid (h 0) i (h 1)) (uq : mid (h 1) q (h 2))
    (wp : mid (h 3) p (h 4)) (zj : mid (h 4) j (h 5))
    (ip : mid i p q) (qj : mid p q j) (bal : q = -p)
    (nf : h 0 ≤ 0 → h 1 ≤ 0 → h 2 ≤ 0 → 0 ≤ h 3 → 0 ≤ h 4 → 0 ≤ h 5 → False) :
    ready h (-h 1-h 4) ∧ low h := by
  unfold mid at *
  refine ⟨?_, by unfold low; constructor <;> grind (splits := 16)⟩
  rcases lt_trichotomy p 0 with a|a|a
  · left; right; apply blocks <;> simp only [Pi.neg_apply,neg_pos,neg_neg_iff_pos] <;> grind
  · have both : i = 0 ∧ p = 0 ∧ q = 0 ∧ j = 0 := by grind
    by_cases b : h 1 < 0 ∧ 0 < h 4
    · exact .inl (.inl ⟨0,1,2,3,by decide,by decide,by decide,by grind⟩)
    by_cases c : 0 < h 1 ∧ h 4 < 0
    · exact .inl (.inr ⟨0,1,2,3,by decide,by decide,by decide,by simp; grind⟩)
    right
    simp only [repair,Pi.neg_apply,neg_pos,neg_neg_iff_pos]
    rcases lt_trichotomy (h 1) 0 with u|u|u <;> grind (splits := 18)
  left; left; apply blocks <;> grind (splits := 16)

lemma displace {v : V6} {i p q j : Space}
    (ai : Sbtw ℝ (v 0) i (v 1)) (uq : Sbtw ℝ (v 1) q (v 2))
    (wp : Sbtw ℝ (v 3) p (v 4)) (zj : Sbtw ℝ (v 4) j (v 5))
    (ip : Sbtw ℝ i p q) (qj : Sbtw ℝ p q j)
    (tr : TrefoilHexagon v) {P : Space → Prop}
    (extra : ∀ᶠ y in 𝓝 (midpoint ℝ p q), P y) :
    (interior {y | robust v y ∧ P y}).Nonempty := by
  let M := midpoint ℝ p q
  apply thicken M (M-v 1+(M-v 4)) extra
  intro H m
  let h := ht v M H
  have bal : H q-H M = -(H p-H M) := by
    simp [M,midpoint_eq_smul_add, map_smul]; ring

  have midH := fun {A B C : Space} => @projected A B C H.toLinearMap (H M)
  rw [show H (M-v 1+(M-v 4)) = -h 1-h 4 by simp [h,ht]; ring]
  refine algebra (midH ai) (midH uq) (midH wp) (midH zj) (midH ip) (midH qj) bal ?_
  apply noSplit tr
  intro e
  have zero : H = 0 := ContinuousLinearMap.ext fun x => congrArg (fun L : Form => L x) e
  simp [zero] at m

lemma reord {h : SixH} (a : alt (h ∘ flipSix)) : strict h := by
  norm_num [strict,alt,Fin.exists_fin_succ,flipEq,Matrix.cons_val] at a ⊢
  grind (splits := 40)

lemma unscale {v : V6} {x : Space} (w : robust v x) {H : Form} (nz : H ≠ 0) :
    strict (fun i => H (v i)-H x) := by
  let G := LinearMap.toContinuousLinearMap H
  have ne : G ≠ 0 := (map_ne_zero_iff _ LinearMap.toContinuousLinearMap.injective).mpr nz
  have pos := inv_pos.mpr (norm_pos_iff.mpr ne)
  have m : ‖G‖⁻¹ • G ∈ Metric.sphere (0 : Dir) 1 := by
    rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos pos,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr ne)]
  have e (i) : ht v x (‖G‖⁻¹ • G) i = ‖G‖⁻¹ * (H (v i)-H x) := by
    rw [mul_sub]; rfl
  have neg (z : ℝ) : ‖G‖⁻¹*z < 0 ↔ z < 0 := ⟨fun b => neg_of_mul_neg_right b pos.le,mul_neg_of_pos_of_neg pos⟩
  simpa only [strict,alt,Pi.neg_apply,e,neg_pos,neg_neg_iff_pos,
    mul_pos_iff_of_pos_left pos,neg] using w _ m
lemma return_order {v : V6} {P : Space → Prop}
    (f : (interior {y | robust (v ∘ flipSix) y ∧ P y}).Nonempty) :
    (interior {y | robust v y ∧ P y}).Nonempty := by
  apply Set.Nonempty.mono _ f
  apply interior_mono
  intro x w
  constructor
  · intro H m
    rcases w.1 H m with a|a
    · exact reord (h:=ht v x H) a
    exact negStrict (reord (h:=-ht v x H) a)
  exact w.2

theorem solid_hex {v : V6} (tr : TrefoilHexagon v) :
    (interior {y | robust v y ∧ True}).Nonempty := by
  have aux {w : V6} (r : TrefoilHexagon w) (h : FourCrossings w) : (interior {y | robust w y ∧ True}).Nonempty := by
    obtain ⟨_,_,_,_,a,b,c,d,e,f⟩ := h
    exact displace a b c d e f r (Eventually.of_forall fun _ => trivial)
  exact (cross_or_flip tr).elim (aux tr) (fun h => return_order (aux (tr.reverse.rotate 4) h))

theorem strict_ball (A : IntrexagonTheorem) (K : Knot) (kn : ¬ IsUnknot (range K.curve)) :
    ∃ (t : Fin 6 → ℝ) (x : Space) (r : ℝ), StrictMono t ∧ (∀ i, t i ∈ Ico 0 1) ∧
      TrefoilHexagon (K.curve ∘ t) ∧ 0 < r ∧ ∀ y ∈ Metric.ball x r, ∀ H : Form, H ≠ 0 →
        strict (fun i => H (K.curve (t i))-H y) := by
  obtain ⟨t,o,m,tr⟩ := A K kn
  obtain ⟨x,h⟩ := solid_hex tr
  obtain ⟨r,p,b⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h)
  exact ⟨t,x,r,o,m,tr,p,fun _ hy _ ne => unscale (b hy).1 ne⟩

theorem solid_second_hull (A : IntrexagonTheorem) (K : Knot) (kn : ¬ IsUnknot (range K.curve)) :
    (interior (secondHull K)).Nonempty := by
  obtain ⟨t,x,r,o,m,_,p,b⟩ := strict_ball A K kn
  refine ⟨x,mem_interior_iff_mem_nhds.mpr (Metric.mem_nhds_iff.mpr ⟨r,p,?_⟩)⟩
  intro y hy H ne
  apply transfer (t:=t) o (by linarith [(m 0).1,(m 5).2])
  rcases b y hy H ne with ⟨i,j,k,l,ij,jk,kl,a,b,c,d⟩|⟨i,j,k,l,ij,jk,kl,a,b,c,d⟩
  · exact ⟨i,j,k,l,ij,jk,kl,.inl ⟨a,b.le,c,d.le⟩⟩
  simp only [Pi.neg_apply,neg_pos,neg_neg_iff_pos] at a b c d
  exact ⟨i,j,k,l,ij,jk,kl,.inr (.inr (.inl ⟨a,b.le,c,d.le⟩))⟩
end
end Tame.Solid

end
