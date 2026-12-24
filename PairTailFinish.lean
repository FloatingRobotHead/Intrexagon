module

public import PairTailOrder
public import ApproachUsable
public import JExit

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box.Mixed.Sweep
open Filter Topology Set ScaleArray.Sweep Triangle
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L} {m : ℕ}
    {E : PlaneEquation A.P} {z : ℕ → Triple} {rev : Bool} {P : Space}
    {v : ℕ → Fin 6 → ℝ}

private theorem mixed_times {w : ℚ} {t : ℝ} {u : Fin 6 → ℝ} {i k : ℕ → ℕ}
    (cv : Tendsto (v ∘ k) atTop (𝓝 u))
    (last : ∀ n, v (i n) 5 = t ∧ v (k n) 5 = t)
    (ord : ∀ n, if rev then StrictMono (v n) ∧ v n 5 < v n 0 + 1
      else StrictAnti (v n) ∧ v n 0 < v n 5 + 1)
    (early : ∀ n, if rev then v (i n) 3 < w ∧ (w:ℝ) < v (i n) 4
        else v (i n) 4 < w ∧ (w:ℝ) < v (i n) 3)
    (late : ∀ n, if rev then v (k n) 3 < w ∧ (w:ℝ) < v (k n) 4
        else v (k n) 4 < w ∧ (w:ℝ) < v (k n) 3) (n) :
    if rev then u 3 < v (i n) 4 ∧ v (i n) 4 < u 5 else u 5 < v (i n) 4 ∧ v (i n) 4 < u 3 := by
  have eq : u 5 = t := tendsto_nhds_unique (tendsto_pi_nhds.mp cv 5)
    (tendsto_const_nhds.congr (fun m => (last m).2.symm))
  have c := tendsto_pi_nhds.mp cv 3
  rw [eq,← (last n).1]
  cases rev
  · have lo : (w:ℝ) ≤ u 3 := ge_of_tendsto' c (fun m => (late m).2.le)
    exact ⟨(ord _).1 (by decide : (4:Fin 6) < 5),(early n).1.trans_le lo⟩
  have hi : u 3 ≤ (w:ℝ) := le_of_tendsto' c (fun m => (late m).1.le)
  exact ⟨hi.trans_lt (early n).2,(ord _).1 (by decide : (4:Fin 6) < 5)⟩

set_option maxHeartbeats 1600000 in
theorem RowLifts.finish (h : RowLifts A E m rev z P v) (mix : MixedEnds A E rev)
    (rate : A.Dyadic) (straight : StraightRows A E m rev z P v)
    : Minor.HasCertificate K := by
  by_contra no
  classical
  let color (n : ℕ) : Bool := decide (Access K E (-1) (z n).V)
  obtain ⟨⟨a,j,b,c,C,s,t,w⟩,recur⟩ := repeated_label _ (h.labels straight color)
  obtain ⟨J,hJ⟩ := pow_unbounded_of_one_lt ((C:ℝ) / c) (by norm_num : (1:ℝ) < 2)
  obtain ⟨g,⟨i,mi,pair⟩,gap⟩ := (recur.and_eventually (eventually_ge_atTop J)).exists
  let k (n : ℕ) := i n + g
  have mk : StrictMono k := fun _ _ lt => Nat.add_lt_add_right (mi lt) g
  let D := unitAxis (P - (z a).A)
  let l := along D
  let x := across D j
  have compact := (knot_compact K).image
    (show Continuous (fun Y => l (Y-P)) from
      l.continuous_of_finiteDimensional.comp (continuous_id.sub continuous_const))
  obtain ⟨T,_,f,mf,ct₀⟩ := compact.tendsto_subseq
    (x := fun n => l ((z (i n)).G-P)) (fun n => ⟨_,⟨v (i n) 4,h.g _⟩,rfl⟩)
  obtain ⟨r,u,y,off,line⟩ := straight (k ∘ f) (mk.comp mf)
  let φ := f ∘ r.φ
  let I := i ∘ φ
  let B := k ∘ φ
  have early (n) := (pair (φ n)).1
  have late (n) := (pair (φ n)).2
  simp only [rowTest,forall_and] at early late
  obtain ⟨_,lastI,signI,hc,cC,_,lowI,ordI,highI,_,st,farI,cutI⟩ := early
  obtain ⟨axis,lastB,signB,_,_,side,lowB,ordB,highB,nearB,_,_,cutB⟩ := late
  have hC := (hc 0).trans (cC 0)
  have far := (div_lt_iff₀ (hc 0)).mp (hJ.trans_le (pow_le_pow_right₀ (by norm_num) gap))
  let U := longitudinal r.A r.W r.Z (A.p m)
  let R := transverse r.W r.Z rev
  have dir : D = unitAxis U := by
    obtain ⟨n,e⟩ := ((r.axis_const y.fixed line)).exists
    exact (axis n).symm.trans e
  have hl : 0 < l U := by
    unfold l
    rw [dir,along_axis r.nonzero]
    exact norm_pos_iff.mpr r.nonzero
  have hx : x U = 0 := by unfold x; rw [dir,across_axis r.nonzero]
  have positive : 0 < x R := by
    have lim := (x.continuous_of_finiteDimensional.tendsto _).comp r.tracks.transverse
    have pos : (c:ℝ) ≤ x R := ge_of_tendsto' lim (fun n => (side n).le)
    exact (hc 0).trans_le pos
  have times := mixed_times (v := v) (i := I) (k := B) (w := w) (t := v a 5) (rev := rev)
    y.cv (fun n => ⟨lastI n,lastB n⟩) (fun n => (h.data n).ord) cutI cutB
  let Y (n) := v (I n) 4
  have cross (n) : K.curve (Y n) = (z (I n)).G ∧ (z (I n)).G ∈ A.P ∧
      (Access K E (-1) (z (B n)).V ∨ Access K E 1 (z (I n)).G) ∧
      (if rev then u 3 < Y n ∧ Y n < u 5 else u 5 < Y n ∧ Y n < u 3) := by
    refine ⟨h.g _,(h.on _).2,?_,times n⟩
    rcases h.danger (I n) with neg|pos
    · have eq := (signB n).trans (signI n).symm
      exact .inl (of_decide_eq_true (eq.trans (decide_eq_true neg)))
    exact .inr pos
  let V := l (K.curve (u 1)-P)
  have cv : Tendsto (fun n => l ((z (B n)).V-P)) atTop (𝓝 V) := by
    have m' := (K.continuous.tendsto _).comp (tendsto_pi_nhds.mp y.cv 1)
    exact ((l.continuous_of_finiteDimensional.tendsto _).comp (m'.sub_const P)).congr
      (fun n => congrArg (fun Z => l (Z-P)) (y.q n))
  have ct : Tendsto (fun n => l ((z (I n)).G-P)) atTop (𝓝 T) :=
    ct₀.comp r.mono.tendsto_atTop
  have vt : V < T := by
    have le : V ≤ s := le_of_tendsto' cv (fun n => (nearB n).le)
    have ge : (t:ℝ) ≤ T := ge_of_tendsto' ct (fun n => (farI n).le)
    exact (le.trans_lt (st 0)).trans_le ge
  have rat (n) : 0 < slope l x P (z (I n)).G ∧
      slope l x P (z (B n)).V / slope l x P (z (I n)).G ∈ Ioo (c / 2^g / (C:ℝ)) 1 := by
    exact ratio_bounds (hc 0) hC far (A.sizes m (I n)).2.2.1 (rate m (I n) g)
      (lowI n) ((ordI n).trans (highI n)) ((lowB n).trans (ordB n)) (highB n)
  have cr : Tendsto (fun n => slope l x P (z (I n)).G) atTop (𝓝 0) := by
    have mono : StrictMono I := mi.comp (mf.comp r.mono)
    have lim := ((A.μ_zero m).comp mono.tendsto_atTop).const_mul (C:ℝ)
    rw [mul_zero] at lim
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim
      (fun n => (rat n).1.le) (fun n => ((ordI n).trans (highI n)).le)
  exact no (y.paired_exit (b := Y) (G := fun n => (z (I n)).G) mix no hl hx positive
    (y.eventually_outside mix no hl hx positive) cross (by have := hc 0; positivity) vt cv ct cr rat)

end
end Tame.Ray.Box.Mixed.Sweep

end
