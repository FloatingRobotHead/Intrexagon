module

public import Intrexagon.FreeLevels
public import Intrexagon.ScaleBox

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Stack
open Set Turn Filter Topology Metric Ray
noncomputable section

structure LocalArc (G : Space ≃ₜ Strip) (K : Knot) (L t R : ℝ) : Prop where
  chart : PL.Made G
  lt : L < t
  tr : t < R
  short : R < L + 1
  thin : Thin (trace G K) (Icc L R) (trace G K t).2

variable {G : Space ≃ₜ Strip} {K : Knot} {L t R ε : ℝ}

theorem trace_cont (G : Space ≃ₜ Strip) (K : Knot) : Continuous (trace G K) :=
  G.continuous.comp K.continuous

theorem LocalArc.avoid (a : LocalArc G K L t R) (pos : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧
      (∀ y, dist (G y) (trace G K t) < d → dist y (K.curve t) < ε) ∧
      ∀ u ∈ Icc R (L+1), d ≤ dist (trace G K u) (trace G K t) := by
  let k := trace G K
  have miss : k t ∉ k '' Icc R (L+1) := by
    rintro ⟨u,hu,e⟩
    exact knot_distinct K (a.tr.trans_le hu.1) (hu.2.trans_lt (add_lt_add_left a.lt 1))
      (G.injective e.symm)
  have o := G.isOpenMap _ (isOpen_ball (x := K.curve t) (ε := ε))
  have v : k t ∈ G '' ball (K.curve t) ε := mem_image_of_mem G (mem_ball_self pos)
  obtain ⟨d,h,s⟩ := Metric.mem_nhds_iff.mp (inter_mem (o.mem_nhds v)
    ((isCompact_Icc.image (trace_cont G K)).isClosed.isOpen_compl.mem_nhds miss))
  exact ⟨d,h,fun _ e => G.injective.mem_set_image.mp (s e).1,
    fun _ m => le_of_not_gt fun e => (s e).2 (mem_image_of_mem _ m)⟩

def Small (M : Strip ≃ₜ Strip) (δ : ℝ) : Prop := ∀ y, dist (M y) y < δ

namespace Small
variable {M : Strip ≃ₜ Strip} {δ : ℝ}

theorem fst (m : Small M δ) (y : Strip) : dist (M y).1 y.1 < δ :=
  by have h := m y; rw [Prod.dist_eq,max_lt_iff] at h; exact h.1

theorem snd (m : Small M δ) (y : Strip) : dist (M y).2 y.2 < δ :=
  by have h := m y; rw [Prod.dist_eq,max_lt_iff] at h; exact h.2

end Small

theorem LocalArc.cylinder (a : LocalArc G K L t R) (p : 0 < ε) :
    ∃ s r η : ℝ, 0 < η ∧ ∀ l ∈ Ioo (t-η) t, ∀ u ∈ Ioo t (t+η),
      ∀ M : Strip ≃ₜ Strip, Small M η →
      ∃ F : Strip ≃ₜ Strip, ScaleBox F (M (trace G K t)) s r ∧
        (∀ y, ‖F (M (G y))‖ ≤ 1 → dist y (K.curve t) < ε) ∧
        Window (F ∘ M ∘ trace G K) L l u R := by
  let k := trace G K
  obtain ⟨d,pd,near,far⟩ := a.avoid p
  have ck := trace_cont G K
  obtain ⟨s,⟨ps,sd⟩,miss⟩ := a.thin.free isCompact_Icc ck.continuousOn
    (trace_inj G K a.short) (k t).1 pd

  let sides := fun i => (dist (k i).1 (k t).1, dist (k i).2 (k t).2)
  have closed := (isCompact_Icc (a := L) (b := R) |>.image
    (show Continuous sides from (ck.fst.dist continuous_const).prodMk
      (ck.snd.dist continuous_const))).isClosed
  have empty : (s,0) ∉ sides '' Icc L R := by
    rintro ⟨i,m,e⟩
    have h : dist (k i).1 (k t).1 = s := congrArg Prod.fst e
    exact miss i m (dist_eq_zero.mp (congrArg Prod.snd e)) ((Real.dist_eq ..).symm.trans h)
  obtain ⟨c,pc,gap⟩ := Metric.isOpen_iff.mp closed.isOpen_compl (s,0) empty
  obtain ⟨r,pr,sr⟩ := exists_between (lt_min ps (lt_min (sub_pos.mpr sd) (half_pos pc)))
  obtain ⟨rs,rd,rc⟩ : r < s ∧ r < d-s ∧ r < c/2 := by simpa only [lt_min_iff] using sr
  obtain ⟨b,pb,ct⟩ := Metric.continuousAt_iff.mp (ck.continuousAt (x := t)) _ (half_pos pr)
  obtain ⟨η,hη,w⟩ := exists_between (lt_min (lt_min (half_pos (half_pos pr)) pb)
    (lt_min (sub_pos.mpr a.lt) (sub_pos.mpr a.tr)))
  obtain ⟨⟨er,eb⟩,el,eu⟩ : (η < r/2/2 ∧ η < b) ∧ η < t-L ∧ η < R-t := by
    simpa only [lt_min_iff] using w
  refine ⟨s,r,η,hη,?_⟩
  rintro l ⟨ll,lt⟩ u ⟨tu,uu⟩ M m
  obtain ⟨F,box⟩ := scale_box (M (k t)) ps pr
  have hh := (add_lt_add er er).trans_eq (add_halves (r/2))
  have delta (x : Strip) : dist (dist (M x) (M (k t))) (dist x (k t)) < r/2 :=
    (dist_dist_dist_le ..).trans_lt ((add_lt_add (m x) (m _)).trans hh)
  have bound {x y a b : ℝ} (h : dist x y < a) (le : x ≤ b) : y < a+b := by
    rw [dist_comm,Real.dist_eq] at h
    exact (sub_lt_iff_lt_add.mp (lt_of_le_of_lt (le_abs_self _) h)).trans_le (add_le_add le_rfl le)
  have close (x : Strip) (h : ‖F (M x)‖ ≤ 1) : dist x (k t) < d := by
    have ⟨v,j⟩ := box.closed.mp h
    have bnd : dist (M x) (M (k t)) ≤ s := by rw [Prod.dist_eq]; exact max_le v (j.trans rs.le)
    exact (bound (delta x) bnd).trans
      (lt_sub_iff_add_lt.mp ((half_lt_self pr).trans rd))
  refine ⟨F,box,fun y hy => near y (close _ hy),(lt_sub_comm.mp el).trans ll,
    lt.trans tu,uu.trans (lt_sub_iff_add_lt'.mp eu),a.short,?_,?_,?_⟩
  · intro i hi
    have ip : i ∈ ball t b := by
      rw [Real.ball_eq_Ioo]
      exact ⟨((sub_lt_sub_left eb t).trans ll).trans_le hi.1,hi.2.trans_lt
        (uu.trans (add_lt_add_right eb t))⟩
    have sm : dist (M (k i)) (M (k t)) < r :=
      (bound (a := r/2) (by rw [dist_comm]; exact delta (k i)) (ct ip).le).trans_eq
        (add_halves _)
    rw [Prod.dist_eq,max_lt_iff] at sm
    exact box.inside.mpr ⟨sm.1.trans rs,sm.2⟩
  · intro i hi norm
    have ⟨v,j⟩ := box.closed.mp norm
    apply box.vertical.mpr
    apply v.lt_of_ne
    intro eq
    apply gap _ (mem_image_of_mem sides hi)
    rw [mem_ball,Prod.dist_eq,max_lt_iff]
    have z : r+r < c := (add_lt_add rc rc).trans_eq (add_halves _)
    have lt := hh.trans (half_lt_self pr)
    rw [← eq]
    constructor
    · rw [dist_comm]
      exact (dist_dist_dist_le ..).trans_lt
        (((add_lt_add (m.fst (k i)) (m.fst (k t))).trans lt).trans ((lt_add_of_pos_right _ pr).trans z))
    rw [Real.dist_eq,sub_zero,abs_of_nonneg dist_nonneg]
    exact (dist_triangle4_left (M (k i)).2 (M (k t)).2 (k i).2 (k t).2).trans_lt
      ((add_lt_add_of_le_of_lt j ((add_lt_add (m.snd _) (m.snd _)).trans lt)).trans z)
  · intro i hi
    exact lt_of_not_ge fun h => (far i hi).not_gt (close _ h)

end
end Tame.Stack

end
