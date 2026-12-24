module

public import Tame.LineFamily
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.View
open Set Filter Topology Ray
noncomputable section

abbrev Form := Space →L[ℝ] ℝ

def ray (K : Knot) (t u : ℝ) := K.curve u - K.curve t

def height (K : Knot) (t : ℝ) (L : Form) (u : ℝ) : ℝ := L (ray K t u)

def Turns (K : Knot) (t : ℝ) (I : Set ℝ) : Prop :=
  ∀ n : Space, ∃ u ∈ I, K.curve u ∉ axisLine (K.curve t) n

structure Window (K : Knot) (t : ℝ) (I : Set ℝ) : Prop where
  opened : IsOpen I
  conn : IsPreconnected I
  sub : I ⊆ Ioo t (t+1)
  turn : Turns K t I

variable {K : Knot} {t x a b : ℝ} {L : Form} {I : Set ℝ}

theorem ray_cont (K : Knot) (t : ℝ) : Continuous (ray K t) :=
  K.continuous.sub continuous_const

theorem height_cont (K : Knot) (t : ℝ) (L : Form) : Continuous (height K t L) :=
  L.continuous.comp (ray_cont K t)

theorem ray_ne (hx : x ∈ Ioo t (t+1)) (K : Knot) : ray K t x ≠ 0 :=
  sub_ne_zero.mpr (knot_distinct K hx.1 hx.2).symm

theorem self_inj (K : Knot) (t : ℝ) : InjOn K.curve (Ioo t (t+1)) := by
  intro x hx y hy he
  rcases lt_trichotomy x y with h|h|h
  · exact (knot_distinct K h (by linarith [hx.1,hy.2]) he).elim
  · exact h
  · exact (knot_distinct K h (by linarith [hy.1,hx.2]) he.symm).elim

theorem Window.nonempty (w : Window K t I) : I.Nonempty := by
  obtain ⟨u,h,_⟩ := w.turn 0
  exact ⟨u,h⟩

theorem height_hits_turn (ta : t < a) (ab : a < b) (bt : b < t+1)
    (eq : height K t L a = height K t L b) (nz : height K t L a ≠ 0) :
    Turns K t (Ioo a b) := by
  intro n
  by_contra! line
  have sub : Icc a b ⊆ K.curve ⁻¹' axisLine (K.curve t) n := by
    rw [← closure_Ioo ab.ne]
    exact closure_minimal (fun u hu => line u hu)
      ((axisLine_closed _ _).preimage K.continuous)
  obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp (sub (left_mem_Icc.mpr ab.le))
  obtain ⟨s,hs⟩ := Submodule.mem_span_singleton.mp (sub (right_mem_Icc.mpr ab.le))
  unfold height ray at eq nz
  rw [← hr, ← hs, map_smul, map_smul,smul_eq_mul,smul_eq_mul] at eq
  rw [← hr, map_smul,smul_eq_mul] at nz
  have rs := mul_right_cancel₀ (right_ne_zero_of_mul nz) eq
  have same : K.curve a - K.curve t = K.curve b - K.curve t := by
    rw [←hr,←hs,rs]
  exact knot_distinct K ab (by linarith) (sub_left_inj.mp same)

theorem window_of_height (hx : x ∈ Ioo t (t+1)) (pos : 0 < height K t L x) :
    ∃ I : Set ℝ, Window K t I ∧ ∀ u ∈ I, 0 < height K t L u := by
  let h := height K t L
  have ch : Continuous h := height_cont K t L
  have z : h t = 0 := by simp [h,height,ray]
  have z' : h (t+1) = 0 := by simp [h,height,ray,K.periodic t]
  let m := h x / 2
  have pm : 0 < m := half_pos pos
  have lt : m < h x := half_lt_self pos
  let S := {u : ℝ | h u = m}
  have closed : IsClosed S := isClosed_eq ch continuous_const
  obtain ⟨p,hp,e⟩ := intermediate_value_Icc hx.1.le ch.continuousOn
    (show m ∈ Icc (h t) (h x) by rw [z]; exact ⟨pm.le,lt.le⟩)
  obtain ⟨q,hq,g⟩ := intermediate_value_Icc' hx.2.le ch.continuousOn
    (show m ∈ Icc (h (t+1)) (h x) by rw [z']; exact ⟨pm.le,lt.le⟩)
  obtain ⟨a,⟨⟨ta,ax⟩,ea⟩,ma⟩ :=
    (isCompact_Icc.inter_right closed).exists_isMaxOn
      (show (Icc t x ∩ S).Nonempty from ⟨p,hp,e⟩) continuousOn_id
  obtain ⟨b,⟨⟨xb,bt⟩,eb⟩,mb⟩ :=
    (isCompact_Icc.inter_right closed).exists_isMinOn
      (show (Icc x (t+1) ∩ S).Nonempty from ⟨q,hq,g⟩) continuousOn_id
  change h a = m at ea
  change h b = m at eb
  have ta' := ta.lt_of_ne (by rintro rfl; exact pm.ne (z.symm.trans ea))
  have ax' := ax.lt_of_ne (by rintro rfl; exact lt.ne ea.symm)
  have xb' := xb.lt_of_ne (by rintro rfl; exact lt.ne eb.symm)
  have bt' := bt.lt_of_ne (by rintro e; rw [e,z'] at eb; exact pm.ne eb)
  refine ⟨Ioo a b,⟨isOpen_Ioo,isPreconnected_Ioo,Ioo_subset_Ioo ta bt,
    height_hits_turn (K := K) (L := L) ta' (ax'.trans xb') bt' (ea.trans eb.symm)
      (ea.symm ▸ pm.ne' : h a ≠ 0)⟩,?_⟩
  intro y hy
  change 0 < h y
  by_contra! low
  rcases le_total y x with yx|xy
  · obtain ⟨u,hu,eu⟩ := intermediate_value_Icc yx ch.continuousOn
      (show m ∈ Icc (h y) (h x) from ⟨low.trans pm.le,lt.le⟩)
    have le : u ≤ a := ma (show u ∈ Icc t x ∩ S from
      ⟨⟨ta.trans (hy.1.le.trans hu.1),hu.2⟩,eu⟩)
    exact (hy.1.trans_le hu.1).not_ge le
  · obtain ⟨u,hu,eu⟩ := intermediate_value_Icc' xy ch.continuousOn
      (show m ∈ Icc (h y) (h x) from ⟨low.trans pm.le,lt.le⟩)
    have le : b ≤ u := mb (show u ∈ Icc x (t+1) ∩ S from
      ⟨⟨hu.1,hu.2.trans (hy.2.le.trans bt)⟩,eu⟩)
    exact (hu.2.trans_lt hy.2).not_ge le

theorem first_window (K : Knot) (t : ℝ) : ∃ I : Set ℝ, Window K t I := by
  have hx : t+1/2 ∈ Ioo t (t+1) := ⟨by linarith,by linarith⟩
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_eq_one ℝ (ray_ne hx K)
  let L : Form := ⟨f,f.continuous_of_finiteDimensional⟩
  have pos : 0 < height K t L (t+1/2) := by
    change 0 < f _
    exact hf.symm ▸ zero_lt_one
  obtain ⟨I,w,_⟩ := window_of_height hx pos
  exact ⟨I,w⟩

end
end Tame.View

end
