module

public import Intrexagon.ChordLimit

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Chord
open Filter Topology
noncomputable section

def Opens (B X C V : Pt) :=
  ∃ α β : ℝ, 0 < α ∧ 0 < β ∧ V = α • (X-B) + β • (B-C)

variable {B X C D V : Pt} {b x c d δ : ℝ}

theorem f_factor (e : D = B + δ • V) : f B C D = δ * det (B-C) V := by
  rw [f,e,add_sub_right_comm,det_right_form,map_add,map_smul,smul_eq_mul,
    ← det_right_form,← det_right_form,det_self,zero_add]

theorem q_factor (e : D = B + δ • V) : q B X C D = δ * det (B-X) V := by
  rw [q_area]
  exact f_factor e

theorem s_initial (B X C : Pt) : s X C B = t B X C := (det_turn _ _).symm

theorem r_initial (B X C : Pt) (b x c d : ℝ) :
    r B X C B b x c d = (b-d)*t B X C := by
  rw [r,q_area,det_self,f,det_self,s_initial,mul_zero,mul_zero,zero_add,sub_zero,sub_mul]

theorem Opens.products (o : Opens B X C V) (ne : t B X C ≠ 0) :
    0 < det (B-C) V * t B X C ∧ 0 < det (B-C) V * det (B-X) V := by
  obtain ⟨α,β,a,h,rfl⟩ := o
  have ⟨eq₁,eq₂⟩ := det_mix (U := α • (X-B) + β • (B-C)) rfl
  have ar : det (B-C) (X-B) = t B X C := by rw [det_sub_target X B C,det_self,sub_zero]; rfl
  rw [ar,← det_turn] at eq₁
  rw [ar] at eq₂
  have rev (W : Pt) : det (B-X) W = det W (X-B) := by
    rw [det_turn W,det_form,det_form,map_sub,map_sub,neg_sub]
  rw [eq₁,rev,eq₂,mul_assoc,mul_mul_mul_comm]
  have sq := mul_self_pos.mpr ne
  exact ⟨mul_pos a sq,mul_pos (mul_pos a h) sq⟩

variable {ι : Type} {l : Filter ι} {B' X' C' D' V' : ι → Pt}
  {b' x' c' d' ε : ι → ℝ}

theorem Opens.eventual (o : Opens B X C V) (ne : t B X C ≠ 0) (db : d < b)
    (cb : Tendsto B' l (𝓝 B)) (cx : Tendsto X' l (𝓝 X))
    (cc : Tendsto C' l (𝓝 C)) (cd : Tendsto D' l (𝓝 B)) (cv : Tendsto V' l (𝓝 V))
    (hb : Tendsto b' l (𝓝 b)) (hx : Tendsto x' l (𝓝 x))
    (hc : Tendsto c' l (𝓝 c)) (hd : Tendsto d' l (𝓝 d))
    (step : ∀ᶠ i in l, 0 < ε i ∧ D' i = B' i + ε i • V' i) :
    ∀ᶠ i in l, Cross (B' i) (X' i) (C' i) (D' i) (b' i) (x' i) (c' i) (d' i) := by
  have df := det_lim (cb.sub cc) (cd.sub cc)
  have ds := (det_lim (cx.sub cc) (cd.sub cc)).neg
  have dt := det_lim (cb.sub cc) (cx.sub cc)
  have dq := (df.add ds).sub dt
  have dr := (((hx.mul df).add (hb.mul ds)).sub (hd.mul dt)).sub (hc.mul dq)
  have cf := det_lim (cb.sub cc) cv
  have cq := det_lim (cb.sub cx) cv
  obtain ⟨p,pq⟩ := o.products ne
  have ps : 0 < det (B-C) V * s X C B := by rw [s_initial]; exact p
  have pr : 0 < det (B-C) V * r B X C B b x c d := by
    rw [r_initial,mul_left_comm]
    exact mul_pos (sub_pos.mpr db) p
  filter_upwards [step,(cf.mul dr).eventually (lt_mem_nhds pr),
    (cf.mul ds).eventually (lt_mem_nhds ps),(cf.mul dt).eventually (lt_mem_nhds p),
    (cf.mul cq).eventually (lt_mem_nhds pq)] with i e ar sf tf qf
  constructor
  · rw [f_factor e.2,mul_assoc]; exact mul_pos e.1 ar
  · rw [f_factor e.2,mul_assoc]; exact mul_pos e.1 sf
  · rw [f_factor e.2,mul_assoc]; exact mul_pos e.1 tf
  · rw [f_factor e.2,q_factor e.2,mul_mul_mul_comm]; exact mul_pos (mul_pos e.1 e.1) qf

end
end Tame.Chord

end
