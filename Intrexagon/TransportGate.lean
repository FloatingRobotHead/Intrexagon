module

public import Intrexagon.Phase

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Flow
open Set Metric Filter Topology Turn PL
noncomputable section

theorem margin {X : Type*} [MetricSpace X] {S T : Set X}
    (cl : IsClosed S) (cp : IsCompact T) (d : Disjoint S T) :
    ∃ k > 0, ∀ x ∈ T, 2*k ≤ buffer S x := by
  by_cases h : T.Nonempty
  · obtain ⟨x,hx,f⟩ := cp.exists_isMinOn h (buffer_cont S).continuousOn
    have p := buffer_pos (S := S) (x := x) (by
      rw [cl.closure_eq]
      exact fun m => disjoint_left.mp d m hx)
    exact ⟨buffer S x / 2,half_pos p,fun y hy => (le_of_eq (mul_div_cancel₀ _
      (by norm_num : (2:ℝ) ≠ 0))).trans (f hy)⟩
  exact ⟨1,zero_lt_one,fun x hx => (h ⟨x,hx⟩).elim⟩

def gate (S : Set (ℝ × Strip)) (k r : ℝ) (q : Strip) := min 1 (buffer S (r,q) / k)

theorem gate_good (S : Set (ℝ × Strip)) {k : ℝ} (kp : 0 < k) (r : ℝ) :
    Gate (gate S k r) k := by
  refine ⟨kp,continuous_const.min
    (((buffer_cont S).comp (continuous_const.prodMk continuous_id)).div_const _),
    fun q => ⟨le_min zero_le_one (div_nonneg (buffer_nn _ _) kp.le),min_le_left _ _⟩,?_⟩
  intro x y
  rw [Real.dist_eq,gate,gate]
  apply (mul_le_mul_of_nonneg_left (abs_min_sub_min_le_max _ _ _ _) kp.le).trans
  rw [sub_self,abs_zero,max_eq_right (abs_nonneg _),← sub_div,abs_div,abs_of_pos kp,
    mul_div_cancel₀ _ kp.ne']
  simpa only [dist_prod_same_left] using buffer_lip S (r,x) (r,y)

variable {A B : Set Strip} {u : Z} {d : Speed A B u} {e : ℝ} {b : Z → ℝ}

structure Switchable (h : Detour d) (e : ℝ) (b : Z → ℝ) (r s k : ℝ) (τ : Strip → ℝ) : Prop
    extends Gate τ k where
  onA : ∀ a ∈ A, b a.2 ≠ e → τ (d.fall a (stage e b s a.2)) = 1
  onB : ∀ q, h.push (q,clock e b r q) ∈ B → τ q = 0

theorem Profile.gates (f : Profile u e b) (h : Detour d) (ca : IsCompact A) (cb : IsCompact B) :
    ∃ k > 0, ∀ r s, s ∈ Icc (0:ℝ) 1 → dist r s ≤ k → ∃ τ, Switchable h e b r s k τ := by
  obtain ⟨l,pos,away⟩ := f.near
  let t (x : ℝ × Strip) := stage e b x.1 x.2.2
  have ct : Continuous t := f.stage_cont.comp (continuous_fst.prodMk continuous_snd.snd)
  let S := {x : ℝ × Strip | h.push (x.2,t x) ∈ B}
  let E := Icc (0:ℝ) 1 ×ˢ (A ∩ {a : Strip | l ≤ dist a.2 u})
  let g (x : ℝ × Strip) := (x.1,d.fall x.2 (t x))
  have cl : IsClosed S := cb.isClosed.preimage (h.push_cont.comp (continuous_snd.prodMk ct))
  have cp : IsCompact E := isCompact_Icc.prod (ca.inter_right
    (isClosed_le continuous_const (continuous_snd.dist continuous_const)))
  have cg : Continuous g := continuous_fst.prodMk (d.fall_cont.comp (continuous_snd.prodMk ct))
  have dis : Disjoint S (g '' E) := by
    apply disjoint_left.mpr
    rintro _ m ⟨⟨s,a⟩,⟨hs,ha,la⟩,rfl⟩
    have ne : a.2 ≠ u := dist_pos.mp (pos.trans_le la)
    exact h.clears a _ ha ne (mix_unit f.edge.unit (f.unit a.2) hs) m
  obtain ⟨k,kp,M⟩ := margin cl (cp.image cg) dis
  refine ⟨k,kp,?_⟩
  intro r s hs rs
  refine ⟨gate S k r,gate_good S kp r,?_,?_⟩
  · intro a ha ne
    let q := d.fall a (stage e b s a.2)
    have w : 2*k ≤ buffer S (s,q) := M (g (s,a)) ⟨_,⟨hs,ha,away _ ne⟩,rfl⟩
    have l := (abs_le.mp (buffer_lip S (r,q) (s,q))).1
    rw [dist_prod_same_right] at l
    exact min_eq_left ((one_le_div kp).mpr (show k ≤ buffer S (r,q) by linarith))
  intro q m
  rw [gate,buffer_eq (show (r,q) ∈ S from m),zero_div,min_eq_right zero_le_one]

end
end Tame.Flow

end
