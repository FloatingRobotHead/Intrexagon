module

public import Intrexagon.SingleStep

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Flow
open Set Metric Filter Topology Turn PL
noncomputable section

variable {A B : Set Strip} {u : Z} {d : Speed A B u} {h : Detour d}
  {e r s k V : ℝ} {b : Z → ℝ}

theorem Step.join (f : Step h e b V r k) (g : Step h e b V k s) : Step h e b V r s := by
  obtain ⟨F,a,p,l,z,v⟩ := f
  obtain ⟨G,c,q,m,w,t⟩ := g
  refine ⟨F.trans G,a.trans c,?_,?_,?_,?_⟩
  · intro x hx
    rw [Homeomorph.trans_apply,p x hx,q x hx]
  · intro x hx
    rw [Homeomorph.trans_apply,l x hx,m x hx]
  · intro x hx
    rw [Homeomorph.trans_apply,z x hx,w x hx]
  intro x
  rw [Homeomorph.trans_apply]
  exact (dist_triangle _ (F x).1 _).trans ((add_le_add (t (F x)) (v x)).trans_eq (by rw [← add_mul,sub_add_sub_cancel]))

theorem segments (P : ℝ → ℝ → Prop) {δ : ℝ} (pos : 0 < δ)
    (basic : ∀ r s : ℝ, 0 ≤ r → r ≤ s → s ≤ 1 → s-r ≤ δ → P r s)
    (join : ∀ r k s, P r k → P k s → P r s) : P 0 1 := by
  have aux (n : ℕ) (x : ℝ) (h : x ∈ Icc (0:ℝ) 1) (le : x ≤ n • δ) : P 0 x := by
    induction n generalizing x with
    | zero =>
      rw [zero_smul] at le
      exact basic _ _ le_rfl h.1 h.2 (by rw [sub_zero]; exact le.trans pos.le)
    | succ n ih =>
      rw [succ_nsmul] at le
      have u := max_le h.1 (sub_le_self x pos.le)
      exact join _ _ _ (ih (max 0 (x-δ)) ⟨le_max_left _ _,u.trans h.2⟩
        (max_le (nsmul_nonneg pos.le n) (sub_le_iff_le_add.mpr le)))
        (basic _ _ (le_max_left _ _) u h.2 (sub_le_comm.mpr (le_max_right _ _)))
  obtain ⟨n,lt⟩ := exists_lt_nsmul pos 1
  exact aux n 1 ⟨zero_le_one,le_rfl⟩ lt.le

theorem Profile.full (p : Profile u e b) (h : Detour d) (ca : IsCompact A) (cb : IsCompact B)
    (v : ∀ z, b z ≠ e → d.v z ≤ V) (nn : 0 ≤ V) : Step h e b V 0 1 := by
  obtain ⟨k,kp,H⟩ := p.gates h ca cb
  have one : 1 ≤ 2*d.M + 1 := le_add_of_nonneg_left (mul_nonneg zero_le_two d.pos.le)
  have pos := zero_lt_one.trans_le one
  refine segments (Step h e b V) (div_pos kp pos) ?_ (fun _ _ _ => Step.join)
  intro r s a rs l close
  have y : dist r s = s-r := by rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr rs),neg_sub]
  have small : (2*d.M+1)*dist r s ≤ k := by
    rw [y,mul_comm]; exact (le_div_iff₀ pos).mp close
  have c := (le_mul_of_one_le_left dist_nonneg one).trans small
  obtain ⟨τ,g⟩ := H r s ⟨a.trans rs,l⟩ c
  exact g.step p ⟨a,rs.trans l⟩ ⟨a.trans rs,l⟩ rs small v nn

theorem Profile.pass (p : Profile u e b) (h : Detour d) (ca : IsCompact A) (cb : IsCompact B)
    (v : ∀ z, b z ≠ e → d.v z ≤ V) (nn : 0 ≤ V) :
    ∃ G : Strip ≃ₜ Strip, Made G ∧
      (∀ a ∈ A, G (d.fall a e) = h.travel a (b a.2)) ∧
      (∀ x ∈ B, G x = x) ∧
      (∀ x, b x.2 = e → G x = x) ∧
      (∀ x, dist (G x).1 x.1 ≤ V) := by
  obtain ⟨G,a,F,g,z,w⟩ := p.full h ca cb v nn
  refine ⟨G,a,?_,g,z,by simpa using w⟩
  intro x hx
  simpa only [Place,stage,mix,zero_mul,add_zero,one_mul,add_sub_cancel,
    add_sub_cancel_left,h.fixed_time x _ p.edge.out] using F x hx

end
end Tame.Flow

end
