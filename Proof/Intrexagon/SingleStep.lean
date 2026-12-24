module

public import Intrexagon.TransportGate

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Flow
open Set Metric Filter Topology Turn PL
noncomputable section

variable {A B : Set Strip} {u : Z} {d : Speed A B u} {h : Detour d}
  {e r s k V : ℝ} {b : Z → ℝ} {τ : Strip → ℝ}

def Place (h : Detour d) (e : ℝ) (b : Z → ℝ) (r : ℝ) (a : Strip) :=
  h.travel a (stage e b r a.2)

def Step (h : Detour d) (e : ℝ) (b : Z → ℝ) (V r s : ℝ) :=
  ∃ G : Strip ≃ₜ Strip, Made G ∧
    (∀ a ∈ A, G (Place h e b r a) = Place h e b s a) ∧
    (∀ x ∈ B, G x = x) ∧
    (∀ x, b x.2 = e → G x = x) ∧
    (∀ x, dist (G x).1 x.1 ≤ (s-r)*V)

theorem Switchable.place (g : Switchable h e b r s k τ)
    {F : Strip ≃ₜ Strip} (f : Realizes h (switch e b r s τ) F)
    (a : Strip) (m : a ∈ A) : F a = Place h e b s a := by
  apply f.travel
  by_cases ne : b a.2 = e
  · simp [switch,stage,mix,Speed.fall,ne]
  rw [switch,g.onA a m ne]
  simp [stage,mix,Speed.fall]

theorem Switchable.bound (g : Switchable h e b r s k τ)
    (p : Profile u e b) (rs : r ≤ s)
    (v : ∀ z, b z ≠ e → d.v z ≤ V) (nn : 0 ≤ V)
    {F G : Strip ≃ₜ Strip} (f : Realizes h (clock e b r) F)
    (a : Realizes h (switch e b r s τ) G) (x : Strip) :
    dist (G x).1 (F x).1 ≤ (s-r)*V := by
  obtain ⟨q,rfl⟩ := a.onto x
  rw [a.form,f.travel (a := d.liftAt (q,switch e b r s τ q))
    (r := stage e b r q.2) rfl]
  change dist q.1 (q.1 + stage e b (mix r (τ q) s) q.2 * d.v q.2 -
      stage e b r q.2 * d.v q.2) ≤ _
  rw [dist_comm,Real.dist_eq,add_sub_assoc,add_sub_cancel_left,← sub_mul,abs_mul,abs_sub_comm,
    abs_of_nonneg (d.nn _)]
  by_cases near : b q.2 = e
  · simp only [stage,mix,near,sub_self,mul_zero,add_zero,abs_zero,zero_mul]
    exact mul_nonneg (sub_nonneg.mpr rs) nn
  have gap := (mix_gap p.edge.unit (p.unit q.2) r (mix r (τ q) s)).trans
    (mix_small r s (g.unit q))
  rw [Real.dist_eq r s,abs_of_nonpos (sub_nonpos.mpr rs),neg_sub] at gap
  exact mul_le_mul gap (v _ near) (d.nn _) (sub_nonneg.mpr rs)

theorem Switchable.step (g : Switchable h e b r s k τ)
    (p : Profile u e b) (hr : r ∈ Icc (0:ℝ) 1) (hs : s ∈ Icc (0:ℝ) 1)
    (rs : r ≤ s) (close : (2*d.M+1)*dist r s ≤ k)
    (v : ∀ z, b z ≠ e → d.v z ≤ V) (nn : 0 ≤ V) : Step h e b V r s := by
  obtain ⟨F,f⟩ := (p.clock d hr).realize h
  obtain ⟨G,a⟩ := (p.switch g.toGate hr hs close).realize h
  refine ⟨F.symm.trans G,f.appr.symm.trans a.appr,?_,?_,?_,?_⟩
  · intro x hx
    have z : F x = Place h e b r x := f.travel rfl
    rw [← z,Homeomorph.trans_apply,F.symm_apply_apply,g.place a x hx]
  · intro x hx
    obtain ⟨y,rfl⟩ := F.surjective x
    obtain ⟨q,rfl⟩ := f.onto y
    rw [Homeomorph.trans_apply,F.symm_apply_apply]
    have z := g.onB q (by rwa [← f.form])
    have eq : switch e b r s τ q = clock e b r q := by simp [switch,z,clock,mix]
    rw [f.form,← eq,a.form]
  · intro x hx
    have old : clock e b r x = e := by simp [clock,stage,mix,hx]
    have new : switch e b r s τ x = e := by simp [switch,stage,mix,hx]
    have l := f.form x
    have n := a.form x
    rw [old,push_fixed h x p.edge.out] at l
    rw [new,push_fixed h x p.edge.out] at n
    rw [Homeomorph.trans_apply,F.symm_apply_eq.mpr l.symm,n]
  intro x
  obtain ⟨y,rfl⟩ := F.surjective x
  rw [Homeomorph.trans_apply,F.symm_apply_apply]
  exact g.bound p rs v nn f a y

end
end Tame.Flow

end
