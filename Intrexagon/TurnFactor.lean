module

public import Intrexagon.TurnFloor

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Turn
open Set Function Topology Filter WeakSakuma WeakSakuma.Radial
noncomputable section
open scoped Classical

variable {S : Set Domain} {p q y : Strip}

def cross (p q y : Strip) : Z := p.2 + phase p q y • (q.2 - p.2)

def base (p q y : Strip) : ℂ := factor (cross p q y) y.2

def contribution (p q y : Strip) : ℂ := base p q y ^ (pitch p y - pitch q y)

theorem contribution_periodic (p q y : Strip) (m : ℤ) :
    contribution p q (y.1+m,y.2) = contribution p q y := by
  simp only [contribution,base,cross,phase,pitch,add_sub_right_comm y.1 (m:ℝ),
    modOne_add,modOne_integer,add_zero,Int.floor_add_intCast,add_sub_add_right_eq_sub]

structure Link (S : Set Domain) (p q : Strip) : Prop where
  short : |q.1-p.1| < 1/2
  sep : q.1 ≠ p.1
  clear : ∀ u ∈ Icc (0:ℝ) 1, p + u • (q-p) ∈ safe S

namespace Link
variable (h : Link S p q)
include h

theorem local_base (s : S ⊆ Tube) (hy : wrap y ∈ S) (m : sweeps p q y) :
    ContinuousAt (base p q) y ∧ base p q y ≠ 0 := by
  obtain ⟨u,hu,eu⟩ := m
  obtain ⟨e,c⟩ := phase_local h.short h.sep hu eu
  have a : cross p q y = (p + u • (q-p)).2 := by rw [cross,e]; rfl
  have low : ‖cross p q y‖ < 1 := a.symm ▸ (h.clear u hu).1
  have away : y.2 ≠ cross p q y := by
    intro k
    have eq : wrap (p + u • (q-p)) = wrap y := Prod.ext eu (a.symm.trans k.symm)
    exact (h.clear u hu).2 (eq.symm ▸ hy)
  have c' : ContinuousAt (cross p q) y := continuousAt_const.add (c.smul continuousAt_const)
  exact ⟨factor_cont c' continuousAt_snd low,factor_ne low (s hy) away⟩

theorem source : base p q y ^ hit p y = jump p y := by
  unfold hit jump
  split
  next ep =>
    have a := (phase_local (y := y) h.short h.sep
      (show (0:ℝ) ∈ Icc 0 1 from ⟨le_rfl,zero_le_one⟩) (by simpa using ep)).1
    simp [base,cross,a]
  simp

theorem target : base p q y ^ hit q y = jump q y := by
  unfold hit jump
  split
  next eq =>
    have a := (phase_local (y := y) h.short h.sep
      (show (1:ℝ) ∈ Icc 0 1 from ⟨zero_le_one,le_rfl⟩) (by simpa using eq)).1
    simp [base,cross,a]
  simp

theorem left (s : S ⊆ Tube) (hy : wrap y ∈ S) :
    Tendsto (contribution p q) (fromLeft y)
      (𝓝 (contribution p q y * jump q y / jump p y)) := by
  have e := (pitch_left p y).and (pitch_left q y)
  by_cases m : sweeps p q y
  · obtain ⟨c,ne⟩ := h.local_base s hy m
    let n := pitch p y - pitch q y + hit q y - hit p y
    have a := (c.zpow₀ n (Or.inl ne)).tendsto
    have b : base p q y ^ n = contribution p q y * jump q y / jump p y := by
      rw [contribution,← h.source,← h.target]
      unfold n
      rw [zpow_sub₀ ne,zpow_add₀ ne]
    rw [← b]
    apply (tendsto_nhdsWithin_of_tendsto_nhds a).congr'
    filter_upwards [e] with v ev
    rw [contribution,ev.1,ev.2]
    exact congrArg (fun j : ℤ => base p q v ^ j) (by unfold n; ring)
  · have np : modOne p.1 ≠ modOne y.1 := fun e => m (.start e)
    have nq : modOne q.1 ≠ modOne y.1 := fun e => m (.finish e)
    have same : pitch p y = pitch q y := by_contra fun n => m (.of_ne n)
    rw [jump,jump,ite_eq_right np,ite_eq_right nq,contribution,same,sub_self,zpow_zero,mul_one,div_one]
    apply tendsto_const_nhds.congr'
    filter_upwards [e] with v ev
    simp [contribution,ev.1,ev.2,hit,np,nq,same]

theorem linked (s : S ⊆ Tube) : Linked S p q := by
  have a : p ∈ safe S := by simpa using h.clear 0 ⟨le_rfl,zero_le_one⟩
  have b : q ∈ safe S := by simpa using h.clear 1 ⟨zero_le_one,le_rfl⟩
  refine ⟨contribution p q,a,b,contribution_periodic _ _,?_,?_,?_,fun y => h.left s⟩
  · intro y hy
    by_cases e : pitch p y = pitch q y
    · simp [contribution,e]
    exact zpow_ne_zero _ (h.local_base s hy (.of_ne e)).2
  · intro y _ edge
    simp only [contribution,base,factor_edge edge]
  · intro y hy
    have e := (pitch_right p y).and (pitch_right q y)
    by_cases same : pitch p y = pitch q y
    · rw [contribution,same,sub_self,zpow_zero]
      apply tendsto_const_nhds.congr'
      filter_upwards [e] with v ev
      simp [contribution,ev.1,ev.2,same]
    · obtain ⟨c,ne⟩ := h.local_base s hy (.of_ne same)
      have z := (c.zpow₀ (pitch p y - pitch q y) (Or.inl ne)).tendsto
      apply (tendsto_nhdsWithin_of_tendsto_nhds z).congr'
      filter_upwards [e] with v ev
      simp only [contribution,ev.1,ev.2]

end Link
end
end Tame.Turn

end
