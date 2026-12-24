module

public import RayEscapes
public import Winding

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Turn
open Set Function Topology Filter WeakSakuma WeakSakuma.Radial
noncomputable section
open scoped Classical

abbrev Z := ℝ × ℝ
abbrev Strip := ℝ × Z

def wrap : Strip → Domain := Prod.map modOne id

theorem wrap_cont : Continuous wrap := modOne_cont.prodMap continuous_id

theorem wrap_open : IsOpenMap wrap :=
  (show IsOpenMap modOne from
    (AddCircle.isCoveringMap_coe (1:ℝ)).isOpenMap).prodMap (show IsOpenMap (id : Z → Z) from fun s hs => by simpa using hs)

theorem wrap_onto : Surjective wrap := by
  rintro ⟨x,z⟩
  obtain ⟨y,e⟩ := QuotientAddGroup.mk_surjective x
  exact ⟨(y,z),Prod.ext e rfl⟩

def project : Z ≃L[ℝ] ℂ := Complex.equivRealProdCLM.symm

def factor (b z : Z) : ℂ :=
  project (z - ((1 - ‖z‖) / (1 - ‖b‖)) • b)

theorem factor_ne {b z : Z} (hb : ‖b‖ < 1) (hz : ‖z‖ ≤ 1) (diff : z ≠ b) :
    factor b z ≠ 0 := by
  intro h
  have e : z = ((1 - ‖z‖) / (1 - ‖b‖)) • b :=
    sub_eq_zero.mp (project.map_eq_zero_iff.mp h)
  have c := congrArg norm e
  rw [norm_smul,Real.norm_of_nonneg (div_nonneg (by linarith) (by linarith)),
    div_mul_eq_mul_div] at c
  have a := (eq_div_iff (show 1 - ‖b‖ ≠ 0 by linarith)).mp c
  have eq : ‖z‖ = ‖b‖ := by nlinarith
  rw [eq,div_self (show 1 - ‖b‖ ≠ 0 by linarith),one_smul] at e
  exact diff e

theorem factor_edge {b z : Z} (hz : ‖z‖ = 1) : factor b z = project z := by
  simp [factor,hz]

theorem factor_cont {X : Type*} [TopologicalSpace X] {b z : X → Z} {x : X}
    (cb : ContinuousAt b x) (cz : ContinuousAt z x) (hb : ‖b x‖ < 1) :
    ContinuousAt (fun y => factor (b y) (z y)) x :=
  project.continuous.continuousAt.comp
    (cz.sub (((continuousAt_const.sub cz.norm).div
      (continuousAt_const.sub cb.norm) (sub_ne_zero.mpr hb.ne')).smul cb))

def safe (S : Set Domain) : Set Strip :=
  {p | ‖p.2‖ < 1 ∧ wrap p ∉ S}

theorem safe_open {S : Set Domain} (hS : IsClosed S) : IsOpen (safe S) :=
  (isOpen_lt continuous_snd.norm continuous_const).inter (hS.preimage wrap_cont).isOpen_compl

def pitch (p y : Strip) : ℤ := ⌊y.1 - p.1⌋

def jump (p y : Strip) : ℂ :=
  if modOne p.1 = modOne y.1 then factor p.2 y.2 else 1

variable {S : Set Domain} {p q r y : Strip}

theorem jump_ne (s : S ⊆ Tube) (hp : p ∈ safe S) (hy : wrap y ∈ S) :
    jump p y ≠ 0 := by
  unfold jump
  split
  next eq =>
    apply factor_ne hp.1 (s hy)
    intro e
    exact hp.2 ((show wrap p = wrap y from Prod.ext eq e.symm).symm ▸ hy)
  exact one_ne_zero

def fromRight (y : Strip) := 𝓝[{v : Strip | y.1 ≤ v.1}] y
def fromLeft (y : Strip) := 𝓝[{v : Strip | v.1 < y.1}] y

structure Leg (S : Set Domain) (p q : Strip) (f : Strip → ℂ) : Prop where
  start : p ∈ safe S
  finish : q ∈ safe S
  periodic : ∀ (y : Strip) (m : ℤ), f (y.1 + m, y.2) = f y
  nonzero : ∀ y, wrap y ∈ S → f y ≠ 0
  edge : ∀ y, wrap y ∈ S → ‖y.2‖ = 1 → f y = project y.2 ^ (pitch p y - pitch q y)
  right : ∀ y, wrap y ∈ S → Tendsto f (fromRight y) (𝓝 (f y))
  left : ∀ y, wrap y ∈ S → Tendsto f (fromLeft y) (𝓝 (f y * jump q y / jump p y))

def Linked (S : Set Domain) (p q : Strip) := ∃ f, Leg S p q f

theorem Linked.join (s : S ⊆ Tube) (a : Linked S p q) (b : Linked S q r) :
    Linked S p r := by
  obtain ⟨f,h⟩ := a
  obtain ⟨g,k⟩ := b
  refine ⟨fun y => f y * g y,h.start,k.finish,?_,?_,?_,?_,?_⟩
  · intro y m
    rw [h.periodic,k.periodic]
  · intro y hy
    exact mul_ne_zero (h.nonzero y hy) (k.nonzero y hy)
  · intro y hy e
    have ne : project y.2 ≠ 0 := project.map_ne_zero_iff.mpr (norm_pos_iff.mp (by linarith))
    rw [h.edge y hy e,k.edge y hy e,← zpow_add₀ ne,sub_add_sub_cancel]
  · intro y hy
    exact (h.right y hy).mul (k.right y hy)
  · intro y hy
    have c := (h.left y hy).mul (k.left y hy)
    have nz := jump_ne s h.finish hy
    have np := jump_ne s h.start hy
    rw [show f y * g y * jump r y / jump p y =
        f y * jump q y / jump p y * (g y * jump r y / jump q y) by field_simp]
    exact c

theorem Linked.refl (s : S ⊆ Tube) (hp : p ∈ safe S) : Linked S p p := by
  refine ⟨fun _ => 1,hp,hp,fun _ _ => rfl,fun _ _ => one_ne_zero,?_,?_,?_⟩
  · intro y _ _
    simp
  · exact fun _ _ => tendsto_const_nhds
  · intro y hy
    rw [one_mul,div_self (jump_ne s hp hy)]
    exact tendsto_const_nhds

theorem Leg.closed_continuous {f : Strip → ℂ} (h : Leg S p q f)
    (s : S ⊆ Tube) (loop : wrap p = wrap q) (hy : wrap y ∈ S) : ContinuousAt f y := by
  have eq : jump q y = jump p y := by
    have m : modOne q.1 = modOne p.1 := congrArg Prod.fst loop.symm
    have n : q.2 = p.2 := congrArg (fun a : Domain => a.2) loop.symm
    rw [jump,jump,m,n]
  have a := h.left y hy
  rw [eq,mul_div_cancel_right₀ _ (jump_ne s h.start hy)] at a
  have l : ContinuousWithinAt f {v : Strip | v.1 < y.1} y := a
  have r : ContinuousWithinAt f {v : Strip | y.1 ≤ v.1} y := h.right y hy
  exact (l.union r).continuousAt (mem_of_superset univ_mem (fun v _ => lt_or_ge v.1 y.1))

end
end Tame.Turn

end
