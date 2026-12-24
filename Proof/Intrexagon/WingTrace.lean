module

public import Intrexagon.ResidualRanks

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear
variable {p t a b c d i j k x y z L l r R : ℝ} {f g : ℝ → Strip} {Q D B W : Set ℝ} {δ : ℝ}
  {u v : Z}

variable {T X E U : Set Z} {w ρ : ℝ}

theorem middle_away (m : i ∈ Icc l r) (n : i ∉ ({l,r} : Set ℝ)) : i ∈ Ioo l r :=
  ⟨m.1.lt_of_ne (fun e => n (.inl e.symm)),m.2.lt_of_ne (fun e => n (.inr e))⟩

theorem wing_away (m : i ∈ Icc L l ∪ Icc r R) (n : i ∉ ({l,r} : Set ℝ)) : i ∈ wings L l r R :=
  m.imp (fun v => ⟨v.1,v.2.lt_of_ne (fun e => n (.inl e))⟩)
    (fun v => ⟨v.1.lt_of_ne (fun e => n (.inr e.symm)),v.2⟩)

theorem PairFrame.trace_core (h : PairFrame g L l r R) (s : SingleJoint g L l r R b)
    (inc : Q ⊆ Icc L R) (edge : ∀ i ∈ closure Q, i ∉ ({l,r} : Set ℝ) → i ∈ Q)
    (cl : IsClosed B) (out : (g b).1 ∉ B) :
    ∃ D, IsCompact D ∧ D ⊆ {i ∈ Q | (g i).1 ∈ B} ∧
      ∀ᶠ v in 𝓝 (g b).2, v ∈ Tip.shadow g {i ∈ Q | (g i).1 ∈ B} → v ∈ Tip.shadow g D := by
  let S := closure Q ∩ (fun i => (g i).1) ⁻¹' B
  have sub := closure_minimal inc isClosed_Icc
  have c := h.cont.mono sub
  have k : IsCompact S := isCompact_Icc.of_isClosed_subset
    (c.fst.preimage_isClosed_of_isClosed isClosed_closure cl) (inter_subset_left.trans sub)
  have fin : (Tip.shadow g (S ∩ {l,r})).Finite :=
    ((finite_singleton r |>.insert l).subset inter_subset_right).image _
  have ex : (g b).2 ∉ Tip.shadow g (S ∩ {l,r}) := by
    rintro ⟨j,⟨m,n⟩,e⟩
    exact out (s.only _ n e ▸ m.2)
  obtain ⟨ρ,p,y⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (fin.isClosed.isOpen_compl.mem_nhds ex)
  let D := S ∩ (fun i => (g i).2) ⁻¹' closedBall (g b).2 ρ
  refine ⟨D,k.of_isClosed_subset
    ((c.snd.mono inter_subset_left).preimage_isClosed_of_isClosed k.isClosed isClosed_closedBall)
    inter_subset_left,fun i m => ⟨edge _ m.1.1 (fun n => y m.2 ⟨i,⟨m.1,n⟩,rfl⟩),m.1.2⟩,?_⟩
  filter_upwards [closedBall_mem_nhds (g b).2 p] with v a
  rintro ⟨j,m,rfl⟩
  exact ⟨j,⟨⟨subset_closure m.1,m.2⟩,a⟩,rfl⟩

theorem PairFrame.lower_core (h : PairFrame g L l r R) (s : SingleJoint g L l r R b)
    (l0 : z < (g b).1) :
    ∃ D, IsCompact D ∧ D ⊆ {i ∈ wings L l r R | (g i).1 ≤ z} ∧
      ∀ᶠ v in 𝓝 (g b).2, v ∈ Tip.shadow g {i ∈ wings L l r R | (g i).1 ≤ z} → v ∈ Tip.shadow g D :=
  h.trace_core s h.pieces.last (fun _ m => wing_away (closed_wings m)) isClosed_Iic l0.not_ge

end
end Tame.Level

end
