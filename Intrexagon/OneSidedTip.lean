module

public import Intrexagon.LocalSite

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Tip
open Set Filter Topology Metric Level Flow Turn Stack
noncomputable section

def Rises (f : ℝ → Strip) (P : Set ℝ) (b : ℝ) :=
  ∃ i ∈ P, (f i).2 = (f b).2 ∧ (f b).1 < (f i).1

def UpperRepair : Prop :=
  ∀ {f A b C P Q F}, Site f A b C P Q F → WholeBefore f P Q →
    Rises f P b → LocalMotion f b P Q F

variable {A b C e i j l r z δ : ℝ} {P Q : Set ℝ} {f : ℝ → Strip} {F : Set Strip}
  {M : Strip ≃ₜ Strip}

theorem sides (d : SplitAt A b C P Q) (hb : b ∈ Ioo A C) :
    (insert b P = Icc A b ∧ insert b Q = Icc b C) ∨
    (insert b P = Icc b C ∧ insert b Q = Icc A b) := by
  rcases d with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Or.inl ⟨insert_right_Ico hb.1.le,insert_left_Ioc hb.2.le⟩
  exact Or.inr ⟨insert_left_Ioc hb.2.le,insert_right_Ico hb.1.le⟩

theorem site (h : HalfFrame f A b C e P Q F) : Site f A b C P Q F := by
  have d : Disjoint P Q := by
    have z : Disjoint (Ico A b) (Ioc b C) :=
      disjoint_left.mpr fun _ l r => l.2.not_ge r.1.le
    exact h.div.elim (fun s => s.1.symm ▸ s.2.symm ▸ z) (fun s => s.1.symm ▸ s.2.symm ▸ z.symm)
  have hb := Ioo_subset_Icc_self h.cut
  refine ⟨h.cut,h.tk,h.thin,h.closed,h.slab,h.avoid,h.room,?_,?_,d,?_⟩
  · rcases sides h.div h.cut with ⟨a,c⟩|⟨a,c⟩ <;> rw [a,c] <;> exact ⟨isCompact_Icc,isCompact_Icc⟩
  · rcases sides h.div h.cut with ⟨a,c⟩|⟨a,c⟩ <;> rw [a,c]
    · exact ⟨endpoint_windows h.cut.1 (.inr rfl),endpoint_windows h.cut.2 (.inl rfl)⟩
    exact ⟨endpoint_windows h.cut.2 (.inl rfl),endpoint_windows h.cut.1 (.inr rfl)⟩
  intro i m _
  rcases sides h.div h.cut with ⟨a,c⟩|⟨a,c⟩
  · rwa [a,c,Icc_union_Icc_eq_Icc hb.1 hb.2]
  rwa [a,c,union_comm,Icc_union_Icc_eq_Icc hb.1 hb.2]

theorem close_id (o : WholeBefore f P Q)
    (l : ¬ Rises f P b) (r : ¬ Rises (-f) Q b) : LocalMotion f b P Q F := by
  intro δ pos
  refine ⟨Homeomorph.refl _,(PL.linear (ContinuousLinearEquiv.refl ℝ Strip)).made,
    fun _ => (dist_self _).trans_lt pos,fun _ _ => rfl,fun _ _ => rfl,?_⟩
  rintro i (rfl|mi) j (rfl|mj) eq
  · exact le_rfl
  · exact le_of_not_gt fun z => r ⟨_,mj,congrArg Neg.neg eq.symm,neg_lt_neg z⟩
  · exact le_of_not_gt fun z => l ⟨_,mi,eq,z⟩
  exact o _ mi _ mj eq

def turn : Strip ≃ₜ Strip := (ContinuousLinearEquiv.neg ℝ (M := Strip)).toHomeomorph

theorem reflected (h : Site f A b C P Q F) :
    Site (-f) A b C Q P (turn ⁻¹' F) := by
  have z := h.tk.mapped turn
  have n (i) : turn ((-f) i) = f i := neg_neg _
  refine ⟨h.cut,⟨z.comp,z.cont,z.inj,z.last,z.first⟩,?_,h.closed.preimage turn.continuous,?_,
    fun w => h.avoid (n b ▸ (show turn ((-f) b) ∈ F from w)),⟨?_,?_⟩,h.compact.symm,
    ⟨h.windows.2.neg,h.windows.1.neg⟩,h.dis.symm,fun i m e => ?_⟩
  · intro v i mi j mj ij ei ej
    obtain ⟨w,mw,a⟩ := h.thin (-v) _ mi _ mj ij
      (by rw [← ei]; exact (neg_neg _).symm) (by rw [← ej]; exact (neg_neg _).symm)
    exact ⟨w,mw,fun t => a (by rw [← t]; exact (neg_neg _).symm)⟩
  · intro x y mx my z a c
    exact h.slab (-y) (-x) my mx (-z) (neg_le_neg c) (neg_le_neg a)
  · intro i mi g eq
    rw [mem_preimage,n] at g
    exact neg_le_neg (h.room.2 _ mi g (neg_injective eq))
  · intro i mi g eq
    rw [mem_preimage,n] at g
    exact neg_le_neg (h.room.1 _ mi g (neg_injective eq))
  exact (h.cover i m (neg_injective e)).symm

theorem reverse_order (o : WholeBefore f P Q) : WholeBefore (-f) Q P :=
  fun i mi j mj eq => neg_le_neg (o _ mj _ mi (neg_injective eq.symm))

theorem unturn (h : LocalMotion (-f) b Q P (turn ⁻¹' F)) : LocalMotion f b P Q F := by
  intro δ pos
  obtain ⟨M,a,s,g,y,z⟩ := h δ pos
  have r : PL.Made turn := (PL.linear (ContinuousLinearEquiv.neg ℝ (M := Strip))).made
  refine ⟨(turn.trans M).trans turn,(r.trans a).trans r,?_,?_,?_,reverse_order z⟩
  · intro x
    change dist (-M (-x)) x < δ
    rw [← dist_neg_neg,neg_neg]
    exact s _
  · intro x m
    have w : M (-x) = -x := g (show -x ∈ turn ⁻¹' F from by change - -x ∈ F; rwa [neg_neg])
    change -M (-x) = x
    rw [w,neg_neg]
  intro x m
  have w := y (-x) (by change δ ≤ dist (-x.2) (-(f b).2); rwa [dist_neg_neg])
  change -M (-x) = x
  rw [w,neg_neg]

theorem local_reduce (w : UpperRepair) (h : Site f A b C P Q F)
    (o : WholeBefore f P Q) : LocalMotion f b P Q F := by
  by_cases p : Rises f P b
  · exact w h o p
  by_cases q : Rises (-f) Q b
  · exact unturn (w (reflected h) (reverse_order o) q)
  exact close_id o p q

theorem reduce (w : UpperRepair) : TipRepair := by
  intro f A b C e P Q F h o δ pos
  obtain ⟨M,a,s,g,_,z⟩ := local_reduce w (site h) o δ pos
  exact ⟨M,a,s,g,z⟩

end
end Tame.Tip

end
