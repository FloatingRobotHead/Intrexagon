module

public import Intrexagon.AngularAxis

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Angle
open Set Filter Topology Placed Chord Support
noncomputable section

variable {p t a b d k x y z u w r s : ℝ} {F V : Set ℝ} {A B : Pt} {C : Set Pt}
open Graph
namespace Axis
variable {F G : Axis} {X Y : Pt}

def Agrees (F G : Axis) (C : Set Pt) (A : Pt) :=
  ∃ V ∈ 𝓝[C] A, ∀ X ∈ V, ∀ Y ∈ V, X ≠ Y → 0 < F.col (X-Y) * G.col (X-Y)

def Opposes (F G : Axis) (C : Set Pt) (A : Pt) :=
  ∃ V ∈ 𝓝[C] A, ∀ X ∈ V, ∀ Y ∈ V, X ≠ Y → F.col (X-Y) * G.col (X-Y) < 0

theorem distinct (a : F.round X = X) (b : F.round Y = Y) (n : X ≠ Y) :
    F.col X ≠ F.col Y :=
  fun e => n (a.symm.trans ((congrArg F.line e).trans b))

theorem Shows.direction (h : F.Shows C A) (k : G.Shows C A) :
    F.Agrees G C A ∨ F.Opposes G C A := by
  obtain ⟨l,r,⟨p,q⟩,s⟩ := mem_nhds_iff_exists_Ioo_subset.mp (h.along.eventually k.fix)
  have m : InjOn (G.col ∘ F.line) (Ioo l r) := by
    intro x e y f z
    have d := (s e).symm.trans ((congrArg G.line z).trans (s f))
    simpa only [F.on_line] using congrArg F.col d
  let V := {B | F.round B = B ∧ F.col B ∈ Ioo l r}
  have u : V ∈ 𝓝[C] A := inter_mem h.fix
    (mem_nhdsWithin_of_mem_nhds ((F.col_ct.tendsto A).eventually (Ioo_mem_nhds p q)))
  rcases (G.col_ct.comp h.ct).continuousOn.strictMonoOn_of_injOn_Ioo (p.trans q) m with a|a
  · refine Or.inl ⟨V,u,?_⟩
    intro X e Y f n
    rw [col_sub,col_sub]
    have le (X) (e : X ∈ V) (Y) (f : Y ∈ V) (d : F.col X < F.col Y) : G.col X < G.col Y := by
      have z : G.col (F.round X) < G.col (F.round Y) := a e.2 f.2 d
      rwa [e.1,f.1] at z
    rcases (distinct e.1 f.1 n).lt_or_gt with d|d
    · exact mul_pos_of_neg_of_neg (sub_neg.mpr d) (sub_neg.mpr (le X e Y f d))
    exact mul_pos (sub_pos.mpr d) (sub_pos.mpr (le Y f X e d))
  refine Or.inr ⟨V,u,?_⟩
  intro X e Y f n
  rw [col_sub,col_sub]
  have le (X) (e : X ∈ V) (Y) (f : Y ∈ V) (d : F.col X < F.col Y) : G.col Y < G.col X := by
    have z : G.col (F.round Y) < G.col (F.round X) := a e.2 f.2 d
    rwa [e.1,f.1] at z
  rcases (distinct e.1 f.1 n).lt_or_gt with d|d
  · exact mul_neg_of_neg_of_pos (sub_neg.mpr d) (sub_pos.mpr (le X e Y f d))
  exact mul_neg_of_pos_of_neg (sub_pos.mpr d) (sub_neg.mpr (le Y f X e d))

theorem align (e : F.round X = G.round X) (d : 0 < F.gap X * G.gap X)
    (Y : Pt) : 0 ≤ F.col Y * G.col Y := by
  have k := F.split X
  rw [e] at k
  have p := add_left_cancel (k.symm.trans (G.split X))
  have t : F.gap X * F.col Y = G.gap X * G.col Y := by
    simpa only [col,det_right_form,map_smul,smul_eq_mul] using congrArg (det Y) p
  apply nonneg_of_mul_nonneg_right _ d
  rw [mul_mul_mul_comm,t]
  exact mul_self_nonneg _

theorem between (F G : Axis) (X : Pt) (d : 0 < F.gap X * G.gap X) :
    0 ≤ F.col (F.round X-G.round X)*G.col (F.round X-G.round X) := by
  have a : F.col (F.round X-G.round X) = G.gap X * F.col G.axis := by
    rw [col_sub]
    have m := F.col_add (G.round X) G.axis (G.gap X)
    rw [← G.split X] at m
    rw [round,on_line,m,add_sub_cancel_left]
  have b : G.col (F.round X-G.round X) = F.gap X * F.col G.axis := by
    rw [col_sub]
    have m := G.col_add (F.round X) F.axis (F.gap X)
    rw [← F.split X] at m
    have n : G.col F.axis = - F.col G.axis := det_turn _ _
    rw [n,mul_neg] at m
    rw [show G.col (G.round X) = G.col X from G.on_line _,m,← sub_eq_add_neg,sub_sub_cancel]
  rw [a,b,mul_mul_mul_comm,mul_comm (G.gap X)]
  exact mul_nonneg d.le (mul_self_nonneg _)

theorem Shows.agree (h : F.Shows C A) (k : G.Shows C A)
    (same : ∃ᶠ X in 𝓝 A, 0 < F.gap X * G.gap X) :
    F.Agrees G C A := by
  rcases h.direction k with r|⟨V,u,no⟩
  · exact r
  obtain ⟨X,d,f,g⟩ := (same.and_eventually ((h.round.eventually (eventually_mem_set.mpr u)).and
    (k.round.eventually (eventually_mem_set.mpr u)))).exists
  have eq : F.round X = G.round X := by_contra fun n =>
    (no _ f _ g n).not_ge (between F G X d)
  have w := h.along.eventually (eventually_mem_set.mpr u)
  obtain ⟨x,m,n⟩ := ((w.filter_mono (nhdsWithin_le_nhds (s := Ioi (F.col A)))).and
    self_mem_nhdsWithin).exists
  have z : F.line x ≠ F.line (F.col A) := fun e => (show F.col A < x from n).ne
    (by simpa only [F.on_line] using congrArg F.col e.symm)
  exact ((no _ m _ w.self_of_nhds z).not_ge (align eq d _)).elim

end Axis
end
end Tame.Angle

end
