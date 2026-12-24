module

public import Intrexagon.DoubleRoof
public import Intrexagon.ChartCriterion

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Stack
open Set Turn Metric
noncomputable section

def Compared (k : ℝ → Strip) (I J : Set ℝ) := Before k I J ∨ Before k J I

structure Four (k : ℝ → Strip) (L a t b R : ℝ) : Prop where
  at' : a < t
  tb : t < b
  zero : k t = 0
  left : ∀ i ∈ Ico L t, ‖k i‖ ≤ 1 → (k i).1 < 0
  right : ∀ i ∈ Ioc t R, ‖k i‖ ≤ 1 → 0 < (k i).1
  lc : Compared k (Icc L a) (Icc a t)
  rc : Compared k (Icc t b) (Icc b R)

variable {k : ℝ → Strip} {I J : Set ℝ} {L a t b R : ℝ}

theorem Compared.under (v : Compared k I J) :
    Under (Chunk k I) (Chunk k J) ∨ Under (Chunk k J) (Chunk k I) :=
  v.imp Before.under Before.under

theorem Under.reflect {S T : Set Strip} (v : Under S T) :
    Under (Stack.reflect '' T) (Stack.reflect '' S) := by
  rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩ e
  exact neg_le_neg (v _ hq _ hp e.symm)

theorem Four.left_order (v : Four k L a t b R) (w : Window k L a b R)
    (c : Continuous k) : HalfOrder (Chunk k (Icc a t)) (Chunk k (Icc L a)) := by
  have neg (p : Strip) (hp : p ∈ Chunk k (Icc a t)) : p.1 < 0 ∨ p = 0 := by
    obtain ⟨⟨i,hi,rfl⟩,sm⟩ := Chunk.mem.mp hp
    rcases hi.2.eq_or_lt with e|e
    · exact Or.inr (e ▸ v.zero)
    exact Or.inl (v.left i ⟨w.la.le.trans hi.1,e⟩ sm)
  refine ⟨Chunk.compact c isCompact_Icc,Chunk.compact c isCompact_Icc,?_,?_,?_,?_,?_,
    v.lc.under.symm⟩
  · exact Chunk.mem.mpr ⟨⟨t,⟨v.at'.le,le_rfl⟩,v.zero⟩,by simp⟩
  · rintro _ ⟨⟨i,hi,rfl⟩,_⟩
    exact w.inner _ ⟨hi.1,hi.2.trans v.tb.le⟩
  · intro p hp
    rcases neg p hp with e|e
    · exact e.le
    rw [e]
    exact le_rfl
  · intro p hp hz
    rw [(neg p hp).resolve_left (fun e => e.ne hz)]
    rfl
  intro p hp
  refine ⟨(abs_lt.mp (w.bound (subset_union_left.trans w.ends_inside) _ hp)).1,?_⟩
  obtain ⟨⟨i,hi,rfl⟩,sm⟩ := Chunk.mem.mp hp
  exact v.left _ ⟨hi.1,hi.2.trans_lt v.at'⟩ sm

theorem Four.right_order (v : Four k L a t b R) (w : Window k L a b R)
    (c : Continuous k) :
    HalfOrder (reflect '' Chunk k (Icc t b)) (reflect '' Chunk k (Icc b R)) := by
  have cr : Continuous reflect := continuous_fst.neg.prodMk continuous_snd
  have pos (p : Strip) (hp : p ∈ Chunk k (Icc t b)) : 0 < p.1 ∨ p = 0 := by
    obtain ⟨⟨i,hi,rfl⟩,sm⟩ := Chunk.mem.mp hp
    rcases hi.1.eq_or_lt with e|e
    · exact Or.inr (e ▸ v.zero)
    exact Or.inl (v.right i ⟨e,hi.2.trans w.br.le⟩ sm)
  refine ⟨(Chunk.compact c isCompact_Icc).image cr,(Chunk.compact c isCompact_Icc).image cr,
    ?_,?_,?_,?_,?_,(v.rc.under.imp Under.reflect Under.reflect).symm⟩
  · exact ⟨0,Chunk.mem.mpr ⟨⟨t,⟨le_rfl,v.tb.le⟩,v.zero⟩,by simp⟩,by simp [reflect]⟩
  · rintro _ ⟨_,⟨⟨i,hi,rfl⟩,_⟩,rfl⟩
    rw [reflect_norm]
    exact w.inner _ ⟨v.at'.le.trans hi.1,hi.2⟩
  · rintro _ ⟨p,hp,rfl⟩
    apply neg_nonpos.mpr
    rcases pos p hp with e|e
    · exact e.le
    rw [e]
    exact le_rfl
  · rintro _ ⟨p,hp,rfl⟩ hz
    have z : p.1 = 0 := neg_eq_zero.mp hz
    rw [(pos p hp).resolve_left (fun e => e.ne z.symm)]
    rfl
  rintro _ ⟨p,hp,rfl⟩
  refine ⟨neg_lt_neg (abs_lt.mp (w.bound (subset_union_right.trans w.ends_inside) _ hp)).2,?_⟩
  obtain ⟨⟨i,hi,rfl⟩,sm⟩ := Chunk.mem.mp hp
  exact neg_lt_zero.mpr (v.right _ ⟨v.tb.trans_le hi.1,hi.2⟩ sm)

theorem Four.enclosure (v : Four k L a t b R) (w : Window k L a b R)
    (c : Continuous k) : ∃ H : Strip ≃ₜ Strip, PL.Made H ∧
      Encloses (Chunk k (Icc L a)) (Chunk k (Icc a b)) (Chunk k (Icc b R)) H := by
  have e : Chunk k (Icc a t) ∪ Chunk k (Icc t b) = Chunk k (Icc a b) := by
    unfold Chunk
    rw [← union_inter_distrib_right,← image_union,Icc_union_Icc_eq_Icc v.at'.le v.tb.le]
  rw [← e]
  exact joined (v.left_order w c) (v.right_order w c)

end
end Tame.Stack

end
