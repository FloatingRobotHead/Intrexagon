module

public import Intrexagon.ArcRays
public import Intrexagon.OrderedHeights
public import Mathlib.Topology.Maps.Proper.Basic

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Flow
open Set Filter Topology Turn Metric PL
noncomputable section

def upward (C : Set Z) : Set Z := {p | ∃ q ∈ C, q.1 ≤ p.1 ∧ q.2 = p.2}

def depth (C : Set Z) (p : Z) := Real.exp (-p.1) * infDist p (upward C)

variable {C : Set Z} {p q : Z}

theorem upwards_closed (c : IsCompact C) : IsClosed (upward C) := by
  let : CompactSpace C := isCompact_iff_compactSpace.mp c
  let A : Set (Z × C) := {x | x.2.val.1 ≤ x.1.1} ∩ {x | x.2.val.2 = x.1.2}
  have a : IsClosed A := (isClosed_le (by fun_prop) (by fun_prop)).inter
    (isClosed_eq (by fun_prop) (by fun_prop))
  have e : upward C = Prod.fst '' A := by
    ext x
    constructor
    · rintro ⟨y,m,h,k⟩
      exact ⟨(x,⟨y,m⟩),⟨h,k⟩,rfl⟩
    rintro ⟨⟨x,⟨y,m⟩⟩,⟨h,k⟩,rfl⟩
    exact ⟨y,m,h,k⟩
  rw [e]
  exact isClosedMap_fst_of_compactSpace _ a

theorem upwards_ne (c : C.Nonempty) : (upward C).Nonempty := by
  obtain ⟨q,h⟩ := c
  exact ⟨q,q,h,le_rfl,rfl⟩

theorem depth_cont (C : Set Z) : Continuous (depth C) :=
  (Real.continuous_exp.comp continuous_fst.neg).mul (continuous_infDist_pt _)

theorem depth_nn (C : Set Z) (p : Z) : 0 ≤ depth C p :=
  mul_nonneg (Real.exp_pos _).le infDist_nonneg

theorem depth_zero (h : p ∈ C) : depth C p = 0 := by
  have m : p ∈ upward C := ⟨p,h,le_rfl,rfl⟩
  rw [depth,infDist_zero_of_mem m,mul_zero]

theorem depth_pos (c : IsCompact C) (n : C.Nonempty) :
    0 < depth C p ↔ p ∉ upward C := by
  rw [depth,mul_pos_iff_of_pos_left (Real.exp_pos _)]
  exact ((upwards_closed c).notMem_iff_infDist_pos (upwards_ne n)).symm

theorem higher_dist (n : C.Nonempty) (x : p.2 = q.2) (z : p.1 ≤ q.1) :
    infDist q (upward C) ≤ infDist p (upward C) := by
  let a : Z := (q.1 - p.1,0)
  have e : p + a = q := Prod.ext (add_sub_cancel _ _) (by simpa [a] using x)
  apply (le_infDist (upwards_ne n)).mpr
  rintro w ⟨v,m,l,u⟩
  have wa : w + a ∈ upward C :=
    ⟨v,m,l.trans (le_add_of_nonneg_right (sub_nonneg.mpr z)),by simpa [a] using u⟩
  exact (infDist_le_dist_of_mem wa).trans_eq
    (show dist q (w+a) = dist p w by rw [← e,dist_add_right])

theorem depth_strict (n : C.Nonempty) (x : p.2 = q.2) (z : p.1 < q.1)
    (pos : 0 < depth C q) : depth C q < depth C p := by
  have pq := (mul_pos_iff_of_pos_left (Real.exp_pos (-q.1))).mp pos
  exact (mul_lt_mul_of_pos_right (Real.exp_lt_exp.mpr (neg_lt_neg z)) pq).trans_le
    (mul_le_mul_of_nonneg_left (higher_dist n x z.le) (Real.exp_pos _).le)

theorem prescribe_y {k : ℝ → Strip} {I : Set ℝ} {g : ℝ → ℝ}
    (c : IsCompact I) (ne : I.Nonempty) (ck : ContinuousOn k I) (cg : ContinuousOn g I)
    (ord : ∀ i ∈ I, ∀ j ∈ I, (k i).1 = (k j).1 → (k i).2.1 = (k j).2.1 →
      ((k i).2.2 ≤ (k j).2.2 ↔ g i ≤ g j)) :
    ∃ F : Strip ≃ₜ Strip, Made F ∧ ∀ i ∈ I, F (k i) = ((k i).1,(k i).2.1,g i) := by
  let : CompactSpace I := isCompact_iff_compactSpace.mp c
  let : Nonempty I := ne.to_subtype
  have d : Vertical.Data (fun i : I => ((k i).1,(k i).2.1)) (fun i => (k i).2.2)
      (fun i => g i) := by
    have a : Continuous (fun i : I => k i) := continuousOn_iff_continuous_domRestrict.mp ck
    exact ⟨a.fst.prodMk a.snd.fst,a.snd.snd,continuousOn_iff_continuous_domRestrict.mp cg,
      fun i j h => ord i i.property j j.property (Prod.mk.inj h).1 (Prod.mk.inj h).2⟩
  obtain ⟨G,ag,_,on⟩ := d.approximate
  let T := Stack.roll.toHomeomorph
  have at' : Made T := (PL.linear Stack.roll).made
  refine ⟨(T.symm.trans G).trans T,(at'.symm.trans ag).trans at',?_⟩
  intro i hi
  exact congrArg T (on ⟨i,hi⟩)

end
end Tame.Flow

end
