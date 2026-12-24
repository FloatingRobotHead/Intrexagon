module

public import Intrexagon.SectionSign

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Section
open Set Filter Topology Chord
noncomputable section

def Clear (A H : ℝ → ℝ) (S : Set ℝ) :=
  ∀ i ∈ S, A i = 0 → (∀ᶠ v in 𝓝[S] i, H v = 0) → False

def StrictBound (A H : ℝ → ℝ) (S : Set ℝ) :=
  ∃ M : ℝ, ∀ i ∈ S, A i < M * H i

variable {A H : ℝ → ℝ} {S : Set ℝ} {i j u δ : ℝ}

theorem Clear.neg (h : Clear A H S) : Clear (-A) H S :=
  fun i m a => h i m (neg_eq_zero.mp a)

theorem ratio_le (hi : 0 < H i) (hj : H j < 0) (s : score A H δ i j < 0) :
    (A i + δ) / H i ≤ (A j + δ) / H j := by
  rw [div_le_iff₀ hi,div_mul_eq_mul_div,le_div_iff_of_neg hj]
  unfold score at s
  linarith only [s]

theorem Below.slope (h : Below A H S δ)
    (a : i ∈ S) (p : 0 < H i) (b : j ∈ S) (n : H j < 0) :
    ∃ M : ℝ, ∀ u ∈ S, H u ≠ 0 → A u + δ ≤ M * H u := by
  let G := {r | ∃ t ∈ S, 0 < H t ∧ (A t + δ) / H t = r}
  have upper {v} (m : v ∈ S) (nv : H v < 0) : (A v + δ) / H v ∈ upperBounds G := by
    rintro _ ⟨t,mt,pt,rfl⟩
    exact ratio_le pt nv (h t mt pt v m nv)
  have ub : BddAbove G := ⟨_,upper b n⟩
  have ne : G.Nonempty := ⟨_,i,a,p,rfl⟩
  refine ⟨sSup G,?_⟩
  intro t mt d
  rcases lt_or_gt_of_ne d with x|x
  · exact (le_div_iff_of_neg x).mp (csSup_le ne (upper mt x))
  exact (div_le_iff₀ x).mp (le_csSup ub ⟨t,mt,x,rfl⟩)

theorem Below.bound (h : Below A H S δ) (d : 0 < δ) (conn : IsPreconnected S)
    (ca : ContinuousOn A S) (ch : ContinuousOn H S) (r : Clear A H S)
    (a : i ∈ S) (p : 0 < H i) (b : j ∈ S) (n : H j < 0) :
    StrictBound A H S := by
  obtain ⟨M,q⟩ := h.slope a p b n
  let F := fun x => A x - M * H x
  have cf : ContinuousOn F S := ca.sub (continuousOn_const.mul ch)
  have left : F i < 0 := sub_neg.mpr ((lt_add_of_pos_right _ d).trans_le (q _ a p.ne'))
  refine ⟨M,fun t mt => ?_⟩
  by_contra bad
  have right : 0 ≤ F t := sub_nonneg.mpr (le_of_not_gt bad)
  obtain ⟨u,mu,e⟩ := conn.intermediate_value a mt cf (show (0:ℝ) ∈ Icc (F i) (F t) from
    ⟨left.le,right⟩)
  have flat : ∀ᶠ v in 𝓝[S] u, H v = 0 := by
    have lt : -δ < F u := by rw [e]; exact neg_neg_of_pos d
    filter_upwards [self_mem_nhdsWithin,(cf u mu).eventually (lt_mem_nhds lt)] with v s f
    by_contra x
    have qv := q v s x
    unfold F at f
    linarith only [qv,f]
  have hz : H u = 0 := flat.self_of_nhdsWithin mu
  exact r u mu (by simpa only [F,hz,mul_zero,sub_zero] using e) flat

theorem transverse (d : 0 < δ) (conn : IsPreconnected S)
    (ca : ContinuousOn A S) (ch : ContinuousOn H S) (r : Clear A H S)
    (a : i ∈ S) (p : 0 < H i) (b : j ∈ S) (n : H j < 0)
    (l : ¬ StrictBound A H S) (u : ¬ StrictBound (-A) H S) :
    ∃ i ∈ S, 0 < H i ∧ ∃ j ∈ S, H j < 0 ∧ 0 ≤ score A H δ i j ∧ 0 ≤ score (-A) H δ i j := by
  by_contra! bad
  have g : Gap A H S δ := by
    intro x mx px y my ny
    exact or_iff_not_imp_left.mpr fun f => bad x mx px y my ny (le_of_not_gt f)
  rcases g.common d conn ca ch a p b n with v|v
  · exact l (v.bound d conn ca ch r a p b n)
  exact u (v.bound d conn ca.neg ch r.neg a p b n)

end
end Tame.Section

end
