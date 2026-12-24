module

public import Intrexagon.Buffer

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Flow
open Set Metric Filter Topology Turn Function
noncomputable section

variable {X ι : Type*} [MetricSpace X]

structure Patches (X ι : Type*) [MetricSpace X] where
  D : ι → Set X
  n : ι → Z
  F : ι → Set (X × ℝ)
  unit : ∀ i, ‖n i‖ = 1
  disj : Pairwise (Disjoint on D)
  sep : ∀ i x, x ∈ D i → x ∉ closure ((⋃ j, D j) \ D i)
  free : ∀ i x, x ∈ D i → (x,0) ∉ closure (F i)

namespace Patches
variable (P : Patches X ι) {i : ι} {x y : X}

def amp (i : ι) (x : X) : ℝ :=
  min (buffer (pocket P.D i)ᶜ x) (buffer (P.F i) (x,0))

theorem nn (i : ι) (x : X) : 0 ≤ P.amp i x :=
  le_min (buffer_nn _ _) (buffer_nn _ _)

theorem one (i : ι) (x : X) : P.amp i x ≤ 1 :=
  (min_le_left _ _).trans (buffer_le _ _)

theorem positive (h : x ∈ P.D i) : 0 < P.amp i x := by
  have m := pocket_mem P.D h (P.sep _ _ h)
  have miss : x ∉ closure (pocket P.D i)ᶜ := by
    rw [(pocket_open P.D i).isClosed_compl.closure_eq]
    exact fun e => e m
  exact lt_min (buffer_pos miss) (buffer_pos (P.free _ _ h))

theorem lip (i : ι) (x y : X) : |P.amp i x - P.amp i y| ≤ dist x y := by
  refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le (buffer_lip _ _ _) ?_)
  simpa only [dist_prod_same_right] using buffer_lip (P.F i) (x,0) (y,0)

theorem avoids (i : ι) (x : X) {a : ℝ} (h : 0 ≤ a) (l : a < P.amp i x) :
    (x,a) ∉ P.F i := by
  intro m
  have q := buffer_mem m (x,0)
  rw [dist_prod_same_left,Real.dist_eq,zero_sub,abs_neg,abs_of_nonneg h] at q
  exact l.not_ge ((min_le_right _ _).trans q)

open Classical in
def vec (x : X) : Z :=
  if h : ∃ i, x ∈ pocket P.D i then P.amp h.choose x • P.n h.choose else 0

theorem inside (h : x ∈ pocket P.D i) : P.vec x = P.amp i x • P.n i := by
  unfold vec
  split
  · rename_i e
    rw [pocket_unique P.D P.disj e.choose_spec h]
  · rename_i e
    exact (e ⟨i,h⟩).elim

theorem cases_vec (x : X) : P.vec x = 0 ∨ ∃ i, x ∈ pocket P.D i ∧ P.vec x = P.amp i x • P.n i := by
  by_cases h : ∃ i, x ∈ pocket P.D i
  · obtain ⟨i,hi⟩ := h
    exact Or.inr ⟨i,hi,P.inside hi⟩
  exact Or.inl (by simp [vec,h])

theorem size (i : ι) (x : X) : ‖P.amp i x • P.n i‖ = P.amp i x := by
  rw [norm_smul,P.unit,Real.norm_eq_abs,abs_of_nonneg (P.nn _ _),mul_one]

theorem bound (x : X) : ‖P.vec x‖ ≤ 1 := by
  rcases P.cases_vec x with h|⟨i,_,e⟩
  · simp [h]
  rw [e,P.size]
  exact P.one _ _

theorem nonzero (h : x ∈ P.D i) : P.vec x ≠ 0 := by
  apply norm_pos_iff.mp
  rw [P.inside (pocket_mem P.D h (P.sep _ _ h)),P.size]
  exact P.positive h

theorem apart (h : ∀ i, x ∈ pocket P.D i → y ∉ pocket P.D i) : ‖P.vec x‖ ≤ dist x y := by
  rcases P.cases_vec x with z|⟨i,hi,e⟩
  · rw [z,norm_zero]; exact dist_nonneg
  rw [e,P.size]
  exact (min_le_left _ _).trans (buffer_mem (mem_compl (h _ hi)) x)

theorem vector_lip (x y : X) : dist (P.vec x) (P.vec y) ≤ 2 * dist x y := by
  by_cases a : ∃ i, x ∈ pocket P.D i ∧ y ∈ pocket P.D i
  · obtain ⟨i,hi,hj⟩ := a
    rw [P.inside hi,P.inside hj,dist_eq_norm,← sub_smul,norm_smul,P.unit,
      Real.norm_eq_abs,mul_one]
    exact (P.lip i x y).trans (by rw [two_mul]; exact le_add_of_nonneg_right dist_nonneg)
  push Not at a
  have u := P.apart a
  have v := P.apart (x := y) (y := x) (fun i hi hj => a i hj hi)
  rw [dist_comm y x] at v
  rw [two_mul]
  exact (dist_le_norm_add_norm _ _).trans (add_le_add u v)

theorem cont : Continuous P.vec := by
  apply LipschitzWith.continuous (K := 2)
  exact LipschitzWith.of_dist_le_mul fun x y => by simpa using P.vector_lip x y

end Patches
end
end Tame.Flow

end
