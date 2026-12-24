module

public import Intrexagon.SubdivisionChain

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Subdivision
open Set Function Topology Filter Metric WeakSakuma View Banks
open Double (Sphere)
open scoped OnePoint
noncomputable section
variable {K : Knot} {H : Space ≃ₜ R3} {S W : Set Space} {a b u v t l r : ℝ}
  {I O A L P : Set Sphere} {M : Set R3} {d e g : Plane → R3}
open Tame.Cut
open Poly
variable {h k i j : Plane → R3} {x y : R3} {ε δ : ℝ}
attribute [local instance] Double.metric

def Tiny (ε : ℝ) (A : Set Sphere) := ∀ x ∈ A, ∀ y ∈ A, dist x y < ε

def Short (K : Knot) (a b ε : ℝ) : Prop :=
  ∃ (x : Space) (r t : ℝ), 0 < r ∧ b < t ∧ t < a+1 ∧
    K.curve t ∉ ball x r ∧ K.curve '' Icc a b ⊆ ball x r ∧ Tiny ε (capAt x r)

theorem short_range (K : Knot) (l r : ℝ) (p : 0 < ε) :
    ∃ δ > 0, ∀ a b, l ≤ a → a < b → b ≤ r → b-a < δ → Short K a b ε := by
  have n (x : ℝ) : ∃ d > 0, K.curve (x+1/2) ∉ ball (K.curve x) d ∧
      Tiny ε (capAt (K.curve x) d) := by
    have t : K.curve x ≠ K.curve (x+1/2) := Ray.knot_distinct K (by linarith) (by linarith)
    obtain ⟨d,h,s⟩ := Metric.mem_nhds_iff.mp (inter_mem
      (isClosed_singleton.isOpen_compl.mem_nhds (show K.curve x ∉ {K.curve (x+1/2)} from t))
      ((OnePoint.continuous_coe.tendsto (K.curve x)) (ball_mem_nhds _ (half_pos p))))
    refine ⟨d,h,fun m => (s m).1 rfl,?_⟩
    rintro _ ⟨y,k,rfl⟩ _ ⟨z,j,rfl⟩
    have a : dist (↑y : Sphere) ↑(K.curve x) < ε/2 := (s k).2
    have b : dist (↑z : Sphere) ↑(K.curve x) < ε/2 := (s j).2
    exact lt_of_le_of_lt (dist_triangle_right _ _ (↑(K.curve x) : Sphere)) (by linarith)
  choose d h m g using n
  let W (x : ℝ) := Ioo (x-1/2) (x+1/2) ∩ K.curve ⁻¹' ball (K.curve x) (d x)
  have o (x) : IsOpen (W x) := isOpen_Ioo.inter (isOpen_ball.preimage K.continuous)
  obtain ⟨δ,t,y⟩ := lebesgue_number_lemma_of_metric (isCompact_Icc (a := l) (b := r)) o
    (fun x _ => mem_iUnion.mpr ⟨x,⟨by constructor <;> linarith,show K.curve x ∈ ball (K.curve x) (d x) from mem_ball_self (h x)⟩⟩)
  refine ⟨δ,t,?_⟩
  intro a b u v w z
  obtain ⟨x,s⟩ := y a ⟨u,v.le.trans w⟩
  have i : Icc a b ⊆ W x := by
    intro t n
    apply s
    rw [mem_ball,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr n.1)]
    exact by linarith [n.2]
  exact ⟨_,_,x+1/2,h x,(i (right_mem_Icc.mpr v.le)).1.2,
    by linarith [(i (left_mem_Icc.mpr v.le)).1.1],m x,image_subset_iff.mpr (fun _ t => (i t).2),g x⟩

theorem Short.tiny {x : Space} (q : Trim K H S I O L P a b d e M)
    (p : 0 < r) (n : b < t) (j : t < a+1) (k : K.curve t ∉ ball x r)
    (m : shell d e M ⊆ H '' ball x r) (z : Tiny ε (capAt x r)) : Tiny ε (closure L) := by
  have sub := q.bounds p n j k m
  exact fun y i w v => z y (sub i) w (sub v)

end
end Tame.Subdivision

end
