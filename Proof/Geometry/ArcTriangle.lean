module

public import CentralBrackets
public import TiltChord
public import OrderedBrackets
public import OrderedHex
public import TrianglePierce

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Directions
open Set Ray Box
noncomputable section

theorem arc_triangle {K : Knot} {A C D b₁ b₂ c₁ c₂ m n : ℝ} {asc : Bool}
    {S G H : Space →ₗ[ℝ] ℝ}
    (sc : ∀ t ∈ Icc c₁ c₂, S (K.curve A) < S (K.curve t) ∧ S (K.curve t) < m)
    (sb : ∀ t ∈ Icc b₁ b₂, m < S (K.curve t) ∧ S (K.curve t) < n)
    (sd : n < S (K.curve D)) (hC : C ∈ Icc c₁ c₂)
    (line : ∀ F : Space →ₗ[ℝ] ℝ, F (K.curve C - K.curve A) = 0 →
      F (K.curve D - K.curve A) = 0)
    (order : ∀ u ∈ Icc b₁ b₂, ∀ w ∈ Icc c₁ c₂,
      if asc then A < u ∧ u < w ∧ w < D ∧ D < A+1 else A < D ∧ D < w ∧ w < u ∧ u < A+1)
    (sur : Surrounds K A C (Icc b₁ b₂))
    (gc : G (K.curve C - K.curve A) = 0) (hc : H (K.curve C - K.curve A) = 0)
    (ind : ∀ i j : ℝ, i ≠ 0 ∨ j ≠ 0 → i • G + j • H ≠ 0)
    (bp : Bracket (Icc c₁ c₂) (fun s => G (K.curve s - K.curve A)) (fun s => H (K.curve s - K.curve A)))
    (bn : Bracket (Icc c₁ c₂) (fun s => -G (K.curve s - K.curve A)) (fun s => H (K.curve s - K.curve A))) :
    Minor.HasCertificate K := by
  obtain ⟨e,he,w₁,w₂,z₁,z₂,ws,zs,wz,bw,bz⟩ := order_brackets bp bn asc
  have ne : e ≠ 0 := by rcases he with rfl|rfl <;> norm_num
  let X := e • G
  let P := fun t => K.curve t - K.curve A
  let g := fun t => X (P t)
  let h := fun t => H (P t)
  have cp : Continuous P := K.continuous.sub continuous_const
  have cg : Continuous g := X.continuous_of_finiteDimensional.comp cp
  have ch : Continuous h := H.continuous_of_finiteDimensional.comp cp
  have ix (i j : ℝ) (ij : i ≠ 0 ∨ j ≠ 0) : i • X + j • H ≠ 0 := by
    rw [show X = e • G from rfl, ← mul_smul]
    exact ind _ _ (ij.imp_left fun h => mul_ne_zero h ne)
  have both (i j : ℝ) (ij : i ≠ 0 ∨ j ≠ 0) : ∃ t ∈ Icc b₁ b₂, i*g t + j*h t < 0 :=
    below sur _ (ix i j ij) (by simp [X,gc,hc])
  have xd : X (P D) = 0 := line X (by simp [X,gc])
  have yd : H (P D) = 0 := line H hc
  let m' := m - S (K.curve A)
  let n' := n - S (K.curve A)
  have cs (t) (ht : t ∈ Icc c₁ c₂) : 0 < S (P t) ∧ S (P t) < m' := by
    dsimp [P]; rw [map_sub]
    exact ⟨sub_pos.mpr (sc t ht).1,sub_lt_sub_right (sc t ht).2 _⟩
  have bs (t) (ht : t ∈ Icc b₁ b₂) : m' < S (P t) ∧ S (P t) < n' := by
    dsimp [P]
    rw [map_sub]
    exact ⟨sub_lt_sub_right (sb t ht).1 _,sub_lt_sub_right (sb t ht).2 _⟩
  have nd : n' < S (P D) := by
    dsimp [P]; rw [map_sub]; exact sub_lt_sub_right sd _
  obtain ⟨b,hb,_⟩ := both 1 0 (Or.inl one_ne_zero)
  have hd : 0 < S (P D) := (cs C hC).1.trans ((cs C hC).2.trans
    ((bs b hb).1.trans ((bs b hb).2.trans nd)))
  obtain ⟨k,r,u,hu,v,hv,w,hw,z,hz,uv,hw0,hz0,gw,gz,opp,align,hr,small,approach⟩ :=
    tilt_chord cg ch bw bz both asc hd nd
  let Y := H - k • X
  have yd' : Y (P D) = 0 := by simp [Y,xd,yd]
  obtain ⟨w',hw',hex⟩ := triangle_pierce
    (A := K.curve A) (U := K.curve u) (V := K.curve v) (W := K.curve w)
    (Z := K.curve z) (D := K.curve D) (S := S) (G := X) (H := Y) (r := r)
    xd yd' hw0 hz0
    (cs w (ws hw)).1 (cs w (ws hw)).2 (cs z (zs hz)).1 (cs z (zs hz)).2
    (bs u hu).1 (bs u hu).2 (bs v hv).1 (bs v hv).2 nd gw gz opp align hr small
    (s := w) (J := Icc w₁ w₂) K.continuous rfl approach
  refine ordered_hex (K := K) (a := A) (u := u) (v := v) (w := w') (z := z) (d := D) ?_ hex
  have wz' := wz w' hw' z hz
  have left := order u hu z (zs hz)
  have mid := order v hv w' (ws hw')
  cases asc
  · exact Or.inr ⟨left.1,left.2.1,wz',mid.2.2.1,uv,left.2.2.2⟩
  · exact Or.inl ⟨left.1,uv,mid.2.1,wz',left.2.2.1,left.2.2.2⟩

end
end Tame.Directions

end
