module
public import ClipBlend
public import OrientedFaces

@[expose] public section
namespace WeakSakuma.Position
open Set Topology Function Tower Filter
noncomputable section

private theorem uniform_motion {P : ℝ → Prop} (h : ∀ᶠ r : ℝ in 𝓝 0, P r) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ z : ℝ, |z| ≤ 1 → P (δ*z) := by
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp h
  filter_upwards [Ioo_mem_nhdsGT hε] with δ hd z hz
  apply he
  rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_mul,abs_of_pos hd.1]
  exact (mul_le_of_le_one_right hd.1.le hz).trans_lt hd.2

variable {V : Type} [Fintype V] {K : Tower.Complex V} {S : Finset V}
    {W : Set V} {v : V → R3} {u : Orientation V} {Z : Set (Coords V)}

theorem blend_motion {x y A B : V → ℝ} (p : present K S)
    (hx : x ∈ K.core S) (hy : y ∈ K.core S) (a : Tangent x A) (b : Tangent y B) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ t ∈ Icc (0:ℝ) 1, ∀ r ∈ Icc (-1:ℝ) 1,
      (1-t) • x + t • y + δ • blend t r A B ∈ K.points := by
  filter_upwards [uniform_motion (a.motion p hx),uniform_motion (b.motion p hy)] with δ ha hb t ht r hr
  obtain ⟨z,hz,ez⟩ := cut_width_slope 1 t r
  obtain ⟨w,hw,ew⟩ := cut_width_slope t 0 r
  rw [cut_one hr] at ez
  rw [cut_zero,sub_zero,sub_zero] at ew
  have eq : (1-t) • x + t • y + δ • blend t r A B =
      (1-t) • (x + (δ*z) • A) + t • (y + (δ*w) • B) := by
    unfold blend
    rw [ez,ew,smul_add,mul_smul,mul_smul,smul_comm δ (1-t),smul_comm δ t,
        smul_add (1-t),smul_add t,mul_smul,mul_smul,add_add_add_comm]
  rw [eq]
  exact (core_convex p (ha z (abs_le.mpr hz)) (hb w (abs_le.mpr hw)) (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel _ _)).1

namespace Decomposition
variable {D : Decomposition K v W Z} {G : Coords V → Coords V}

def Blended (D : Decomposition K v W Z) (G : Coords V → Coords V)
    (L : Coords V × ℝ → Coords V) : Prop :=
  ∀ i t, t ∈ Icc (0:ℝ) 1 → ∀ r ∈ Icc (-1:ℝ) 1,
    L ((1-t) • D.a i + t • D.b i,r) = blend t r (G (D.a i)) (G (D.b i))

theorem Field.shift (h : D.Field u G) {L : Coords V × ℝ → Coords V}
    (law : D.Blended G L) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ x ∈ Z, ∀ r ∈ Icc (-1:ℝ) 1,
    x.1 + δ • (L (x,r)).1 ∈ K.points ∧ x.2 + δ • (L (x,r)).2 ∈ K.points := by
  have one (i : Pieces K Z) : ∀ᶠ δ : ℝ in 𝓝[>] 0,
      ∀ x ∈ segment ℝ (D.a i) (D.b i), ∀ r ∈ Icc (-1:ℝ) 1,
      x.1 + δ • (L (x,r)).1 ∈ K.points ∧ x.2 + δ • (L (x,r)).2 ∈ K.points := by
    obtain ⟨ok,_⟩ := D.data.info i
    have a := h _ i (.inl rfl)
    have b := h _ i (.inr rfl)
    filter_upwards [blend_motion ok.1 (D.left i).1 (D.right i).1 a.1 b.1,
      blend_motion ok.2.1 (D.left i).2.1 (D.right i).2.1 a.2.1 b.2.1] with δ la lb
    rw [segment_eq_image]
    rintro _ ⟨t,ht,rfl⟩ r hr
    rw [law i t ht r hr]
    exact ⟨la t ht r hr,lb t ht r hr⟩
  filter_upwards [eventually_all.mpr one] with δ st x hx
  obtain ⟨i,hi⟩ := mem_iUnion.mp (D.cover ▸ hx : x ∈ ⋃ j, segment ℝ (D.a j) (D.b j))
  exact st i x hi

end Decomposition
end
end WeakSakuma.Position
end
