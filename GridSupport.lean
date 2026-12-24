module

public import MovingFibers
public import Mathlib.Data.Fin.Tuple.Sort

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box
open Set Filter Topology
noncomputable section

private theorem opposite_ratios {s : Fin 4 → ℝ} (inj : Function.Injective s) (x : ℝ) :
    ∃ j k l, j ≠ k ∧ j ≠ l ∧
      0 < (x - s k) / (s j - s k) ∧ (x - s l) / (s j - s l) < 0 := by
  let f := Tuple.sort s
  have inc : StrictMono (s ∘ f) := (Tuple.monotone_sort s).strictMono_of_injective
    (inj.comp f.injective)
  have ab : s (f 0) < s (f 1) := inc (by decide : (0 : Fin 4) < 1)
  have bc : s (f 1) < s (f 2) := inc (by decide : (1 : Fin 4) < 2)
  have cd : s (f 2) < s (f 3) := inc (by decide : (2 : Fin 4) < 3)
  have ad := ab.trans (bc.trans cd)
  rcases lt_or_ge x (s (f 1)) with l|l
  · exact ⟨f 2,f 3,f 1,f.injective.ne (by decide),f.injective.ne (by decide),
      div_pos_of_neg_of_neg (sub_neg.mpr (l.trans (bc.trans cd))) (sub_neg.mpr cd),
      div_neg_of_neg_of_pos (sub_neg.mpr l) (sub_pos.mpr bc)⟩
  rcases lt_or_ge x (s (f 2)) with m|m
  · exact ⟨f 3,f 0,f 2,f.injective.ne (by decide),f.injective.ne (by decide),
      div_pos (sub_pos.mpr (ab.trans_le l)) (sub_pos.mpr ad),
      div_neg_of_neg_of_pos (sub_neg.mpr m) (sub_pos.mpr cd)⟩
  rcases lt_or_ge x (s (f 3)) with h|h
  · exact ⟨f 0,f 3,f 1,f.injective.ne (by decide),f.injective.ne (by decide),
      div_pos_of_neg_of_neg (sub_neg.mpr h) (sub_neg.mpr ad),
      div_neg_of_pos_of_neg (sub_pos.mpr (bc.trans_le m)) (sub_neg.mpr ab)⟩
  exact ⟨f 1,f 0,f 2,f.injective.ne (by decide),f.injective.ne (by decide),
    div_pos (sub_pos.mpr (ab.trans_le l)) (sub_pos.mpr ab),
    div_neg_of_pos_of_neg (sub_pos.mpr (cd.trans_le h)) (sub_neg.mpr bc)⟩

private theorem signed_height {i j k A n : Space}
    (hi : i ∈ axisLine A n) (hj : j ∈ axisLine A n) (hk : k ∈ axisLine A n)
    (p H : Space →ₗ[ℝ] ℝ) (ne : p j ≠ p k) :
    H i - H k = ((p i - p k) / (p j - p k)) * (H j - H k) := by
  have jk : k ≠ j := fun e => ne (congrArg p e.symm)
  rw [← chord_line hk hj jk] at hi
  obtain ⟨r,e⟩ := Submodule.mem_span_singleton.mp hi
  have eq (f : Space →ₗ[ℝ] ℝ) : f i - f k = r * (f j - f k) := by
    rw [← map_sub,← e,map_smul,smul_eq_mul,map_sub]
  rw [eq H,eq p,mul_div_cancel_right₀ _ (sub_ne_zero.mpr ne)]

variable {τ w : ℝ} {K : Knot} {x : FrameBase τ}
    {hw : 0 < w} {hs : w < 1/2}

theorem FullFamily.no_support {S : Set (FullBase τ)} {a : FullBase τ}
    (R : FullFamily K hw hs S) (ha : a ∈ S) (reg : RegularTuple w S a)
    (H : Space →ₗ[ℝ] ℝ) (d : ℝ) (hn : H ≠ 0)
    (plane : ∀ j, H (vertices K w a.1 j) = d) (i : Fin 6) :
    ¬ ∀ᶠ t in 𝓝 (Split.orderedTimes hw hs a.1 a.2.1 a.2.2 i), d ≤ H (K.curve t) := by
  intro sup

  have move {j k : Fin 4} (jk : j ≠ k) {P : FullBase τ → Prop} (ev : ∀ᶠ y in 𝓝 a, P y) :
      ∀ᶠ t in 𝓝 (clock w a.1 j), ∃ y ∈ S, P y ∧ clock w y.1 j = t ∧
        H (vertices K w y.1 k) = d := by
    let q : FramePair := ⟨(j,k),jk⟩
    have near := mem_interior_iff_mem_nhds.mp (reg q _ ev)
    have c : Continuous (fun t : ℝ => (t,clock w a.1 k)) := continuous_id.prodMk continuous_const
    filter_upwards [c.continuousAt.preimage_mem_nhds (x := clock w a.1 j) near] with t ht
    obtain ⟨y,⟨py,hy⟩,e⟩ := ht
    have eqk : clock w y.1 k = clock w a.1 k := congrArg Prod.snd e
    exact ⟨y,hy,py,congrArg Prod.fst e,by rw [← clock_vertices,eqk,clock_vertices,plane]⟩
  let p := innerₗ Space (vertices K w a.1 2 - vertices K w a.1 0)
  have co := (R.complete a ha).forget
  have inj : Function.Injective (fun j => p (vertices K w a.1 j)) :=
    fun i j eq => co.distinct (co.projection.2 (co.on_line i) (co.on_line j) eq)
  let u (y : FullBase τ) := Split.orderedTimes hw hs y.1 y.2.1 y.2.2 i
  have cu : Continuous u := time_continuous hw hs i
  let b (j : Fin 4) (y : FullBase τ) := p (vertices K w y.1 j)
  let r (j k : Fin 4) (y) := (p (K.curve (u y)) - b k y) / (b j y - b k y)
  have cb (j) : Continuous (b j) := p.continuous_of_finiteDimensional.comp
    ((continuous_apply j).comp ((vertices_continuous K w).comp continuous_fst))
  have sign {j k : Fin 4} (jk : j ≠ k) {P : ℝ → Prop} (op : IsOpen {x | P x})
      (h : P (r j k a)) :
      ∀ᶠ t in 𝓝 (clock w a.1 j), ∃ s, P s ∧ 0 ≤ s * (H (K.curve t) - d) := by
    have den := ((cb j).sub (cb k)).continuousAt (x := a)
    have diff := sub_ne_zero.mpr (inj.ne jk)
    have cr : ContinuousAt (r j k) a :=
      ((p.continuous_of_finiteDimensional.comp (K.continuous.comp cu)).sub (cb k)).continuousAt.div den diff
    filter_upwards [move jk ((cu.continuousAt.tendsto.eventually sup).and
      ((den.eventually_ne diff).and (cr.preimage_mem_nhds (op.mem_nhds h))))] with t ht
    obtain ⟨y,hy,⟨up,ne,py⟩,rfl,eq⟩ := ht
    have co := R.complete y hy
    have e := signed_height (co.2.2.2.1 i) (co.forget.on_line j) (co.forget.on_line k) p H
      (sub_ne_zero.mp ne)
    rw [eq] at e
    refine ⟨r j k y,py,?_⟩
    rw [clock_vertices]
    exact e ▸ sub_nonneg.mpr up
  obtain ⟨j,k,l,jk,jl,pos,neg⟩ := opposite_ratios inj (p (K.curve (u a)))
  have zero : ∀ᶠ t in 𝓝 (clock w a.1 j), H (K.curve t) = d := by
    filter_upwards [sign jk (P := fun s => 0 < s) isOpen_Ioi pos,
      sign jl (P := fun s => s < 0) isOpen_Iio neg] with t h₁ h₂
    obtain ⟨_,py,hy⟩ := h₁
    obtain ⟨_,mu,hu⟩ := h₂
    exact sub_eq_zero.mp (le_antisymm (nonpos_of_mul_nonneg_right hu mu)
      (nonneg_of_mul_nonneg_right hy py))
  apply R.nonflat a ha
  refine ⟨H,d,hn,?_⟩
  intro m
  apply mem_interior_iff_mem_nhds.mpr
  obtain ⟨q,mq,jq⟩ : ∃ q, m ≠ q ∧ j ≠ q :=
    (show ∀ m j : Fin 4, ∃ q, m ≠ q ∧ j ≠ q by decide) m j
  have cv := (clock_continuous (τ := τ) w j).comp
    (continuous_fst : Continuous (@Prod.fst (FrameBase τ) (Time × Time)))
  filter_upwards [move mq (cv.continuousAt.tendsto.eventually zero)] with t ht
  obtain ⟨y,hy,zy,rfl,hq⟩ := ht
  change H (K.curve (clock w y.1 j)) = d at zy
  rw [clock_vertices] at zy
  change H (K.curve (clock w y.1 m)) = d
  rw [clock_vertices]
  exact (R.complete y hy).forget.same_height jq H zy hq m

end
end Tame.Ray.Box

end
