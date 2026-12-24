module

public import ConeRetrim
public import JointData
public import ShapeBlend

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box
open Set Split
noncomputable section

set_option maxHeartbeats 1200000 in
theorem shape_patch {K : Knot} {τ σ c ρ δ a H : ℝ}
    (ht : 0 < τ) (hc : 0 < c) (he : 0 < δ)
    (tol : Shape → ℝ) (pos : ∀ q : Shape, q.Safe a → 0 < tol q)
    (q : ℕ → Shape) (safe : ∀ n, (q n).Safe a)
    (T : ℕ → PairLevel) (inj : Function.Injective T) (lo W : ℕ → ℝ)
    (hw : ∀ n, 0 < W n) (hs : ∀ n, W n < 1/2)
    (cap : ∀ n, Captures K τ (lo n) H (W n))
    (hl : ∀ n, T n ∈ levelsIn (lo n) H)
    (C : ℕ → Bool → FrameBase τ → ℝ) (cc : ∀ n i, Continuous (C n i))
    (bc : ∀ n i x, C n i x ∈ Icc (3/4 : ℝ) (5/4))
    (compat : ∀ a b (x y : FrameBase τ), x.1 = y.1 →
      (∀ i, gap (W a) x i = gap (W b) y i) → ∀ i, C a i x = C b i y)
    (E : ℕ → Errors τ) (ce : ∀ n i, Continuous (E n i).uncurry)
    (se : ∀ n i d u, E n i (topEdge d,u) = E n i (bottom d,u))
    (be : ∀ n, Budget K (E n) (tol (q n))) :
    let R := fun n => (⟨τ,W n,ρ,σ,c,δ,(q n).p,(q n).μ,(q n).κ,hw n,hs n,ht,hc,he,
      E n,ce n,C n,cc n,T n⟩ : ConeTest K)
    ∀ s : Finset ℕ, s.Nonempty → ∃ (k : ℕ) (f : Schedule τ),
      (∀ l, (f.q l).Safe a ∧ Budget K (f.E l) (tol (f.q l))) ∧
      let D := R k
      (∀ n : s, T n ∈ levelsIn (lo k) H) ∧
      ∀ n : s, Nonempty (ConeTest.Chart (D.vary f (T n)) (R n)) := by
  intro R s ne
  obtain ⟨k,_,least⟩ := s.exists_min_image lo ne
  have bounds (n : s) : T n ∈ levelsIn (lo k) H :=
    fun i => ⟨(least _ n.property).trans (hl n i).1,(hl n i).2⟩
  let A : ℕ → Errors τ := fun n i x => E n i (retrim (hs n) (W k) x)
  have ca (n i) : Continuous (A n i).uncurry :=
    (ce n i).comp (((retrim_continuous (hs n) (W k)).comp continuous_fst).prodMk continuous_snd)
  have sa (n i d u) : A n i (topEdge d,u) = A n i (bottom d,u) := by
    obtain ⟨u',a,b⟩ := retrim_seam (hs n) (W k) d u
    unfold A
    rw [a,b,se]
  obtain ⟨f,patch,budget⟩ := blend_shapes T inj s q safe A ca sa pos
    (fun n i x r hr => be n i _ r hr)
  refine ⟨k,f,budget,?_⟩
  intro D
  refine ⟨bounds,?_⟩
  intro n
  unfold ConeTest.vary D R
  rw [(patch n n.property).1]
  apply ConeTest.chart_retrim (cap n) (hl n) (bc k) (compat k n)
  intro i x r
  rw [(patch n n.property).2]

end
end Tame.Ray.Box

end
