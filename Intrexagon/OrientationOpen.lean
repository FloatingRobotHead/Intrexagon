module

public import Intrexagon.OrientationDet

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Orientation
open Set Function Topology Filter Metric WeakSakuma Poly Sides
noncomputable section
variable {x y z v : R3} {U V D : Set R3} {A B : Piece} {P : Set Piece} {L M : Test}
  {T : Set Test} {f g : R3 → R3} {r t s : ℝ}

def HasSign (f : R3 → R3) (D : Set R3) (s : ℝ) : Prop :=
  ∀ x ∈ D, ∀ A : Piece, f =ᶠ[𝓝 x] ⇑A → detSign A = s

theorem HasSign.mono (p : HasSign f D s) (k : U ⊆ D) : HasSign f U s :=
  fun x m => p x (k m)

theorem regular (c : ContinuousOn f D) (w : Form D f) (h : U ∈ 𝓝 z) (n : D ∈ 𝓝 z) :
    ∃ x ∈ U ∩ D, ∃ A : Piece, f =ᶠ[𝓝 x] ⇑A := by
  obtain ⟨r,p,j⟩ := Metric.mem_nhds_iff.mp (inter_mem h n)
  obtain ⟨A,V,k,o,⟨x,m⟩,e⟩ := w.branch c isOpen_ball (nonempty_ball.mpr p)
    (j.trans inter_subset_right)
  exact ⟨x,j (k m),A,Filter.eventuallyEq_iff_exists_mem.mpr ⟨V,o.mem_nhds m,e⟩⟩

theorem local_sign (fin : P.Finite) (c : ContinuousOn f D) (i : InjOn f D)
    (w : ∀ y ∈ D, ∃ A ∈ P, f y = A y)
    (p : ∀ A ∈ P, ∀ B ∈ P, A ≠ B → ∃ L ∈ T, L ≠ 0 ∧ ∀ z, A z = B z → L z = 0)
    (n : D ∈ 𝓝 z) (j : Clean T z) :
    ∃ s, s ≠ 0 ∧ ∃ U ∈ 𝓝 z, HasSign f U s := by
  obtain ⟨L,ne,l,u⟩ := j
  obtain ⟨r,h,g⟩ := Metric.mem_nhds_iff.mp
    (inter_mem n (active c (mem_of_mem_nhds n) fin))
  let U := ball z r
  have nz : U ∈ 𝓝 z := ball_mem_nhds _ h
  have sub : U ⊆ D := g.trans inter_subset_left
  have k (y) (m : y ∈ U) (q : L y ≠ 0) :
      ∀ A ∈ P, ∀ B ∈ P, f y = A y → f y = B y → A = B := by
    intro A a B b d e
    by_contra o
    obtain ⟨M,t,v,r⟩ := p _ a _ b o
    have fz := (g m).2
    exact q (u _ t (r _ ((fz A a (sub m) d).symm.trans (fz B b (sub m) e))) v y
      (r _ (d.symm.trans e)))
  have part {M : Test} (m : M ≠ 0) (e : M z = 0) (a : ∀ y, 0 < M y → L y ≠ 0) :
      ∃ A : Piece, ∀ y ∈ U, 0 ≤ M y → f y = A y := by
    obtain ⟨x,t,b⟩ := ((frequent_pos m e).and_eventually nz).exists
    exact one_side fin (c.mono sub) (convex_ball _ _) (fun y s => w _ (sub s))
      (fun y s o => k y s (a y o)) ⟨x,b,t⟩
  obtain ⟨A,a⟩ := part ne l (fun _ t => t.ne')
  obtain ⟨B,b'⟩ := part (neg_ne_zero.mpr ne) (by change -L z = 0; rw [l,neg_zero])
    (fun y h => (neg_pos.mp (show 0 < -L y from h)).ne)
  have b : ∀ y ∈ U, L y ≤ 0 → f y = B y := fun y m j => b' y m (neg_nonneg.mpr j)
  obtain ⟨e,non⟩ := fold_sign nz (i.mono sub) l a b
  refine ⟨detSign A,non,U,nz,?_⟩
  intro x m C t
  have o : U ∈ 𝓝 x := isOpen_ball.mem_nhds m
  obtain ⟨V,d,p⟩ := Metric.mem_nhds_iff.mp (inter_mem o t)
  have form : ∀ y ∈ ball x V, f y = A y ∨ f y = B y := fun y n =>
    (le_total 0 (L y)).imp (a y (p n).1) (b y (p n).1)
  have j : ∀ y ∈ ball x V, ∃ E ∈ ({A,B} : Set Piece), f y = E y := by
    intro y n
    rcases form y n with h|h
    · exact ⟨A,Or.inl rfl,h⟩
    exact ⟨B,Or.inr rfl,h⟩
  obtain ⟨E,fm,R,fq,ro,⟨v,mv⟩,rt⟩ := branch_of_finite
    (c.mono ((p.trans inter_subset_left).trans sub)) isOpen_ball (nonempty_ball.mpr d)
    (by simp : ({A,B}:Set Piece).Finite) j
  have same : C = E := by
    apply ext_near (x := v)
    filter_upwards [ro.mem_nhds mv] with y n
    exact ((p (fq n)).2 : f y = C y).symm.trans (rt n)
  rw [same]
  rcases fm with rfl|h
  · rfl
  exact (congrArg detSign (mem_singleton_iff.mp h)).trans e.symm

end
end Tame.Orientation

end
