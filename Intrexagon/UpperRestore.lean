module

public import Intrexagon.InnerClean

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear
variable {p a b c d j k x y z w L l r : ℝ} {f g : ℝ → Strip} {F : Set Strip} {δ ε : ℝ}
  {M N : Strip ≃ₜ Strip} {u : Z} {H : Set Z}

theorem Horizontal.compress {H : Strip ≃ₜ Strip} {keep clear : Set ℝ}
    (h : Horizontal F M) (fix : EqOn M id (wall u ε)) (k : PL.Rising H) (c : PL.Both H)
    (level : ∀ x y, x.1 = y.1 → (H x).1 = (H y).1)
    (hi : ∀ x, x.1 ∈ keep → H x = x) (lo : ∀ x, x.1 ∈ clear → H x ∈ F) :
    ∃ N, Horizontal (wall u ε) N ∧ (∀ x, x.1 ∈ clear → N x = x) ∧
      ∀ x, x.1 ∈ keep → N x = M x := by
  let N := (H.trans M).trans H.symm
  have make (x) (e : M (H x) = H x) : N x = x := by
    simp only [N,Homeomorph.trans_apply,e,Homeomorph.symm_apply_apply]
  refine ⟨N,⟨(c.made.trans h.approx).trans c.made.symm,?_,?_⟩,
    fun x n => make x (h.fixed (lo x n)),?_⟩
  · intro x
    have eq : (H (N x)).1 = (H x).1 := by
      simp only [N,Homeomorph.trans_apply,Homeomorph.apply_symm_apply,h.height]
    have d := eq.trans (level x (x.1,(N x).2) rfl)
    have h' : N x = (x.1,(N x).2) := H.injective (Prod.ext d (by rw [k.base,k.base]))
    exact (congrArg Prod.fst h' : (N x).1 = (x.1,(N x).2).1)
  · intro x m
    exact make x (fix (show H x ∈ wall u ε from fun y => m (by rwa [← k.base x])))
  intro x e
  simp only [N,Homeomorph.trans_apply,hi x e]
  exact H.symm_apply_eq.mpr (hi _ (by rw [h.height]; exact e)).symm

theorem Horizontal.upper (motion : Horizontal (fence u δ a) M)
    (fix : EqOn M id (wall u ε)) (p : z < w) :
    ∃ N, Horizontal (wall u ε) N ∧ (∀ x, x.1 ≤ z → N x = x) ∧ ∀ x, w ≤ x.1 → N x = M x := by
  obtain ⟨c,e,r⟩ := exists_gt (max 1 ((w-a)/(w-z))) |>.imp fun _ => max_lt_iff.mp
  have m : w-a < c * (w-z) := (div_lt_iff₀ (sub_pos.mpr p)).mp r
  obtain ⟨G,g,y,j⟩ := PL.Rising.fit c (w-c*w) (zero_lt_one.trans e) (0 : Z →L[ℝ] ℝ)
  have slope (x : Strip) : (G x).1 = w - c * (w - x.1) := by
    rw [j,zero_apply,add_zero,mul_sub,sub_sub_eq_add_sub,add_comm,sub_add_eq_add_sub]
  have idr : PL.Rising (Homeomorph.refl Strip) := ⟨fun _ => rfl,fun _ _ _ l => l⟩
  obtain ⟨H,h,b,_,f⟩ := idr.symm.join g.symm (PL.linear (ContinuousLinearEquiv.refl ℝ Strip)).symm y.symm
  refine motion.compress (keep := Ici w) (clear := Iic z) fix h.symm b.symm ?_ ?_ ?_
  · intro x y n
    rw [f,f]
    change min x.1 (G x).1 = min y.1 (G y).1
    rw [slope,slope,n]
  · intro x n
    refine Prod.ext ?_ (h.symm.base x)
    rw [f]
    change min x.1 (G x).1 = x.1
    rw [slope]
    apply min_eq_left
    rw [le_sub_comm]
    simpa only [one_mul] using mul_le_mul_of_nonpos_right e.le (sub_nonpos.mpr n)
  intro x n
  right
  change (H.symm x).1 ≤ a
  rw [f]
  apply min_le_of_right_le
  change (G x).1 ≤ a
  rw [slope,sub_le_comm]
  exact m.le.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left n w) (zero_le_one.trans e.le))

theorem Horizontal.lower (motion : Horizontal (ceiling u δ a) M)
    (fix : EqOn M id (wall u ε)) (p : w < z) :
    ∃ N, Horizontal (wall u ε) N ∧ (∀ x, z ≤ x.1 → N x = x) ∧ ∀ x, x.1 ≤ w → N x = M x := by
  let J := (ContinuousLinearEquiv.neg ℝ (M := ℝ)).prodCongr (ContinuousLinearEquiv.refl ℝ Z)
  let S := J.toHomeomorph
  let back (D : Strip ≃ₜ Strip) := (S.trans D).trans S
  have twice (x) : S (S x) = x := Prod.ext (neg_neg x.1) rfl
  have reflect {D : Strip ≃ₜ Strip} {F : Set Strip} (h : Horizontal F D) :
      Horizontal (S ⁻¹' F) (back D) := by
    have a := (PL.linear J).made
    refine ⟨(a.trans h.approx).trans a,fun x => ?_,fun x hx => ?_⟩
    · exact (congrArg Neg.neg (h.height (S x))).trans (neg_neg x.1)
    exact (congrArg S (h.fixed hx)).trans (twice x)
  have r := reflect motion
  have upper : Horizontal (fence u δ (-a)) (back M) :=
    ⟨r.approx,r.height,r.fixed.mono (by
      rintro x (m|m)
      · exact Or.inl m
      exact Or.inr (show a ≤ -x.1 from le_neg.mp (show x.1 ≤ -a from m)))⟩
  obtain ⟨N,n,lo,hi⟩ := upper.upper (reflect (show Horizontal (wall u ε) M from
    ⟨motion.approx,motion.height,fix⟩)).fixed (neg_lt_neg p)
  refine ⟨back N,reflect n,fun x e => (congrArg S (lo (S x) (neg_le_neg e))).trans (twice x),?_⟩
  intro x e
  change S (N (S x)) = M x
  rw [hi _ (neg_le_neg e)]
  change S (S (M (S (S x)))) = _
  rw [twice,twice]

end
end Tame.Level

end
