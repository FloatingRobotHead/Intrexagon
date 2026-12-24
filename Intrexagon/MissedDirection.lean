module

public import Intrexagon.SharedGap

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Placed Support Chord Flow Turn
noncomputable section

variable {J : Camera} {K : Knot} {p L t R k : ℝ} {m : Mode}
  {x : Times} {S : Set Times}

theorem Bond.ray (b : Bond J K p x.2 x.1) {U : Z} (ne : U ≠ 0)
    (r : x ∈ closure (aiming (Chord.image J K p) U)) :
    Fixed J K p x.2 x.1 U := by
  obtain ⟨v,cv,ok⟩ := exists_seq_forall_of_frequently (mem_closure_iff_frequently.mp r)
  choose a pos eq using (show ∀ n : ℕ, ∃ a : ℝ, 0 < a ∧
    proj J K p (v n).2 = proj J K p (v n).1 + a • U from ok)
  have lim : Tendsto (fun n => ‖proj J K p (v n).2 - proj J K p (v n).1‖ / ‖U‖)
      atTop (𝓝 (‖proj J K p x.2 - proj J K p x.1‖ / ‖U‖)) :=
    (((b.low.near tendsto_const_nhds cv.snd_nhds).2.2.sub
      (b.high.near tendsto_const_nhds cv.fst_nhds).2.2).norm).div_const _
  rw [b.same,sub_self,norm_zero,zero_div] at lim
  have ca : Tendsto a atTop (𝓝 0) := by
    refine lim.congr fun n => ?_
    rw [eq n,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos (pos n),
      mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr ne)]
  exact ⟨_,_,a,fun _ => U,cv.snd_nhds,cv.fst_nhds,ca,tendsto_const_nhds,
    Eventually.of_forall fun n => ⟨pos n,eq n⟩⟩

theorem Bond.missing (b : Bond J K p x.2 x.1) (f : ¬ OrdinaryFull J K p x.2 x.1) :
    ∃ n : Dir, x ∉ closure (aiming (Chord.image J K p) n.val) := by
  by_contra! allr
  apply f
  apply all_of_strict
  intro U hy
  have nz : U ≠ 0 := fun q => hy (by rw [q]; rfl)
  have pos := norm_pos_iff.mpr nz
  let n : Dir := ⟨‖U‖⁻¹ • U,by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr pos),inv_mul_cancel₀ pos.ne']⟩
  apply b.ray nz
  apply closure_mono _ (allr n)
  rintro y ⟨a,pa,eq⟩
  exact ⟨a * ‖U‖⁻¹,mul_pos pa (inv_pos.mpr pos),by rw [mul_smul]; exact eq⟩

theorem OrderedSides.signed_direction (h : OrderedSides J K p m L t R)
    (v : Chosen J K p t) (fail : ¬ View.BoxAt K t)
    (c : IsPreconnected S) (inc : S ⊆ insert (t,t) (errors J K p L t R))
    (lev : ∀ w ∈ S, ordinate J K p w.1 = k) (s : Signed m k) (xs : x ∈ S)
    (a : x ∈ errors J K p L t R) :
    ∃ n : Dir, S ⊆ (closure (aiming (Chord.image J K p) n.val))ᶜ := by
  have sub := h.no_diagonal v fail c inc lev xs a
  have gap := v.cross_gap fail a.1.1.2 a.1.2.1 k
  rcases initial_choice gap with i|i
  · refine ⟨⟨(0,1),by simp [Prod.norm_def]⟩,?_⟩
    intro y ys hit
    have b := h.bond (sub ys)
    exact h.inactive (sub ys) (lev y ys) s (Or.inl ⟨(h.same_gap v c inc lev xs ys).initial i,
      fixed_up b.low b.high (b.ray (U := (0,1)) (by simp) hit) one_pos⟩)
  refine ⟨⟨(0,-1),by simp [Prod.norm_def]⟩,?_⟩
  intro y ys hit
  have b := h.bond (sub ys)
  exact h.inactive (sub ys) (lev y ys) s (Or.inr ⟨(h.same_gap v c inc lev xs ys).neg.initial i,
    fixed_down b.low b.high (b.ray (U := (0,-1)) (by simp) hit) neg_one_lt_zero⟩)

end
end Tame.Level

end
