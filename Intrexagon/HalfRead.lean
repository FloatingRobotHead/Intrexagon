module

public import Intrexagon.TipFinish

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Chord Placed Support Flow Turn Stack
noncomputable section

def SameView (J : Camera) (K : Knot) (p : ℝ) (f : ℝ → Strip) (D : Set ℝ) (i : ℝ) :=
  ∀ᶠ x in 𝓝[D] i, (f x).2 = proj J K p x

structure HalfRead (J : Camera) (K : Knot) (p : ℝ) (f : ℝ → Strip) (D : Set ℝ) : Prop where
  real : ∀ i ∈ D, ordinate J K p i ≠ 0 → SameView J K p f D i
  see : ∀ i ∈ D, ∀ j ∈ D, (f j).1 < (f i).1 → (f i).2 = (f j).2 →
    (f i).2.2 ≠ 0 → Bond J K p j i ∧ ordinate J K p i ≠ 0

variable {e p L t R ε i j : ℝ} {D : Set ℝ} {f : ℝ → Strip} {J : Camera} {K : Knot} {m : Mode}

theorem SameView.here (h : SameView J K p f D i) (mi : i ∈ D) :
    (f i).2 = proj J K p i := h.self_of_nhdsWithin mi

theorem SameView.map {M : Strip ≃ₜ Strip} (h : SameView J K p f D i)
    (c : ContinuousWithinAt f D i) (g : (M : Strip → Strip) =ᶠ[𝓝 (f i)] id) :
    SameView J K p (M ∘ f) D i := by
  filter_upwards [h,c.eventually g] with x eq v
  exact (congrArg Prod.snd v).trans eq

theorem Parted.read_left (u : Parted J K p L t R ε f) (r : Target J K p L t R) :
    HalfRead J K p f (Icc L t) := by
  have d : Icc L t ⊆ Icc L R := Icc_subset_Icc_right r.tr.le
  constructor
  · exact fun _ _ _ => eventually_mem_nhdsWithin.mono fun _ x => u.left.fixed x
  intro i mi j mj lt e ne
  exact ⟨Bond.of_lower u.left mi mj (r.live _ (d mi)) (r.live _ (d mj)) lt e,
    (congrArg Prod.snd (u.left.fixed mi)).symm.trans_ne ne⟩

theorem OrderedSides.unshift_contact (r : OrderedSides J K p m L t R)
    (v : Chosen J K p t) (mi : i ∈ Icc t R) (mj : j ∈ Icc t R)
    (w : Bond J K p j i) (y : shiftedY J K p t R ε i = shiftedY J K p t R ε j)
    (ne : shiftedY J K p t R ε i ≠ 0) : ordinate J K p i ≠ 0 := by
  intro zero
  have jz := w.on.trans zero
  have ht : i ∈ zeroTail J K p t := ⟨mi.1,(at_ordinate_zero w.high).mp zero⟩
  have lt : j ∈ zeroTail J K p t := ⟨mj.1,(at_ordinate_zero w.low).mp jz⟩
  have d : ε * offset J K p t R i ≠ 0 := fun e => ne (by rw [shiftedY,e,zero,sub_zero])
  have pos := lt_of_le_of_ne (offset_nonneg J K p t R i)
    (fun e => d (by rw [← e,mul_zero]))
  have l := r.strict_offset v lt ht (congrArg Prod.fst w.same) w.lt pos
  rw [shiftedY,shiftedY,w.on,sub_right_inj] at y
  exact l.ne (mul_left_cancel₀ (fun e => d (by rw [e,zero_mul])) y)

theorem Parted.read_right (u : Parted J K p L t R ε f) (r : OrderedSides J K p m L t R)
    (v : Chosen J K p t) : HalfRead J K p f (Icc t R) := by
  have d : Icc t R ⊆ Icc L R := Icc_subset_Icc_left r.lt.le
  constructor
  · intro i mi ne
    have a := r.shift_near (ε := ε) (d mi) (Or.inr ne)
    filter_upwards [eventually_mem_nhdsWithin,a.filter_mono nhdsWithin_le_nhds] with x mx e
    exact (u.right.fixed mx).trans (congrArg Prod.snd e)
  intro i mi j mj lt e ne
  have eq := (u.right.fixed mi).symm.trans (e.trans (u.right.fixed mj))
  have w : Bond J K p j i :=
    ⟨r.live _ (d mj),r.live _ (d mi),r.refines u.sign (d mj) (d mi) eq.symm,
      (u.right.before mj mi eq.symm).mp lt⟩
  exact ⟨w,r.unshift_contact (ε := ε) v mi mj w (congrArg Prod.snd eq)
    ((congrArg Prod.snd (u.right.fixed mi)).symm.trans_ne ne)⟩

end
end Tame.Level

end
