module

public import Intrexagon.LowerHalf

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Support Placed Chord
noncomputable section

def MixedLeft (g : ℝ → ℝ) (t : ℝ) :=
  (∃ᶠ i in 𝓝[<] t, 0 < g i) ∧ (∃ᶠ i in 𝓝[<] t, g i < 0)

structure LastPositive (g : ℝ → ℝ) (x l : ℝ) : Prop where
  xl : x < l
  pos : 0 < g x
  nonneg : ∀ i ∈ Ioo x l, 0 ≤ g i
  zero : g l = 0
  leave : Minus g l

variable {J : Camera} {K : Knot} {p a b u x y l t : ℝ} {g : ℝ → ℝ} {m : Mode}

theorem first_negative (c : Continuous g) (xy : x < y) (px : 0 < g x) (ny : g y < 0) :
    ∃ l ≤ y, LastPositive g x l := by
  let S := {i | x ≤ i ∧ g i < 0}
  have n : S.Nonempty := ⟨y,xy.le,ny⟩
  have b : BddBelow S := ⟨x,fun _ e => e.1⟩
  let l := sInf S
  have ly : l ≤ y := csInf_le b ⟨xy.le,ny⟩
  have neg : Minus g l := (mem_closure_iff_frequently.mp (csInf_mem_closure n b)).mono
    fun _ e => e.2
  have lo : g l ≤ 0 := not_lt.mp (fun pos =>
    neg (((c.tendsto l).eventually (lt_mem_nhds pos)).mono fun _ q => q.not_gt))
  have xl : x < l := (le_csInf n (fun _ e => e.1)).lt_of_ne (by
    intro z
    exact px.not_ge ((show x = l from z).symm ▸ lo))
  have hi (i) (mi : i ∈ Ioo x l) : 0 ≤ g i :=
    not_lt.mp fun e => mi.2.not_ge (csInf_le b ⟨mi.1.le,e⟩)
  have gl : 0 ≤ g l := ge_of_tendsto ((c.tendsto l).mono_left
    (nhdsWithin_le_nhds (s := Iio l))) ((show ∀ᶠ i in 𝓝[<] l, i ∈ Ioo x l from
      Ioo_mem_nhdsLT xl).mono hi)
  exact ⟨l,ly,xl,px,hi,lo.antisymm gl,neg⟩

theorem MixedLeft.late (h : MixedLeft g t) (c : Continuous g) (ut : u < t) :
    ∃ᶠ l in 𝓝[<] t, ∃ x > u, LastPositive g x l := by
  apply frequently_iff.mpr
  intro U hU
  obtain ⟨b,bt,w⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hU
  obtain ⟨x,⟨mx,xt⟩,pos⟩ := frequently_iff.mp h.1 (Ioo_mem_nhdsLT (max_lt ut bt))
  obtain ⟨y,⟨xy,yt⟩,neg⟩ := frequently_iff.mp h.2 (Ioo_mem_nhdsLT xt)
  obtain ⟨l,ly,r⟩ := first_negative c xy pos neg
  obtain ⟨ux,bx⟩ := max_lt_iff.mp mx
  exact ⟨l,w ⟨bx.trans r.xl,ly.trans_lt yt⟩,x,ux,r⟩

theorem LastPositive.final (h : LastPositive (signal J K p) x l) (ax : a < x) :
    Initial (signal J K.back (-p)) (backwards l) (backwards a) := by
  have pos : 0 < signal J K.back (-p) (backwards x) := by rw [back_signal]; exact h.pos
  have lx : backwards l < backwards x := sub_lt_sub_left h.xl _
  refine ⟨⟨backwards x,⟨lx,sub_lt_sub_left ax _⟩,pos.ne'⟩,?_⟩
  rintro r _ ⟨i,⟨li,ir⟩,ne⟩
  rcases lt_or_ge (backwards x) r with xr|rx
  · exact ⟨_,⟨lx,xr⟩,pos⟩
  have e : backwards i ∈ Ioo x l := ⟨lt_sub_comm.mp (ir.trans_le rx),sub_lt_comm.mp li⟩
  have v := h.nonneg _ e
  have w : 0 ≤ signal J K.back (-p) i := by
    simpa only [signal,Function.comp_apply,reverse_ray] using v
  exact ⟨_,⟨li,ir⟩,w.lt_of_ne ne.symm⟩

theorem LastPositive.forward (h : LastPositive (signal J K p) x l) (ax : a < x)
    (d : Bond J K p a l) : FPair J K p m a l := by
  have z : ordinate J K.back (-p) (backwards l) = 0 := by
    rw [back_ordinate]
    apply d.high.level_iff.mp
    rw [level_zero]
    exact h.zero
  refine ⟨sub_lt_sub_left (ax.trans h.xl) _,d.back.act z (Or.inl rfl) ?_⟩
  rw [level_zero]
  exact Or.inl ⟨h.final ax,Or.inr (back_minus h.leave)⟩

end
end Tame.Level

end
