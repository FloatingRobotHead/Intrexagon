module

public import Input

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace Tame
open Set Direct

theorem steep {v : V6} (tr : TrefoilHexagon v) :
    ∃ H s, Zigzag v H s := by
  obtain ⟨F,s,a,b,c,d,e,f⟩ := plane tr
  obtain ⟨G,r,g,h,i,j,k,l⟩ := plane (tr.rotate 3)
  norm_num at g h i j k l
  refine ⟨G-F,r-s,?_⟩
  simp only [Zigzag,LinearMap.sub_apply]
  exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith,by linarith⟩

lemma separate_arcs (K : Knot) (S : Set Space) (sub : S ⊆ range K.curve)
    {a b : ℝ} (ha : 0 ≤ a) (hb : b < 1) (na : K.curve a ∉ S) (nb : K.curve b ∉ S)
    {x y : Space} (xs : x ∈ S) (ys : y ∈ S)
    (xl : x ∈ K.curve '' Icc a b) (yr : y ∈ K.curve '' (Icc 0 a ∪ Icc b 1)) :
    connectedComponentIn S x ≠ connectedComponentIn S y := by
  intro same
  have cover : connectedComponentIn S x ⊆ K.curve '' Icc a b ∪ K.curve '' (Icc 0 a ∪ Icc b 1) := by
    intro z hz
    obtain ⟨p,rfl⟩ := sub (connectedComponentIn_subset S x hz)
    obtain ⟨q,⟨l,h⟩,e⟩ := K.periodic.exists_mem_Ico₀ zero_lt_one p
    rw [e]
    rcases le_total q a with u|u
    · exact Or.inr ⟨q,Or.inl ⟨l,u⟩,rfl⟩
    rcases le_total q b with v|v
    · exact Or.inl ⟨q,⟨u,v⟩,rfl⟩
    exact Or.inr ⟨q,Or.inr ⟨v,h.le⟩,rfl⟩
  obtain ⟨_,hz,⟨p,⟨l,h⟩,rfl⟩,q,hq,e⟩ :=
    isPreconnected_closed_iff.mp isPreconnected_connectedComponentIn _ _
      (isCompact_Icc.image K.continuous).isClosed
      ((isCompact_Icc.union isCompact_Icc).image K.continuous).isClosed cover
      ⟨x,mem_connectedComponentIn xs,xl⟩ ⟨y,by rw [same]; exact mem_connectedComponentIn ys,yr⟩
  have ps := connectedComponentIn_subset S x hz
  have lo : a < p := l.lt_of_ne (by rintro rfl; exact na ps)
  have hi : p < b := h.lt_of_ne (by rintro rfl; exact nb ps)
  have inj {r : ℝ} (hr : r ∈ Ico (0:ℝ) 1) (eq : K.curve p = K.curve r) : p = r := K.embedded (show p ∈ Ico (0:ℝ) 1 from ⟨ha.trans l,h.trans_lt hb⟩) hr eq
  rcases hq with ⟨r,u⟩|⟨r,u⟩
  · have eq := inj ⟨r,u.trans_lt (lo.trans (hi.trans hb))⟩ e.symm
    linarith
  rcases u.eq_or_lt with rfl|lt
  · have per : K.curve 1 = K.curve 0 := by simpa using K.periodic 0
    have eq := inj ⟨le_rfl,zero_lt_one⟩ (e.symm.trans per)
    linarith
  have eq := inj ⟨by linarith,lt⟩ e.symm
  linarith
end Tame

end
