module

public import Intrexagon.Consequences.Ear
public import Intrexagon.Consequences.Heights

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace IndependentIntrexagon.Direct
open Set PairArc
noncomputable section
def hom (F : Space ≃ᵃ[ℝ] Space) : Space ≃ₜ Space :=
  ⟨F.toEquiv,F.continuous_of_finiteDimensional,F.symm.continuous_of_finiteDimensional⟩

lemma coordsInv (x : E) : coordinates.symm x = !₂[x.1,x.2.re,x.2.im] := rfl
lemma roof_image : coordinates.symm '' range ridge = L X Y ∪ L Y Z := by
  ext p
  constructor
  · rintro ⟨_,⟨t,rfl⟩,rfl⟩
    rcases le_total (2*t.val) (2-2*t.val) with e|e
    · left
      refine ⟨2*t.val,⟨by linarith [t.property.1],by linarith⟩,?_⟩
      ext i; fin_cases i <;> simp [coordsInv,ridge,roof,min_eq_left e,X,Y,edge,Matrix.cons_val] <;> ring
    right
    refine ⟨2*t.val-1,⟨by linarith,by linarith [t.property.2]⟩,?_⟩
    ext i; fin_cases i <;> simp [coordsInv,ridge,roof,min_eq_right e,Y,Z,edge,Matrix.cons_val] <;> ring
  rintro (⟨s,⟨l,h⟩,rfl⟩|⟨s,⟨l,h⟩,rfl⟩)
  · refine ⟨_,⟨⟨s/2,by constructor <;> linarith⟩,rfl⟩,?_⟩
    have e : 2*(s/2) ≤ 2-2*(s/2) := by linarith
    ext i; fin_cases i <;> simp [coordsInv,ridge,roof,min_eq_left e,X,Y,edge,Matrix.cons_val] <;> ring
  refine ⟨_,⟨⟨(1+s)/2,by constructor <;> linarith⟩,rfl⟩,?_⟩
  have e : 2-2*((1+s)/2) ≤ 2*((1+s)/2) := by linarith
  ext i; fin_cases i <;> simp [coordsInv,ridge,roof,min_eq_right e,Y,Z,edge,Matrix.cons_val] <;> ring

lemma base_image : coordinates.symm '' range base = L X Z := by
  ext p
  constructor
  · rintro ⟨_,⟨t,rfl⟩,rfl⟩
    refine ⟨_,t.property,?_⟩
    ext i; fin_cases i <;> simp [coordsInv,base,X,Z,edge,Matrix.cons_val]
  rintro ⟨s,h,rfl⟩
  refine ⟨_,⟨⟨s,h⟩,rfl⟩,?_⟩
  ext i; fin_cases i <;> simp [coordsInv,base,X,Z,edge,Matrix.cons_val]

lemma ear {A B C D : Space} (b : Basis4 A B C D) (S : Set Space) (c : IsCompact S)
    (free : ∀ p ∈ S, p ∈ T A B C → p=A ∨ p=C)
    (done : Easy (L A C ∪ S)) : Easy ((L A B ∪ L B C) ∪ S) := by
  obtain ⟨F,rfl,rfl,rfl,rfl⟩ := chartEquiv b
  let H := coordinates.symm.trans (hom F)
  have one : H '' range ridge = L (F X) (F Y) ∪ L (F Y) (F Z) := by
    change (F ∘ coordinates.symm) '' _ = _
    rw [image_comp,roof_image,image_union,LE,LE]
  have two : H '' range base = L (F X) (F Z) := by
    change (F ∘ coordinates.symm) '' _ = _
    rw [image_comp,base_image,LE]
  have fr (t : Time) (h : ℝ) (lo : 0 ≤ h) (hi : h ≤ roof t)
      (mem : (h,(t.val:ℂ)) ∈ H.symm '' S) : roof t = 0 := by
    obtain ⟨p,hp,ep⟩ := mem
    have eq := (H.symm_apply_eq.mp ep)
    have a := (le_min_iff.mp hi).1
    have d := (le_min_iff.mp hi).2
    have ht : p ∈ T (F X) (F Y) (F Z) := by
      refine ⟨1-t.val-h/2,h,t.val-h/2,by linarith,lo,by linarith,by ring,?_⟩
      rw [eq]
      change F !₂[h,t.val,0] = _
      have e : (!₂[h,t.val,0] : Space) = (1-t.val-h/2) • X + h • Y + (t.val-h/2) • Z := by
        ext i; fin_cases i <;> simp [X,Y,Z,Matrix.cons_val] <;> ring
      rw [e,affine_formula F,affine_formula F X,affine_formula F Y,affine_formula F Z]
      simp only [map_add,map_smul]; module
    rw [eq] at hp ht
    rcases free _ hp ht with e|e
    · have z : t.val = 0 := congrArg (fun q : Space => q 1) (F.injective e)
      norm_num [roof,z]
    have z : t.val = 1 := congrArg (fun q : Space => q 1) (F.injective e)
    norm_num [roof,z]
  obtain ⟨G,g⟩ := dropRoof _ (c.image H.symm.continuous) fr
  obtain ⟨K,k⟩ := done
  refine ⟨H.symm.trans (G.trans (H.trans K)),?_⟩
  change (K ∘ H ∘ G ∘ H.symm) '' _ = _
  rw [← one,image_comp,image_comp,image_comp,image_union,show H.symm '' (H '' range ridge) = range ridge from H.toEquiv.symm_image_image _,g,image_union,two,show H '' (H.symm '' S) = S from H.toEquiv.image_symm_image _,k]

-- Use the very same order extension as for an empty ear. In each vertical
-- fiber send the base and the roof to the lower and upper semicircles.
def rescale : E ≃ₜ E where
  toFun x := (2*x.2.re-1,⟨x.1,x.2.im⟩)
  invFun x := (x.2.re,⟨(x.1+1)/2,x.2.im⟩)
  left_inv := by rintro ⟨x,⟨y,z⟩⟩; simp
  right_inv := by rintro ⟨x,⟨y,z⟩⟩; simp; ring
  continuous_toFun := by simp only [Complex.mk_eq_add_mul_I]; fun_prop
  continuous_invFun := by simp only [Complex.mk_eq_add_mul_I]; fun_prop

lemma round_roof : ∃ F : E ≃ₜ E, F '' (range ridge ∪ range base) = coordinates '' roundCircle := by
  let R (t : Time) := Real.sqrt (1-(2*t.val-1)^2)
  let u : Time ⊕ Time → E := Sum.elim ridge base
  let v : Time ⊕ Time → E := Sum.elim (fun t => (R t,t.val)) (fun t => (-R t,t.val))
  have cu : Continuous u := continuous_sum_dom.mpr
    ⟨by change Continuous ridge; unfold ridge roof; fun_prop, by change Continuous base; unfold base; fun_prop⟩
  have cv : Continuous v := by
    apply continuous_sum_dom.mpr; simp only [v,Sum.elim_inl,Sum.elim_inr,Function.comp_def,R]
    constructor <;> fun_prop
  have cmp (t : Time) : roof t ≤ 0 ↔ R t ≤ -R t := by
    have l := t.property.1
    have h := t.property.2
    rw [show R t ≤ -R t ↔ R t ≤ 0 by constructor <;> intro <;> linarith,
      show R t ≤ 0 ↔ R t = 0 from ⟨fun h => le_antisymm h (Real.sqrt_nonneg _),fun h => h.le⟩]
    unfold R; rw [Real.sqrt_eq_zero']
 
    unfold roof
    rw [min_le_iff]
    constructor
    · rintro (a|a) <;> nlinarith
    intro a; by_contra! d; nlinarith [mul_pos d.1 d.2]
  have ord (x y) (e : (u x).2 = (u y).2) : (u x).1 ≤ (u y).1 ↔ (v x).1 ≤ (v y).1 := by
    rcases x with t|t <;> rcases y with r|r <;>
      have tr : t = r := Subtype.ext (Complex.ofReal_injective e) <;> subst r
    · simp
    · exact cmp t
    · have a : 0 ≤ roof t := le_min (by linarith [t.property.1]) (by linarith [t.property.2])
      exact iff_of_true a (neg_le_self (Real.sqrt_nonneg _))
    simp
  obtain ⟨H,h⟩ := slide u v cu cv (by intro x; cases x <;> rfl) ord
  refine ⟨H.trans rescale,?_⟩
  change (rescale ∘ H) '' _ = _
  rw [image_comp,← Sum.elim_range,h,coordinates_circle]
  ext x
  constructor
  · rintro ⟨_,⟨t,rfl⟩,rfl⟩
    rcases t with t|t
    · exact ⟨⟨show -1 ≤ 2*t.val-1 by linarith [t.property.1],show 2*t.val-1 ≤ 1 by linarith [t.property.2]⟩,Or.inl rfl⟩
    exact ⟨⟨show -1 ≤ 2*t.val-1 by linarith [t.property.1],show 2*t.val-1 ≤ 1 by linarith [t.property.2]⟩,
      Or.inr (by change ((-R t : ℝ) : ℂ) = -(R t : ℂ); simp)⟩
  rcases x with ⟨x,z⟩; rintro ⟨⟨l,hx⟩,hz⟩
  change -1 ≤ x at l
  change x ≤ 1 at hx
  let t : Time := ⟨(x+1)/2,by constructor <;> linarith⟩
  have e : 2*t.val-1 = x := by dsimp [t]; ring
  change z = (Real.sqrt (1-x^2) : ℂ) ∨ z = -(Real.sqrt (1-x^2) : ℂ) at hz
  rcases hz with rfl|rfl
  · refine ⟨_,⟨Sum.inl t,rfl⟩,?_⟩
    change (2*t.val-1,(R t : ℂ)) = _
    rw [e]; simp [R,e]
  refine ⟨_,⟨Sum.inr t,rfl⟩,?_⟩
  change (2*t.val-1,((-R t : ℝ) : ℂ)) = _
  rw [e]; simp [R,e]

lemma tri {A B C D : Space} (b : Basis4 A B C D) : Easy (L A B ∪ L B C ∪ L C A) := by
  obtain ⟨F,rfl,rfl,rfl,rfl⟩ := chartEquiv b
  obtain ⟨J,h⟩ := round_roof
  have e : L (F Z) (F X) = L (F X) (F Z) := Lrev _ _
  let G := coordinates.symm.trans (hom F)
  have g : G '' (range ridge ∪ range base) = L (F X) (F Y) ∪ L (F Y) (F Z) ∪ L (F Z) (F X) := by
    change (F ∘ coordinates.symm) '' _ = _
    rw [image_comp,image_union,roof_image,base_image,image_union,image_union,LE,LE,LE,e]
  refine ⟨G.symm.trans (J.trans coordinates.symm),?_⟩
  change (coordinates.symm ∘ J ∘ G.symm) '' _ = _
  rw [← g,image_comp,image_comp,show G.symm '' (G '' _) = _ from G.toEquiv.symm_image_image _,h]
  exact coordinates.toEquiv.symm_image_image _
end
end IndependentIntrexagon.Direct

end
