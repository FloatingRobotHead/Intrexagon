module

public import Intrexagon.StraightBox
public import Intrexagon.OrderedHeights
public import Intrexagon.Plane

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.View
open Turn Set Filter Topology PL PlaneSplit Ray
noncomputable section
variable {K : Knot} {t : ℝ} {G : Space ≃ₜ Strip} {n : Space}

theorem box_of_ordered (g : Made G) {V : Set ℝ} (near : V ∈ 𝓝 t)
    (ordered : ∀ x ∈ V, ∀ y ∈ V, x < y → (G (K.curve x)).2 = (G (K.curve y)).2 →
      (G (K.curve x)).1 < (G (K.curve y)).1) : BoxAt K t := by
  obtain ⟨a,b,_,ne,sub⟩ := exists_Icc_mem_subset_of_mem_nhds near
  let J := Icc a b
  let k (i : J) := G (K.curve i)
  let f (i : J) := (k i).2
  let z (i : J) := (k i).1
  let h (i : J) := i.val-t
  have ck : Continuous k := G.continuous.comp (K.continuous.comp continuous_subtype_val)
  have ord (x y : J) (e : f x = f y) : z x ≤ z y ↔ h x ≤ h y := by
    unfold h
    rw [sub_le_sub_iff_right]
    rcases lt_trichotomy x.val y.val with lt|eq|gt
    · exact iff_of_true (ordered x (sub x.property) y (sub y.property) lt e).le lt.le
    · obtain rfl := Subtype.ext eq
      simp
    exact iff_of_false (ordered y (sub y.property) x (sub x.property) gt e.symm).not_ge gt.not_ge
  have : Nonempty J := ⟨⟨t,mem_of_mem_nhds ne⟩⟩
  have d : Vertical.Data f z h :=
    ⟨ck.snd,ck.fst,continuous_subtype_val.sub continuous_const,ord⟩
  obtain ⟨F,u,_,e⟩ := d.approximate
  let v := fun s : ℝ => -(G (K.curve (s+t))).2
  have cv : Continuous v :=
    (G.continuous.comp (K.continuous.comp (continuous_id.add continuous_const))).snd.neg
  obtain ⟨R,r,rule⟩ := Stack.translate v cv
  refine box_of_straight ((g.trans u).trans r) ?_
  filter_upwards [ne] with s hs
  let i : J := ⟨s,hs⟩
  change R (F (z i,f i)) = _
  rw [e,rule]
  simp [v,f,k,h,i]

theorem box_of_omitted (nz : n ≠ 0) (miss : ¬ Directed K t n) : BoxAt K t := by
  obtain ⟨A,up,_⟩ := align (neg_ne_zero.mpr nz)
  have empty : ∀ᶠ z : ℝ × ℝ in 𝓝 (t,t), ¬ (z.1 < z.2 ∧
      ∃ δ : ℝ, 0 < δ ∧ K.curve z.2-K.curve z.1 = δ • n) := not_frequently.mp miss
  obtain ⟨U,hU,W,hW,absent⟩ := mem_nhds_prod_iff.mp empty
  let V := (U ∩ W) ∩ Icc (t-1/4) (t+1/4)
  have nv : V ∈ 𝓝 t := inter_mem (inter_mem hU hW) (Icc_mem_nhds (by linarith) (by linarith))
  refine box_of_ordered (PL.linear A.symm).made nv ?_
  rintro a ⟨⟨au,_⟩,al,_⟩ b ⟨⟨_,bw⟩,_,br⟩ lt eq
  let x := A.symm (K.curve a)
  let y := A.symm (K.curve b)
  change x.2 = y.2 at eq
  change x.1 < y.1
  by_contra! le
  have diff : K.curve b-K.curve a = (x.1-y.1) • n := by
    have same : x - y = (x.1-y.1) • north := by
      apply Prod.ext
      · change x.1-y.1 = (x.1-y.1) * 1
        rw [mul_one]
      change x.2-y.2 = (x.1-y.1) • (0:Z)
      rw [eq,sub_self,smul_zero]
    have p := congrArg A same
    simp only [map_sub,map_smul,x,y,up,A.apply_symm_apply,smul_neg] at p
    exact neg_injective (by rw [neg_sub,p])
  rcases le.eq_or_lt with e|e
  · rw [e,sub_self,zero_smul] at diff
    exact knot_distinct K lt (by linarith) (sub_eq_zero.mp diff).symm
  exact absent (a := (a,b)) ⟨au,bw⟩ ⟨lt,_,sub_pos.mpr e,diff⟩

theorem directed_of_no_box (bad : ¬ BoxAt K t) (nz : n ≠ 0) : Directed K t n :=
  by_contra fun miss => bad (box_of_omitted nz miss)

theorem box_of_planar {L : Form} (nz : L ≠ 0) (h : ∀ᶠ u in 𝓝 t, height K t L u = 0) :
    BoxAt K t := by
  obtain ⟨n,hn⟩ : ∃ n, L n ≠ 0 := by
    by_contra! all
    exact nz (ContinuousLinearMap.ext all)
  by_contra bad
  have dir := directed_of_no_box bad (show n ≠ 0 by rintro rfl; exact hn (map_zero _))
  have q : ∀ᶠ z : ℝ × ℝ in 𝓝 (t,t), height K t L z.1 = 0 ∧ height K t L z.2 = 0 :=
    h.prod_nhds h
  obtain ⟨⟨x,y⟩,⟨_,d,p,e⟩,a,b⟩ := (dir.and_eventually q).exists
  have e' := congrArg L e
  simp only [height,ray,map_sub,map_smul,smul_eq_mul] at a b e'
  exact (mul_ne_zero p.ne' hn) (by linarith)

end
end Tame.View

end
