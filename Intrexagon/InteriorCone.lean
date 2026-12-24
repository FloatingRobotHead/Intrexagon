module

public import Intrexagon.LiftMany

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Clear
open Set Filter Topology Metric Flow Turn Stack Engulf
noncomputable section
variable {H A B : Set Z} {u : Z} {a b : ℝ}

theorem frame_step (n : b ≠ 0) (x y : Z)
    (p : (frame a b n y).2 < (frame a b n x).2) :
    let d := (frame a b n x).2 - (frame a b n y).2
    let w := ((frame a b n x).1 - (frame a b n y).1) / d
    y + d • ((a+w,b) : Z) = x := by
  let G := frame a b n
  let d := (G x).2 - (G y).2
  let e := (G x).1 - (G y).1
  have z : d ≠ 0 := (sub_pos.mpr p).ne'
  have k : d * (e/d) = e := mul_div_cancel₀ e z
  change y + d • ((a+e/d,b) : Z) = x
  apply Prod.ext
  · change y.1 + d*(a + e/d) = x.1
    rw [mul_add,k]
    change y.1 + ((b⁻¹*x.2-b⁻¹*y.2)*a+((x.1-(a/b)*x.2)-(y.1-(a/b)*y.2))) = x.1
    simp only [div_eq_mul_inv]
    ring
  change y.2 + (b⁻¹*x.2-b⁻¹*y.2)*b = x.2
  field_simp
  <;> ring

theorem direction_inside (h : (interior H).Nonempty) (u : Z) :
    ∃ a b : ℝ, b ≠ 0 ∧ u + ((a,b) : Z) ∈ interior H := by
  obtain ⟨⟨x,y⟩,m⟩ := h
  have q : ∃ t, t ≠ u.2 ∧ (x,t) ∈ interior H := by
    by_cases e : y = u.2
    · subst y
      have l : ∀ᶠ t in 𝓝 u.2, (x,t) ∈ interior H :=
        (continuous_const.prodMk continuous_id).continuousAt.eventually
          (isOpen_interior.eventually_mem m)
      obtain ⟨a,b,⟨d,p⟩,k⟩ := mem_nhds_iff_exists_Ioo_subset.mp l
      obtain ⟨t,v,w⟩ := exists_between p
      exact ⟨t,v.ne',k ⟨d.trans v,w⟩⟩
    exact ⟨y,e,m⟩
  obtain ⟨t,n,y⟩ := q
  refine ⟨x-u.1,t-u.2,sub_ne_zero.mpr n,?_⟩
  rwa [show u + ((x-u.1,t-u.2) : Z) = (x,t) by
    exact Prod.ext (add_sub_cancel _ _) (add_sub_cancel _ _)]

def Separates (H O : Set Z) (u : Z) : Prop :=
  ∃ r > 0, ∀ A B : Set Z, IsCompact A → IsCompact B → u ∈ A → u ∈ B →
      A ⊆ closedBall u r → B ⊆ closedBall u r → Disjoint A O → B ⊆ H →
      ∃ U, Side U u ∧ A ⊆ closure U ∧ Disjoint B U ∧ B ∩ closure U ⊆ A ∧ A \ B ⊆ U

theorem separates_union {H₁ H₂ : Set Z} (c : Convex ℝ H₁) (d : Convex ℝ H₂)
    (h : (interior H₁ ∩ interior H₂).Nonempty) (u : Z) :
    Separates (H₁ ∪ H₂) (interior H₁ ∪ interior H₂) u := by
  rw [← interior_inter] at h
  obtain ⟨a,b,n,k⟩ := direction_inside h u
  let G := frame a b n
  have near : ∀ᶠ p : Z × ℝ in 𝓝 (u,0), p.1 + ((a+p.2,b) : Z) ∈ interior (H₁ ∩ H₂) := by
    have cg : Continuous (fun p : Z × ℝ => p.1 + ((a+p.2,b) : Z)) := by fun_prop
    apply (cg.tendsto (u,0)).eventually
    simpa only [add_zero] using isOpen_interior.eventually_mem k
  rw [nhds_prod_eq] at near
  obtain ⟨X,x,Y,y,q⟩ := mem_prod_iff.mp near
  obtain ⟨ρ,p,inY⟩ := Metric.mem_nhds_iff.mp y
  have g : ∀ᶠ t in 𝓝 u, (G t).2 ∈ Ioo ((G u).2-1/2) ((G u).2+1/2) :=
    (G.continuous.snd.tendsto _).eventually (Ioo_mem_nhds (by linarith) (by linarith))
  obtain ⟨r,pr,v⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (inter_mem x g)
  refine ⟨r,pr,?_⟩
  intro A B ca cb ma mb sa sb da ib
  have con : Cone (G '' A) (G '' B) ρ⁻¹ := by
    rintro _ ⟨i,mi,rfl⟩ _ ⟨j,mj,rfl⟩
    have hi := disjoint_left.mp da mi
    have hj := ib mj
    by_contra! bad
    let t := (G i).2-(G j).2
    let w := ((G i).1-(G j).1)/t
    have t0 : 0 < t := lt_of_le_of_lt (by positivity) bad
    have t1 : t ≤ 1 := by
      unfold t
      linarith only [(v (sa mi)).2.2,(v (sb mj)).2.1]
    have wY : w ∈ Y := by
      apply inY
      rw [mem_ball,Real.dist_eq,sub_zero]
      unfold w
      rw [abs_div,abs_of_pos t0,div_lt_iff₀ t0]
      exact (inv_mul_lt_iff₀ p).mp bad
    have b0 := q (show (j,w) ∈ X ×ˢ Y from ⟨(v (sb mj)).1,wY⟩)
    have target : j + ((a+w,b) : Z) ∈ interior H₁ ∩ interior H₂ := by
      rw [← interior_inter]
      exact b0
    have it : t ∈ Ioc (0:ℝ) 1 := ⟨t0,t1⟩
    apply hi
    rw [← frame_step (a := a) n i j (sub_pos.mp t0)]
    exact hj.elim (fun y => .inl (c.add_smul_mem_interior y target.1 it))
      (fun y => .inr (d.add_smul_mem_interior y target.2 it))
  obtain ⟨g,b⟩ := con.tight (inv_pos.mpr p).le (lt_add_one _) (ca.image G.continuous) (cb.image G.continuous)
    ⟨_,mem_image_of_mem _ ma⟩ ⟨_,mem_image_of_mem _ mb⟩
  obtain ⟨V,U,z⟩ := Clear.wall b
  have inc : A ⊆ closure U := by
    rw [z.front.co]
    exact fun _ a => disjoint_left.mp z.front.safe a
  refine ⟨U,(z.back.edge _ mb (inc ma)).1,inc,z.back.safe,
    fun i e => (z.back.edge i e.1 e.2).2.1,?_⟩
  intro i e
  by_contra out
  have h : i ∈ closure V := by rw [z.back.co]; exact out
  exact e.2 (z.front.edge _ e.1 h).2.1

theorem tight_hull_side (c : Convex ℝ H) (h : (interior H).Nonempty) (u : Z) :
    Separates H (interior H) u := by
  simpa only [union_self] using separates_union c c (by rwa [inter_self]) u

end
end Tame.Clear

end
