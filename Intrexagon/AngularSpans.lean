module

public import Intrexagon.AngularQuiet

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Angle
open Set Filter Topology Placed Chord Support
noncomputable section

variable {J : Camera} {K : Knot} {p t a b c d i j k x y z u v w r s L : ℝ} {D E V : Set ℝ}
  {A B : Pt} {C H : Set Pt}
open Graph Level

theorem Scene.spanning (s : Scene J K t D C p) (h : Convex ℝ H) (a : proj J K t p ∈ H)
    (hit : ∀ᶠ B in 𝓝[C] (proj J K t p), ∃ c : ℝ, c ≠ 0 ∧
      proj J K t p + c • (B-proj J K t p) ∈ H) : (interior H).Nonempty := by
  obtain ⟨V,o,e,q⟩ := mem_nhdsWithin.mp hit
  obtain ⟨U,l,_,r⟩ := s.view.rich V o ⟨_,e,s.angle⟩
  obtain ⟨X,x,Y,y,z⟩ := r.pair s.view.faithful (proj J K t p)
  obtain ⟨c,na,u⟩ := q (l x)
  obtain ⟨b,nb,v⟩ := q (l y)
  refine Section.triangle h a u v ?_
  convert mul_ne_zero (mul_ne_zero na nb) z using 1
  simp only [det,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]; ring

theorem Scene.thick (s : Scene J K t D C p)
    (m : SameAngle J K t p i) (f : front J K p i)
    (h : Convex ℝ H) (g : ∀ᶠ x in 𝓝 i, proj J K p x ∈ H) :
    (interior H).Nonempty := by
  have hit : ∀ᶠ B in 𝓝[C] (proj J K t p), ∃ a : ℝ, a ≠ 0 ∧
      proj J K t p + a • (B-proj J K t p) ∈ H := by
    filter_upwards [s.sel.cover.others m (inter_mem g (f.near tendsto_const_nhds tendsto_id).1)]
      with B ⟨x,⟨u,v⟩,d,k⟩
    exact ⟨factor J K t p x,mul_ne_zero d v.pos.ne',by rw [← k,← read s.neg.ne d v]; exact u⟩
  have e := (m.central s.neg f).2.trans (center s.neg)
  exact s.spanning h (e ▸ g.self_of_nhds) hit

theorem Scene.protect (s : Scene J K t D C p)
    (a : Bond J K p t i) (b : Bond J K p i j)
    (m : j ∈ Ioo x y) (u : CoveredSide J K p (Icc x y) E)
    (e : E ∈ 𝓝[>] i ∨ E ∈ 𝓝[<] i) :
    Protected J K p i j := by
  obtain ⟨r,s₀,z⟩ := exists_between b.lt
  have w : ∀ᶠ k in 𝓝 j, k ∈ Ioo x y ∧ r < alt J K p k :=
    (eventually_mem_set.mpr (isOpen_Ioo.mem_nhds m)).and ((alt_ct b.high).eventually (lt_mem_nhds z))
  obtain ⟨v,q,_,mem,l⟩ := exists_Icc_mem_subset_of_mem_nhds w
  have ⟨vj,jq⟩ := Icc_mem_nhds_iff.mp mem
  have g : ∀ᶠ k in 𝓝 j, proj J K p k ∈ body J K p v q :=
    (eventually_mem_set.mpr mem).mono fun _ p => in_body _ _ _ p
  have f := angle_higher s.world.faithful s.neg
    (show Bond J K p t j from ⟨a.low,b.high,a.same.trans b.same,a.lt.trans b.lt⟩)
  refine ⟨_,convex_convexHull ℝ _,s.thick f b.high (convex_convexHull ℝ _) g,g,?_⟩
  have safe : ∀ᶠ k in 𝓝 i, k ∈ E → proj J K p k ∉ interior (body J K p v q) := by
    filter_upwards [(alt_ct b.low).eventually (gt_mem_nhds s₀)] with k l' h
    exact u _ _ (vj.trans jq) (fun _ y => Ioo_subset_Icc_self (l y).1) k h
      (fun _ y => l'.trans (l y).2)
  exact e.imp (fun m => (eventually_mem_set.mpr m).mp (safe.filter_mono nhdsWithin_le_nhds))
    (fun m => (eventually_mem_set.mpr m).mp (safe.filter_mono nhdsWithin_le_nhds))

end
end Tame.Angle

end
