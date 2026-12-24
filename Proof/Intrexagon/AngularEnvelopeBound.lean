module

public import Intrexagon.AngularScreen

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Angle
open Set Filter Topology Placed Chord Support
noncomputable section

variable {J : Camera} {K : Knot} {p t a b c d i j k x y z u v w r s : ℝ} {D F : Set ℝ}
  {A B : Pt} {C : Set Pt}
open Level Graph
variable {F G : Axis}

def Blocks (F : Axis) (A P : Pt) (w : ℝ) :=
  ∀ B, F.gap B ≤ 0 → P = A + w • (B-A) → B = A

theorem Scene.blocks_other (s : Scene J K t D C p) (h : F.Shows C (proj J K t p))
    (g : F.Curved (proj J K t p)) (a : Bond J K p t j) (d : F.PlacedOn J K t p j 1) :
    ∀ᶠ y in 𝓝 j, ∀ w < factor J K t p y,
      Blocks F (proj J K t p) (proj J K p y) w := by
  have m := angle_higher s.world.faithful s.neg a
  have ct : Tendsto (proj J K t) (𝓝 j) (𝓝 (proj J K t p)) := m.2 ▸ angle_ct m.1
  filter_upwards [ct.eventually (h.rigid s.angle g),d.above a.high a.lt s.neg,
    (a.high.near tendsto_const_nhds tendsto_id).1,(depth_ct J K t).continuousAt.eventually_ne m.1,
    (factor_cont tendsto_const_nhds tendsto_id a.high t).eventually
      (gt_mem_nhds (factor_negative s.neg a.high a.lt))]
    with y r q f b l w u B e k
  apply r q B e w _ u l
  rw [← read s.neg.ne b f,← k]
  exact ⟨rfl,le_rfl⟩

theorem Scene.screen_mate (s : Scene J K t D C p) (b : Bond J K p t j)
    (w : ¬ OrdinaryFull J K p t j) (on : OnCone J K t C j)
    (z : ℝ) (l : z < factor J K t p j) :
    ∃ G : Axis, G.Shows C (proj J K t p) ∧ G.Curved (proj J K t p) ∧
      ∀ᶠ y in 𝓝 t, ∀ x < z, Blocks G (proj J K t p) (proj J K p y) x := by
  have v := angle_higher s.world.faithful s.neg b
  obtain ⟨a,d,σ,g,e,h,q⟩ := WeakWith.test (Or.inl ⟨b,w⟩) s.sel v
  have n : σ ≠ 0 := by rcases e with rfl|rfl <;> norm_num
  let G : Axis := ⟨a,d,g,σ,h.nz,n⟩
  have u : G.Shows C (proj J K t p) := h
  have k := (q.behavior s.sel v h n).1
  rw [proj_look] at k
  have r : G.Curved (proj J K t p) := k
  have c : Tendsto (proj J K t) (𝓝 j) (𝓝 (proj J K t p)) := v.2 ▸ angle_ct v.1
  have cf := factor_cont tendsto_const_nhds tendsto_id b.high t
  have f : ∀ᶠ i in 𝓝 j, ∀ B, G.gap B ≤ 0 → ∀ x < z,
      G.Lower (proj J K t p + x • (B-proj J K t p)) (proj J K p i) → B = proj J K t p := by
    filter_upwards [c.eventually (u.rigid s.angle r),cf.eventually (lt_mem_nhds l),
      cf.eventually (gt_mem_nhds (factor_negative s.neg b.high b.lt)),
      (GraphAt.on_cone h v).mp on,(depth_ct J K t).continuousAt.eventually_ne v.1,
      (b.high.near tendsto_const_nhds tendsto_id).1] with i h lt neg k e d B m x xz g
    rw [read s.neg.ne e d] at g
    rw [proj_look] at k
    exact h ((G.gap_zero _).mpr k).ge B m x _ (xz.trans lt) neg g
  refine ⟨G,u,r,?_⟩
  filter_upwards [u.screen s.sel.cover v b s.mem q f] with y ⟨i,e,l⟩ x xz B m k
  rw [k] at l
  exact e B m x xz l

theorem Scene.blocks_tip (s : Scene J K t D C p) (h : F.Shows C (proj J K t p))
    (g : F.Curved (proj J K t p)) (b : Bond J K p t i)
    (cf : ∃ᶠ k in 𝓝 t, Bond J K p t k ∧ ¬ OrdinaryFull J K p t k ∧ OnCone J K t C k) :
    ∀ᶠ r : ℝ × Pt × ℝ in 𝓝 (t,proj J K t p,factor J K t p i),
      F.gap r.2.1 ≤ 0 → proj J K p r.1 = proj J K t p + r.2.2 • (r.2.1 - proj J K t p) →
      r.2.1 = proj J K t p := by
  have f := factor_cont tendsto_const_nhds tendsto_id (faces.mpr s.neg) t
  have lt : factor J K t p i < factor J K t p t := factor_lt s.neg b.low b.high b.lt
  obtain ⟨k,⟨d,u,v⟩,l⟩ := (cf.and_eventually (f.eventually (lt_mem_nhds lt))).exists
  obtain ⟨z,e,pz⟩ := exists_between l
  obtain ⟨G,k,c,w⟩ := s.screen_mate d u v z pz
  have r := h.compatible k (h.curved k s.angle g c) s.angle
  rw [nhds_prod_eq,nhds_prod_eq]
  apply (w.prod_mk (r.prod_mk (eventually_mem_set.mpr (gt_mem_nhds e)))).mono
  exact fun x a m => a.1 _ a.2.2 _ (a.2.1 m).1

end
end Tame.Angle

end
