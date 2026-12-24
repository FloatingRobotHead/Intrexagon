module

public import Intrexagon.SegmentAxis

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Chord Placed Support Section
noncomputable section

variable {a b c d p i j x : ℝ} {J : Camera} {K : Knot} {m : Mode} {V U P Q W : Pt}

theorem two_axes (e : det V W ≠ 0) (h : det W (P-U) = 0) (g : det W (Q-U) = 0)
    (q : det V (P-U) = det V (Q-U)) : P = Q := by
  have x : det V (P-Q) = 0 := by rw [det_sub_target P Q U,q,sub_self]
  have y := (det_shift g P).trans h
  exact sub_eq_zero.mp (by_contra fun n => e (det_chain n (det_rev x) (det_rev y)))

theorem Interlace.short (r : Interlace J K p a b c d) : c < a+1 :=
  r.order.kl.trans (r.order.lp.trans r.order.pi)

theorem Interlace.second_angle (r : Interlace J K p a b c d)
    (w : LineLaw J K p m)
    (o : ¬ Distinguished J K p m (ordinate J K p c)) (mx : x ∈ Ioo a c)
    (pos : 0 < det V (proj J K p x - proj J K p c)) :
    ∃ y ∈ Ioo a c, 0 < det V (proj J K p y - proj J K p c) ∧
      det (proj J K p x - proj J K p c) (proj J K p y - proj J K p c) ≠ 0 := by
  let U := proj J K p c
  let W := proj J K p x - U
  let H := fun i => det V (proj J K p i - U)
  have nz : W ≠ 0 := fun e => pos.ne' (show det V W = 0 by rw [e]; simp [det])
  have g : Continuous (fun P => det V (P-U)) := by unfold det; fun_prop
  have cf : ContinuousOn (proj J K p) (Icc a c) := fun _ q =>
    (view_ct (r.live _ (Icc_subset_Icc_right r.order.kl.le q))).continuousWithinAt
  have ch : ContinuousOn H (Icc a c) := g.comp_continuousOn cf
  have ha : H a = 0 := by simp [H,U,r.first.same,det]
  have hc : H c = 0 := by simp [H,U,det]
  obtain ⟨z,hz,zx⟩ := exists_between (show 0 < H x from pos)
  obtain ⟨i,mi,yi⟩ := intermediate_value_Ioo mx.1.le
    (ch.mono (Icc_subset_Icc_right mx.2.le)) (show z ∈ Ioo (H a) (H x) from ⟨ha ▸ hz,zx⟩)
  obtain ⟨j,mj,yj⟩ := intermediate_value_Ioo' mx.2.le
    (ch.mono (Icc_subset_Icc_left mx.1.le)) (show z ∈ Ioo (H c) (H x) from ⟨hc ▸ hz,zx⟩)
  by_contra! all
  have on {i} (u : i ∈ Ioo a c) (e : H i = z) :
      ∀ᶠ s in 𝓝 i, det W (proj J K p s - U) = 0 := by
    have cc : ContinuousAt H i := g.continuousAt.comp (view_ct (r.inside i u))
    filter_upwards [isOpen_Ioo.mem_nhds u,cc.eventually
      (lt_mem_nhds (show 0 < H i by rwa [e]))] with s q hs
    exact all _ q hs
  have u : i ∈ Ioo a c := ⟨mi.1,mi.2.trans mx.2⟩
  have z' : j ∈ Ioo a c := ⟨mx.1.trans mj.1,mj.2⟩
  have a' := on u yi
  have b' := on z' yj
  have ne := trace_distinct w nz (fun _ => o) (r.inside _ u) (r.inside _ z')
    (mi.2.trans mj.1) (mj.2.trans (r.short.trans (add_lt_add_left mi.1 1)))
    a'.self_of_nhds (trace_here a') (trace_here b')
  exact ne (two_axes pos.ne' a'.self_of_nhds b'.self_of_nhds (yi.trans yj.symm))

theorem Bond.orient_axis (F : Bond J K p a c) (w : LineLaw J K p m) (o : ¬ Distinguished J K p m (ordinate J K p c))
    (ac : a < c) (nz : V ≠ 0) (seg : ∀ᶠ i in 𝓝 b, det V (proj J K p i - U) = 0) :
    ∃ W : Pt, W ≠ 0 ∧ (∀ᶠ i in 𝓝 b, det W (proj J K p i - U) = 0) ∧
      ∃ x ∈ Ioo a c, 0 < det W (proj J K p x - proj J K p c) := by
  obtain ⟨x,mx,ne⟩ := F.outside_ray w ac nz o
  rcases ne.lt_or_gt with k|k
  · have back (A : Pt) : det (-V) A = -det V A := by rw [det_form,det_form V,map_neg]
    refine ⟨-V,neg_ne_zero.mpr nz,seg.mono (fun _ h => ?_),x,mx,?_⟩
    · rwa [back,neg_eq_zero]
    rwa [back,neg_pos]
  exact ⟨V,nz,seg,x,mx,k⟩

end
end Tame.Level

end
