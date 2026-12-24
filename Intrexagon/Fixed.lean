module

public import Intrexagon.Tilt

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Horizontal
open Filter Topology Set
noncomputable section

variable {V A B C D : Set Pt} {a b c d : ℝ}

theorem fixed_left (v : Pivot V) (aa : (0,a) ∈ A)
    (mb : Movable B (0,b)) (mc : Movable C (0,c)) (md : Movable D (0,d))
    (ad : a < d) (db : d < b) : Solved V A B C D := by
  obtain ⟨x,⟨hx,xp⟩⟩ := mc.2.exists
  change 0 < x.1 at xp
  have lo : area x (0,d) (0,a) < 0 := by
    simpa [area] using mul_neg_of_pos_of_neg xp (sub_neg.mpr ad)
  have hi : 0 < area x (0,d) (0,b) := by
    simpa [area] using mul_pos xp (sub_pos.mpr db)
  have lim : ∀ᶠ y in 𝓝 ((0,d) : Pt), area x y (0,a) < 0 ∧ 0 < area x y (0,b) :=
    ((area_lim tendsto_const_nhds tendsto_id tendsto_const_nhds).eventually
      (gt_mem_nhds lo)).and
    ((area_lim tendsto_const_nhds tendsto_id tendsto_const_nhds).eventually
      (lt_mem_nhds hi))
  obtain ⟨y,⟨hy,yn⟩,ly,iy⟩ := (md.1.and_eventually lim).exists
  have lim' : ∀ᶠ z in 𝓝 ((0,b) : Pt), y.1 < z.1 ∧ 0 < area x y z :=
    ((continuous_fst.tendsto ((0,b) : Pt)).eventually (lt_mem_nhds yn)).and
    ((area_lim tendsto_const_nhds tendsto_const_nhds tendsto_id).eventually (lt_mem_nhds iy))
  obtain ⟨z,⟨hz,zn⟩,yz,iz⟩ := (mb.1.and_eventually lim').exists
  exact ⟨_,v.initial,_,aa,z,hz,x,hx,y,hy,(at_origin ..).mpr ⟨yz,zn,xp⟩,ly,iz⟩

def Free (A : Set Pt) (x : ℝ) :=
  (∀ r < x, ∃ u ∈ A, r < u.1 ∧ u.1 < x) ∧
  (∀ r > x, ∃ u ∈ A, x < u.1 ∧ u.1 < r)

theorem Movable.free {p : Pt} (m : Movable A p) {U : Set Pt} (hu : U ∈ 𝓝 p) :
    Free (A ∩ U) p.1 := by
  constructor
  · intro r hr
    obtain ⟨y,⟨hy,ny⟩,ym,ry⟩ := (m.1.and_eventually ((eventually_mem_set.mpr hu).and
      ((continuous_fst.tendsto p).eventually (lt_mem_nhds hr)))).exists
    exact ⟨y,⟨hy,ym⟩,ry,ny⟩
  · intro r hr
    obtain ⟨y,⟨hy,py⟩,ym,yr⟩ := (m.2.and_eventually ((eventually_mem_set.mpr hu).and
      ((continuous_fst.tendsto p).eventually (gt_mem_nhds hr)))).exists
    exact ⟨y,⟨hy,ym⟩,py,yr⟩

private theorem sort (aa : (0,a) ∈ A) (bb : (0,b) ∈ B)
    (cc : (0,c) ∈ C) (dd : (0,d) ∈ D)
    (m : rich (Free A 0) (Free B 0) (Free C 0) (Free D 0)) :
    ∃ w ∈ A, ∃ x ∈ B, ∃ y ∈ C, ∃ z ∈ D, z.1 < x.1 ∧ x.1 < w.1 ∧ w.1 < y.1 := by
  rcases m with ⟨ma,mb,mc⟩|⟨ma,mb,md⟩|⟨ma,mc,md⟩|⟨mb,mc,md⟩
  · obtain ⟨y,hy,yp,_⟩ := mc.2 _ one_pos
    obtain ⟨w,hw,wp,wy⟩ := ma.2 _ yp
    obtain ⟨x,hx,xp,xw⟩ := mb.2 _ wp
    exact ⟨_,hw,_,hx,_,hy,_,dd,xp,xw,wy⟩
  · obtain ⟨z,hz,_,zn⟩ := md.1 (-1) (by norm_num)
    obtain ⟨x,hx,zx,xn⟩ := mb.1 _ zn
    obtain ⟨w,hw,xw,wn⟩ := ma.1 _ xn
    exact ⟨_,hw,_,hx,_,cc,_,hz,zx,xw,wn⟩
  · obtain ⟨z,hz,_,zn⟩ := md.1 (-1) (by norm_num)
    obtain ⟨y,hy,yp,_⟩ := mc.2 _ one_pos
    obtain ⟨w,hw,wp,wy⟩ := ma.2 _ yp
    exact ⟨_,hw,_,bb,_,hy,_,hz,zn,wp,wy⟩
  · obtain ⟨z,hz,_,zn⟩ := md.1 (-1) (by norm_num)
    obtain ⟨x,hx,zx,xn⟩ := mb.1 _ zn
    obtain ⟨y,hy,yp,_⟩ := mc.2 _ one_pos
    exact ⟨_,aa,_,hx,_,hy,_,hz,zx,xn,yp⟩

theorem rich.map {p q r s p' q' r' s' : Prop}
    (m : rich p q r s) (fp : p → p') (fq : q → q') (fr : r → r') (fs : s → s') :
    rich p' q' r' s' := by
  unfold rich at *
  tauto

theorem outer (v : Pivot V) (aa : (0,a) ∈ A) (bb : (0,b) ∈ B)
    (cc : (0,c) ∈ C) (dd : (0,d) ∈ D)
    (m : rich (Movable A (0,a)) (Movable B (0,b)) (Movable C (0,c)) (Movable D (0,d)))
    (ac : a < c) (ad : a < d) (cb : c < b) (db : d < b) : Solved V A B C D := by
  obtain ⟨l,al,lcd⟩ := exists_between (lt_min ac ad)
  obtain ⟨r,cdr,rb⟩ := exists_between (max_lt cb db)
  have lu : {u : Pt | u.2 < l} ∈ 𝓝 ((0,a) : Pt) :=
    (continuous_snd.tendsto _).eventually (gt_mem_nhds al)
  have ru : {u : Pt | r < u.2} ∈ 𝓝 ((0,b) : Pt) :=
    (continuous_snd.tendsto _).eventually (lt_mem_nhds rb)
  obtain ⟨lc,ld⟩ := lt_min_iff.mp lcd
  obtain ⟨cr,dr⟩ := max_lt_iff.mp cdr
  have cu : {u : Pt | l < u.2 ∧ u.2 < r} ∈ 𝓝 ((0,c) : Pt) :=
    (continuous_snd.tendsto _).eventually (Ioo_mem_nhds lc cr)
  have du : {u : Pt | l < u.2 ∧ u.2 < r} ∈ 𝓝 ((0,d) : Pt) :=
    (continuous_snd.tendsto _).eventually (Ioo_mem_nhds ld dr)
  obtain ⟨w,⟨hw,wl⟩,x,⟨hx,rx⟩,y,⟨hy,ly,yr⟩,z,⟨hz,lz,zr⟩,zx,xw,wy⟩ :=
    sort (mem_inter aa (mem_of_mem_nhds lu)) (mem_inter bb (mem_of_mem_nhds ru))
      (mem_inter cc (mem_of_mem_nhds cu)) (mem_inter dd (mem_of_mem_nhds du))
      (m.map (fun f => f.free lu) (fun f => f.free ru)
        (fun f => f.free cu) (fun f => f.free du))
  refine ⟨_,v.initial,w,hw,x,hx,y,hy,z,hz,(at_origin ..).mpr ⟨zx,xw,wy⟩,?_,?_⟩
  · unfold area
    linarith only [mul_pos (sub_pos.mpr wy) (sub_pos.mpr (lt_trans wl lz)),
      mul_pos (sub_pos.mpr (zx.trans xw)) (sub_pos.mpr (lt_trans wl ly))]
  · unfold area
    linarith only [mul_pos (sub_pos.mpr (xw.trans wy)) (sub_pos.mpr (lt_trans zr rx)),
      mul_pos (sub_pos.mpr zx) (sub_pos.mpr (lt_trans yr rx))]

end
end Tame.Horizontal

end
