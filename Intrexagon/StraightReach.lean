module

public import Intrexagon.FootPoint

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Chord Placed Support Section
noncomputable section

variable {a b c d p i j x h u : ℝ} {J : Camera} {K : Knot} {m : Mode} {V : Pt}

def Reaches (J : Camera) (K : Knot) (p a c h : ℝ) (V : Pt) :=
  ∀ᶠ P in 𝓝 (proj J K p c), det V (P-proj J K p c) = 0 →
    ∃ i ∈ Ioo a c, h < alt J K p i ∧ proj J K p i = P

theorem Interlace.reaches (r : Interlace J K p a b c d)
    (w : LineLaw J K p m)
    (o : ¬ Distinguished J K p m (ordinate J K p c)) (e : proj J K p b = proj J K p c)
    (hb : h < alt J K p b) (nz : V ≠ 0)
    (seg : ∀ᶠ i in 𝓝 b, det V (proj J K p i - proj J K p b) = 0) :
    Reaches J K p a c h V := by
  have g := seg.and (((alt_ct r.second.high).eventually (lt_mem_nhds hb)).and
    (eventually_mem_set.mpr (Ioo_mem_nhds r.order.ij r.order.jk)))
  obtain ⟨L,R,lr,mem,inn⟩ := exists_Icc_mem_subset_of_mem_nhds g
  have al := (inn (left_mem_Icc.mpr (lr.1.trans lr.2))).2.2.1
  have rc := (inn (right_mem_Icc.mpr (lr.1.trans lr.2))).2.2.2
  have ob : ¬ Distinguished J K p m (ordinate J K p b) := by
    unfold ordinate; rwa [e]
  have s := segment_cover w nz ob (Icc_mem_nhds_iff.mp mem)
    (rc.trans (r.short.trans (add_lt_add_left al 1)))
    (fun _ mi => r.inside _ (inn mi).2.2) (fun _ mi => (inn mi).1)
  rw [e] at s
  filter_upwards [s] with P f y
  obtain ⟨i,mi,z⟩ := f y
  exact ⟨i,(inn mi).2.2,(inn mi).2.1,z⟩

theorem Reaches.landing (r : Reaches J K p a c h V) (fd : front J K p d)
    (e : proj J K p d = proj J K p c)
    (hx : 0 < det V (proj J K p x - proj J K p c))
    (s : safe (alt J K p c) (alt J K p d) h u) :
    ∀ᶠ j in 𝓝 d, 0 < det V (proj J K p j-proj J K p c) →
      det (proj J K p x-proj J K p c) (proj J K p j-proj J K p c) ≠ 0 →
      ∃ i ∈ Ioo a c, i ≠ x ∧ Over J K p i x c j := by
  let C := proj J K p c
  let X := proj J K p x
  let q := Section.weight V C X u
  have cp : Tendsto (proj J K p) (𝓝 d) (𝓝 C) := by
    unfold C; rw [← e]; exact (view_ct fd).tendsto
  have f : Tendsto (fun j => q (proj J K p j)) (𝓝 d) (𝓝 0) := by
    have v := ((weight_continuous V C X u).tendsto C).comp cp
    rw [weight_zero] at v
    exact v
  have l : Tendsto (fun j => interceptAt V C X u (proj J K p j)) (𝓝 d) (𝓝 C) := by
    have v := (intercept_ct V C X u).tendsto.comp cp
    rw [intercept_zero] at v
    exact v
  have a := ((alt_ct fd).tendsto.const_mul u).add_const ((1-u)*alt J K p c)
  have b := ((tendsto_const_nhds (x := (1:ℝ))).sub f).mul_const h
  have z := b.add (f.mul_const (alt J K p x))
  have g := a.eventually_lt z (by simpa using s.2.2)
  filter_upwards [l.eventually r,f.eventually (gt_mem_nhds (zero_lt_one : (0:ℝ)<1)),g]
    with j reach m y pos ne
  have good := weight_pos s.1 hx pos
  have on := foot_on V C X (proj J K p j) u hx.ne'
  obtain ⟨i,mi,high,eq⟩ := reach on
  have nx : i ≠ x := by
    rintro rfl
    rw [← eq] at on
    exact hx.ne' on
  have z := foot_meets C X (proj J K p j) u m
  change Meet (interceptAt V C X u (proj J K p j)) X C _ _ _ at z
  rw [← eq] at z
  exact ⟨i,mi,nx,z.cross ⟨good,m⟩ ⟨s.1,s.2.1⟩ ne
    (y.trans (add_lt_add_left (mul_lt_mul_of_pos_left high (sub_pos.mpr m)) _))⟩

end
end Tame.Level

end
