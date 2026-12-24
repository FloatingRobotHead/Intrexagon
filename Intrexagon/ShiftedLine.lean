module

public import Intrexagon.FixedGuards

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Chord Support Placed
noncomputable section

variable {J : Camera} {K : Knot} {p L t a b c u k : ℝ}

theorem Bond.level_marks (f : Bond J K p a c) (y : ordinate J K p c = k) :
    AtPlane (layer J k) K p a (proj J K p c).1 (alt J K p a) ∧
    AtPlane (layer J k) K p c (proj J K p c).1 (alt J K p c) := by
  have x := f.low.mark (f.on.trans y)
  rw [f.same] at x
  exact ⟨x,f.high.mark y⟩

theorem Bond.area_ne (f : Bond J K p a c) (fb : front J K p b)
    (ne : ordinate J K p b ≠ ordinate J K p c) :
    area (J.L ∘ K.curve) (J.Y ∘ K.curve) a b c ≠ 0 := by
  let k := ordinate J K p c
  obtain ⟨x,y⟩ := f.level_marks (rfl : ordinate J K p c = k)
  have nz : (proj (layer J k) K p b).2 ≠ 0 := by
    rw [fb.layer_proj,Prod.snd_sub]
    exact sub_ne_zero.mpr ne
  have e := plane_area x y f.lt.ne nz
  convert e using 1
  simp only [layer,area,Function.comp_apply,sub_apply,
    smul_apply,smul_eq_mul]
  ring

theorem Bond.linear (f : Bond J K p a c) (fb : front J K p b)
    (ne : ordinate J K p b ≠ ordinate J K p c) (fu : front J K p u)
    (col : Chord.t (proj J K p b) (proj J K p u) (proj J K p c) = 0) :
    let k := ordinate J K p c
    let x := (proj J K p c).1
    let m := ((proj J K p b).1 - x) / (ordinate J K p b - k)
    J.X (Placed.ray K p u) = (x-m*k)*J.L (Placed.ray K p u) + m*J.Y (Placed.ray K p u) := by
  intro k x m
  have nz : (proj (layer J k) K p b).2 ≠ 0 := by
    rw [fb.layer_proj,Prod.snd_sub]
    exact sub_ne_zero.mpr ne
  have on : Chord.t (proj (layer J k) K p b) (proj (layer J k) K p u) (x,0) = 0 := by
    rw [← on_proj (f.level_marks (rfl : ordinate J K p c = k)).2,
      fb.layer_proj,fu.layer_proj,f.high.layer_proj]
    simpa only [Chord.t,k,sub_sub_sub_cancel_right] using col
  have w := linear_on (J := layer J k) (K := K) (p := p) (u := u) fu nz on
  rw [fb.layer_proj,Prod.snd_sub,Prod.fst_sub,sub_zero] at w
  change J.X (Placed.ray K p u) = x*J.L (Placed.ray K p u) + m*level J K p k u at w
  rw [level_apply] at w
  rw [w]
  ring

theorem Bond.no_three (f : Bond J K p a c) (av : Avoid J K p p) {E : ℝ → Prop}
    (ne : ordinate J K p b ≠ ordinate J K p c) (fb : front J K p b)
    (a' : TraceOf E a) (b' : TraceOf E b) (c' : TraceOf E c)
    (live : ∀ u, E u → front J K p u)
    (on : ∀ u, E u → Chord.t (proj J K p b) (proj J K p u) (proj J K p c) = 0) : False :=
  av.trace (f.area_ne fb ne) a' b' c' fun u h => f.linear fb ne (live u h) (on u h)

theorem Bond.outside (f : Bond J K p a c) (av : Avoid J K p p)
    (ab : a < b) (bc : b < c) (ne : ordinate J K p b ≠ ordinate J K p c)
    (live : ∀ i ∈ Ioo a c, front J K p i) :
    ∃ x ∈ Ioo a c, Chord.t (proj J K p b) (proj J K p x) (proj J K p c) ≠ 0 := by
  by_contra! all
  obtain ⟨a',b',c'⟩ := trace_between ab bc
  exact f.no_three av ne (live _ ⟨ab,bc⟩) a' b' c' live all

end
end Tame.Level

end
