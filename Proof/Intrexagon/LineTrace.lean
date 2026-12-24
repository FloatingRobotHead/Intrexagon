module

public import Intrexagon.ListedLines

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Chord Placed Support
noncomputable section

variable {X L Y : ℝ → ℝ} {a b c p t i : ℝ} {J : Camera} {K : Knot}
  {m : Mode} {V U W : Pt} {E : ℝ → Prop}

theorem det_chain (nz : V ≠ 0) (h : det V U = 0) (g : det V W = 0) :
    det U W = 0 := by
  have e := expand_det V U W
  rw [h,g,zero_smul,zero_smul,add_zero] at e
  exact (smul_eq_zero.mp e).resolve_right nz

theorem Split.other (s : Split J K p) (fa : front J K p a) (P : Pt) :
    ∃ᶠ u in 𝓝 a, proj J K p u ≠ P := by
  by_contra bad
  have e : ∀ᶠ u in 𝓝 a, proj J K p u = P := by simpa using not_frequently.mp bad
  obtain ⟨l,r,⟨la,ar⟩,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (e.and (fa.near tendsto_const_nhds tendsto_id).1)
  obtain ⟨i,li,ir⟩ := exists_rat_btwn (la.trans ar)
  obtain ⟨j,ij,jr⟩ := exists_rat_btwn (lt_min ir (lt_add_one (i:ℝ)))
  obtain ⟨a,fi⟩ := sub ⟨li,ir⟩
  obtain ⟨b,fj⟩ := sub ⟨li.trans ij,(lt_min_iff.mp jr).1⟩
  exact s i j ij (lt_min_iff.mp jr).2 fi fj (a.trans b.symm)

theorem TraceOf.another (r : TraceOf E a) (s : Split J K p)
    (live : ∀ i, E i → front J K p i) (P : Pt) :
    ∃ b, E b ∧ TraceOf E b ∧ proj J K p b ≠ P := by
  obtain ⟨i,h⟩ := Frequently.exists r
  obtain ⟨b,ne,f⟩ := ((Split.other s (live _ h.self_of_nhds) P).and_eventually h.eventually_nhds).exists
  exact ⟨b,f.self_of_nhds,trace_here f,ne⟩

theorem det_horizontal (vx : V.1 ≠ 0) (vy : V.2 = 0) (h : det V U = 0) : U.2 = 0 :=
  (mul_eq_zero.mp (by simpa only [det,vy,zero_mul,sub_zero] using h :
    V.1*U.2 = 0)).resolve_left vx

theorem Bond.traces (f : Bond J K p a c) (ff : Faithful J) (av : Avoid J K p p) (h : Listed J K p m)
    (nz : V ≠ 0)
    (a' : TraceOf (fun i => det V (proj J K p i - proj J K p c) = 0) a)
    (c' : TraceOf (fun i => det V (proj J K p i - proj J K p c) = 0) c) :
    V.2 = 0 ∧ Distinguished J K p m (ordinate J K p c) := by
  have e : V.2 = 0 := by
    by_contra n
    have r := a'.and' (f.low.near tendsto_const_nhds tendsto_id).1
    have w := c'.and' (f.high.near tendsto_const_nhds tendsto_id).1
    obtain ⟨b,⟨hb,fb⟩,b',off⟩ := r.another (h.split ff) (fun _ g => g.2)
      (proj J K p c)
    have ne : ordinate J K p b ≠ ordinate J K p c := by
      intro q
      apply off
      apply Prod.ext _ q
      apply sub_eq_zero.mp
      exact (mul_eq_zero.mp (show V.2 * ((proj J K p b).1 - (proj J K p c).1) = 0 from
        (sub_eq_zero.mp hb).symm.trans (by rw [Prod.snd_sub,show (proj J K p b).2 =
          (proj J K p c).2 from q,sub_self,mul_zero]))).resolve_left n
    exact f.no_three av ne fb r b' w (fun _ z => z.2) (fun _ z => det_chain nz hb z.1)
  have x : V.1 ≠ 0 := fun u => nz (Prod.ext u e)
  exact ⟨e,h.flat_level f (a'.mono fun _ z => sub_eq_zero.mp (det_horizontal x e z))
    (c'.mono fun _ z => sub_eq_zero.mp (det_horizontal x e z)) rfl⟩

end
end Tame.Level

end
