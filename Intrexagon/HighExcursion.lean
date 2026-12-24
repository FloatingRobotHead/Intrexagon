module

public import Intrexagon.MiddleData

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

variable {J : Camera} {K : Knot} {p t a b c d u k x l r h : ℝ} {s : Bool} {m : Mode} {g : ℝ → ℝ}

theorem excursion_window (cg : Continuous g) (e : g a = 0) (n : g b ≤ 0)
    (x0 : x ∈ Ioo a b) (g0 : 0 < g x) :
    ∃ l r, a ≤ l ∧ l < r ∧ r ≤ b ∧ g l = 0 ∧ g r = 0 ∧ ∀ y ∈ Ioo l r, 0 < g y := by
  have z := isClosed_eq cg (continuous_const (y := (0:ℝ)))
  obtain ⟨l,⟨⟨al,lx⟩,gl⟩,last⟩ := (isCompact_Icc.inter_right z).exists_isGreatest
    (show (Icc a x ∩ {y | g y = 0}).Nonempty from ⟨a,⟨le_rfl,x0.1.le⟩,e⟩)
  obtain ⟨r,⟨⟨xr,rb⟩,gr⟩,first⟩ := (isCompact_Icc.inter_right z).exists_isLeast
    (show (Icc x b ∩ {y | g y = 0}).Nonempty from
      (intermediate_value_Icc' x0.2.le cg.continuousOn (show (0:ℝ) ∈ Icc (g b) (g x)
        from ⟨n,g0.le⟩)).imp fun _ m => m)
  have ll : l < x := lx.lt_of_ne (by rintro rfl; exact g0.ne' gl)
  refine ⟨l,r,al,ll.trans_le xr,rb,gl,gr,?_⟩
  intro y my
  by_contra! w
  rcases le_total y x with v|v
  · obtain ⟨u,⟨yu,ux⟩,gu⟩ := intermediate_value_Icc v cg.continuousOn
      (show (0:ℝ) ∈ Icc (g y) (g x) from ⟨w,g0.le⟩)
    exact (my.1.trans_le yu).not_ge (last ⟨⟨(al.trans my.1.le).trans yu,ux⟩,gu⟩)
  obtain ⟨u,⟨xu,uy⟩,gu⟩ := intermediate_value_Icc' v cg.continuousOn
    (show (0:ℝ) ∈ Icc (g y) (g x) from ⟨w,g0.le⟩)
  exact (uy.trans_lt my.2).not_ge (first ⟨⟨xu,uy.trans (my.2.le.trans rb)⟩,gu⟩)

theorem excursion_off (v : Survey J K p t m)
    (live : ∀ y ∈ Icc h t, front J K p y) (short : t < h+1)
    (e : ordinate J K p h = k) (n : ordinate J K p t ≠ k)
    (w : orients s (level J K p k) t ≤ 0)
    (x0 : x ∈ Ioo h t) (g0 : 0 < orients s (level J K p k) x) :
    ∃ y ∈ Ioo h t, 0 < orients s (level J K p k) y ∧
      Chord.t (proj J K p h) (proj J K p y) (proj J K p t) ≠ 0 := by
  have ht := x0.1.trans x0.2
  have z := (orients_zero s _ h).mpr ((live h (left_mem_Icc.mpr ht.le)).level_iff.mpr e)
  have cg : Continuous (orients s (level J K p k)) := by
    have cc : Continuous (level J K p k) := continuous_signal _ _ _
    cases s <;> first | exact cc | exact cc.neg
  obtain ⟨l,r,hl,lr,rt,gl,gr,pos⟩ := excursion_window cg z w x0 g0
  by_contra! all
  let A := proj J K p h
  let B := proj J K p t
  have ne : A.2 ≠ B.2 := e.trans_ne n.symm
  have off : (A-B).2 ≠ 0 := sub_ne_zero.mpr ne
  have nz : A-B ≠ 0 := fun y => off (congrArg Prod.snd y)
  have o (y) (my : y ∈ Ioo l r) : Chord.t A (proj J K p y) B = 0 :=
    all y ⟨hl.trans_lt my.1,my.2.trans_le rt⟩ (pos y my)
  have cf (y) (my : y ∈ Icc l r) := live y (Icc_subset_Icc hl rt my)
  have on (y) (my : y ∈ Icc l r) : Chord.t A (proj J K p y) B = 0 := by
    have c := (line_continuous A B).continuousAt.comp (view_ct (cf y my))
    by_contra n'
    obtain ⟨u,a,g⟩ := (Frequently.and_eventually
      (show ∃ᶠ u in 𝓝 y, u ∈ Ioo l r from mem_closure_iff_frequently.mp
        (by rwa [closure_Ioo lr.ne])) (c.eventually_ne n')).exists
    exact g (o u a)
  have inj := line_inj (U := B) (v.reg.lines v.list) nz (fun v => (off v).elim) lr
    (rt.trans_lt (short.trans_le (add_le_add_left hl _))) cf on
  have at0 (y) (my : y ∈ Icc l r) (d : orients s (level J K p k) y = 0) :
      proj J K p y = A :=
    same_on_line (on _ my) (((cf y my).level_iff.mp ((orients_zero _ _ _).mp d)).trans e.symm) ne
  have ml := left_mem_Icc.mpr lr.le
  have mr := right_mem_Icc.mpr lr.le
  exact lr.ne (inj ml mr ((at0 _ ml gl).trans (at0 _ mr gr).symm))

end
end Tame.Level

end
