module

public import Intrexagon.CleanSection

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Chord Placed Support Section
noncomputable section

variable {b d p i L R : ℝ} {J : Camera} {K : Knot} {m : Mode} {V W C : Pt}

def PersistentLine (J : Camera) (K : Knot) (p : ℝ) (C : Pt) (d : ℝ) :=
  ∀ i : ℚ, det (proj J K p i-C) (proj J K p d-C) = 0 →
    ∀ᶠ x in 𝓝 d, det (proj J K p i-C) (proj J K p x-C) = 0

theorem view_ct (h : front J K p i) : ContinuousAt (proj J K p) i :=
  (h.near tendsto_const_nhds tendsto_id).2.2

theorem alt_ct (h : front J K p i) : ContinuousAt (alt J K p) i :=
  (h.near tendsto_const_nhds tendsto_id).2.1

theorem persist_direction (J : Camera) (K : Knot) (p : ℝ) (C : Pt) :
    ∀ᶠ d in residual ℝ, front J K p d → PersistentLine J K p C d := by
  let E (i : ℚ) := {x | det (proj J K p i-C) (proj J K p x-C) = 0}
  filter_upwards [eventually_countable_forall.mpr
    (fun i => Generic.persists (isClosed_closure (s := E i)))] with d s fd i h
  filter_upwards [s i (subset_closure (show d ∈ E i from h)),
    (fd.near tendsto_const_nhds tendsto_id).1] with x mx fx
  by_contra n
  have cf : ContinuousAt (fun u => det (proj J K p i-C) (proj J K p u-C)) x := by
    have f := view_ct fx
    unfold det
    fun_prop
  obtain ⟨_,e,b⟩ := ((mem_closure_iff_frequently.mp mx).and_eventually
    (cf.eventually_ne n)).exists
  exact b e

theorem det_rev (g : det V W = 0) : det W V = 0 := by
  rw [det_turn,g,neg_zero]

theorem PersistentLine.follow (s : PersistentLine J K p C d) (fi : front J K p i)
    (ne : proj J K p i ≠ C)
    (tr : TraceOf (fun x => across (proj J K p d-C) C (proj J K p x) = 0) i) :
    TraceOf (fun x => det (proj J K p d-C) (proj J K p x-C) = 0) d := by
  obtain ⟨j,g,b⟩ := tr.rational ((view_ct fi).eventually_ne ne)
  exact trace_here ((s j g).mono fun _ h => det_chain (sub_ne_zero.mpr b) g h)

theorem PersistentLine.free (s : PersistentLine J K p C d)
    (w : LineLaw J K p m)
    (fd : front J K p d) (ne : proj J K p d ≠ C)
    (sep : Distinguished J K p m C.2 → ordinate J K p d ≠ C.2)
    (live : ∀ i ∈ Icc L R, front J K p i)
    (above : ∀ i ∈ Icc L R, alt J K p d < alt J K p i) :
    FreeAt (proj J K p) (Icc L R) C (proj J K p d) := by
  intro i mi e tr
  have f : Bond J K p d i := ⟨fd,live _ mi,e.symm,above _ mi⟩
  have r := s.follow (live _ mi) (e ▸ ne) tr
  have o : det (proj J K p d-C) (proj J K p i-C) = 0 := by rw [e]; simp [det,mul_comm]
  have g := w.traced f (sub_ne_zero.mpr ne) o r (tr.mono fun _ h => det_rev h)
  have y : ordinate J K p d = C.2 := sub_eq_zero.mp g.1
  exact sep (by rw [← y,f.on]; exact g.2) y

theorem Split.pick (s : Split J K p) (fd : front J K p d) (C : Pt)
    {E : ℝ → Prop} (h : ∀ᶠ x in 𝓝 d, E x) :
    ∃ u, E u ∧ front J K p u ∧ proj J K p u ≠ C ∧ PersistentLine J K p C u := by
  obtain ⟨x,n,l⟩ := ((Split.other s fd C).and_eventually
    (h.and (fd.near tendsto_const_nhds tendsto_id).1).eventually_nhds).exists
  have fx := l.self_of_nhds.2
  have g := l.and ((view_ct fx).eventually_ne n)
  obtain ⟨u,⟨⟨e,y⟩,z⟩,b⟩ := mem_closure_iff_nhds.mp
    (dense_of_mem_residual (persist_direction J K p C) x) _ g
  exact ⟨u,e,y,z,b y⟩

end
end Tame.Level

end
