module

public import Intrexagon.NudgeChord

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Chord Placed Support Section
noncomputable section

def body (J : Camera) (K : Knot) (p L R : ℝ) :=
  convexHull ℝ (proj J K p '' Icc L R)

def SeparateLevels (J : Camera) (K : Knot) (p : ℝ) (m : Mode) (c d : ℝ) :=
  Distinguished J K p m (ordinate J K p c) → ordinate J K p d ≠ ordinate J K p c

variable {a c d p i j L R h : ℝ} {J : Camera} {K : Knot} {m : Mode}

theorem SeparateLevels.near (s : SeparateLevels J K p m c d) (fd : front J K p d) :
    ∀ᶠ u in 𝓝 d, SeparateLevels J K p m c u := by
  by_cases e : Distinguished J K p m (ordinate J K p c)
  · have v : ContinuousAt (ordinate J K p) d := (view_ct fd).snd
    exact (v.eventually_ne (s e)).mono fun _ q _ => q
  exact Eventually.of_forall fun _ h => (e h).elim

theorem Bond.low_hit (F : Bond J K p a c) (all : OrdinaryFull J K p a c)
    (w : LineLaw J K p m)
    (la : a ≤ L) (lr : L < R) (rc : R ≤ c) (cd : c < d) (dp : d < p) (pa : p < a+1)
    (live : ∀ i ∈ Icc L R, front J K p i) (fd : front J K p d)
    (high : ∀ i ∈ Icc L R, h < alt J K p i) (low : alt J K p d < h)
    (sep : SeparateLevels J K p m c d)
    (hit : proj J K p d ∈ interior (body J K p L R)) : Minor.HasCertificate K := by
  have near : ∀ᶠ u in 𝓝 d, u ∈ Ioo c p ∧ alt J K p u < h ∧
      SeparateLevels J K p m c u ∧ proj J K p u ∈ interior (body J K p L R) :=
    (eventually_mem_set.mpr (Ioo_mem_nhds cd dp)).and
      (((alt_ct fd).eventually (gt_mem_nhds low)).and
        ((sep.near fd).and ((view_ct fd).eventually (isOpen_interior.mem_nhds hit))))
  obtain ⟨u,⟨⟨cu,up⟩,ul,s,x⟩,fu,ne,g⟩ := Split.pick w.split fd (proj J K p c) near
  have e := g.free w fu ne s live (fun _ q => ul.trans (high _ q))
  have cf : ContinuousOn (proj J K p) (Icc L R) :=
    fun _ q => (view_ct (live _ q)).continuousWithinAt
  obtain ⟨i,mi,j,mj,dif,y⟩ := close_chord cf lr ne e x (alt J K p c) ul high
  exact F.from_chord all la rc cu up pa live fu mi mj dif y

theorem uniform_high (lr : L < R) (live : ∀ i ∈ Icc L R, front J K p i)
    (above : ∀ i ∈ Icc L R, alt J K p d < alt J K p i) :
    ∃ h, alt J K p d < h ∧ ∀ i ∈ Icc L R, h < alt J K p i := by
  have cf : ContinuousOn (alt J K p) (Icc L R) :=
    fun _ q => (alt_ct (live _ q)).continuousWithinAt
  obtain ⟨i,mi,n⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr lr.le) cf
  obtain ⟨h,dh,hi⟩ := exists_between (above _ mi)
  exact ⟨h,dh,fun _ m => hi.trans_le (n m)⟩

theorem Bond.exclusion (F : Bond J K p a c) (all : OrdinaryFull J K p a c)
    (w : LineLaw J K p m)
    (no : ¬ Minor.HasCertificate K)
    (la : a ≤ L) (lr : L < R) (rc : R ≤ c) (cd : c < d) (dp : d < p) (pa : p < a+1)
    (live : ∀ i ∈ Icc L R, front J K p i) (fd : front J K p d)
    (above : ∀ i ∈ Icc L R, alt J K p d < alt J K p i)
    (sep : SeparateLevels J K p m c d) :
    ∀ᶠ u in 𝓝 d, proj J K p u ∉ interior (body J K p L R) := by
  obtain ⟨_,dh,high⟩ := uniform_high lr live above
  filter_upwards [Ioo_mem_nhds cd dp,(fd.near tendsto_const_nhds tendsto_id).1,
    (alt_ct fd).eventually (gt_mem_nhds dh),sep.near fd] with u m fu lo n
  exact fun hit => no (F.low_hit all w la lr rc m.1 m.2 pa live fu high lo n hit)

end
end Tame.Level

end
