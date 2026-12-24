module

public import Intrexagon.OffStage

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Chord Placed Support Flow Turn Stack
noncomputable section

def FlatErrors (J : Camera) (K : Knot) (p : ℝ) (P Q : Set ℝ) :=
  ∀ j ∈ Q, ∀ i ∈ P, Bond J K p j i → ordinate J K p i = 0 → Flat (level J K p 0) j

def zeroLows (J : Camera) (K : Knot) (p : ℝ) (P Q : Set ℝ) :=
  {j ∈ Q | ∃ i ∈ P, Bond J K p j i ∧ ordinate J K p i = 0}

variable {p i j b δ : ℝ} {J : Camera} {K : Knot} {m : Mode} {I P Q : Set ℝ} {s : Bool}
  {f g : ℝ → Strip} {M : Strip ≃ₜ Strip} {F : Set Strip}

theorem OffStage.still (h : OffStage J K p m s M f I P Q F δ) (a : Aligned J K p s I f)
    (mi : i ∈ I) (zero : ordinate J K p i = 0) : (M ∘ f) i = f i :=
  h.stop ((a.side i mi).mpr zero)

theorem OffStage.zero_bond (h : OffStage J K p m s M f I P Q F δ)
    (a : Aligned J K p s I f) (mi : i ∈ I) (mj : j ∈ I)
    (yj : ordinate J K p j = 0)
    (lt : ((M ∘ f) j).1 < ((M ∘ f) i).1) (eq : ((M ∘ f) i).2 = ((M ∘ f) j).2) :
    Bond J K p j i := by
  have yi := (a.match_zero h.stop mi mj eq).mpr yj
  rw [h.still a mi yi,h.still a mj yj] at lt eq
  exact a.lift _ mi _ mj lt eq

theorem OffStage.safe_zero (h : OffStage J K p m s M f I P Q F δ)
    (a : Aligned J K p s I f) (tk : Pieces f I P Q)
    (flat : FlatErrors J K p P Q) (m0 : j ∈ zeroLows J K p P Q) :
    safeBelow (M ∘ f) P Q j (-weight s) := by
  obtain ⟨mj,l,ml,g,yl⟩ := m0
  have yj := g.on.trans yl
  have near : ∀ᶠ u in 𝓝 j, ordinate J K p u = 0 := by
    filter_upwards [flat _ mj _ ml g yl,(g.low.near tendsto_const_nhds tendsto_id).1]
      with u e live
    exact (show front J K p u from live).level_iff.mp e
  intro i mi lt eq
  have inside : i ∈ I := closure_minimal tk.first tk.comp.isClosed mi
  have v := h.zero_bond a inside (tk.last mj) yj lt eq
  filter_upwards [v.near_height,(continuous_snd.tendsto (i,j)).eventually near] with w z y q
  have iw := tk.first q.1
  have jw := tk.last q.2.1
  rw [neg_mul,← mul_neg,neg_sub]
  by_cases t0 : ordinate J K p w.1 = 0
  · have e := q.2.2.2
    rw [h.still a iw t0,h.still a jw y] at e ⊢
    exact a.depth _ iw _ jw t0 y z e
  have lo := (a.fixed_iff h.stop jw).mpr y
  have hi := mt (a.fixed_iff h.stop iw).mp t0
  rw [mul_sub]
  exact sub_nonpos.mpr (le_trans lo (not_le.mp hi).le)

def zeroShield (J : Camera) (K : Knot) (p : ℝ) (s : Bool) (I : Set ℝ) (f : ℝ → Strip) :=
  {x : Strip | buffer (f '' (I \ interior {i | ordinate J K p i = 0})) x ≤ weight s * x.2.2}

theorem shield_closed : IsClosed (zeroShield J K p s I f) := by
  have l (S : Set Strip) : LipschitzWith 1 (buffer S) :=
    LipschitzWith.of_dist_le_mul fun a b => by simpa [Real.dist_eq] using buffer_lip S a b
  exact isClosed_le (l _).continuous (continuous_const.mul continuous_snd.snd)

theorem Aligned.shield_mem (a : Aligned J K p s I f) (mi : i ∈ I)
    (y : ordinate J K p i ≠ 0) : zeroShield J K p s I f ∈ 𝓝 (f i) := by
  let B := f '' (I \ interior {i | ordinate J K p i = 0})
  have l : LipschitzWith 1 (buffer B) :=
    LipschitzWith.of_dist_le_mul fun a b => by simpa [Real.dist_eq] using buffer_lip B a b
  have mem : f i ∈ B := ⟨i,⟨mi,fun n => y (interior_subset n)⟩,rfl⟩
  have pos : buffer B (f i) < weight s * (f i).2.2 := by
    rw [buffer_eq mem]
    exact not_le.mp (mt (a.side _ mi).mp y)
  exact ((l.continuous.tendsto (f i)).eventually_lt
    ((continuous_const.mul continuous_snd.snd).tendsto (f i)) pos).mono fun _ e => e.le

theorem Aligned.shield_away (a : Aligned J K p s I f) (tk : Pieces f I P Q)
    (flat : FlatErrors J K p P Q) (m0 : j ∈ zeroLows J K p P Q) :
    f j ∉ zeroShield J K p s I f := by
  obtain ⟨mj,l,ml,g,yl⟩ := m0
  have near : j ∈ interior {i | ordinate J K p i = 0} := by
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [flat _ mj _ ml g yl,(g.low.near tendsto_const_nhds tendsto_id).1]
      with u e live
    exact (show front J K p u from live).level_iff.mp e
  let A := I \ interior {i | ordinate J K p i = 0}
  have cp : IsCompact A := tk.comp.diff isOpen_interior
  have closed := (cp.image_of_continuousOn (tk.cont.mono sdiff_subset)).isClosed
  have miss : f j ∉ closure (f '' A) := by
    rw [closed.closure_eq]
    rintro ⟨u,⟨mu,nu⟩,e⟩
    exact nu ((tk.inj mu (tk.last mj) e).symm ▸ near)
  have lo : weight s * (f j).2.2 ≤ 0 := (a.side _ (tk.last mj)).mpr (g.on.trans yl)
  exact fun e => (buffer_pos miss).not_ge (e.trans lo)

end
end Tame.Level

end
