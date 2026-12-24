module

public import Intrexagon.PairedSigns

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear

variable {J : Camera} {K : Knot} {p t a b c d i j k x y l r R : ℝ} {m : Mode} {f g : ℝ → Strip}
  {P Q D : Set ℝ} {u v : Z}
variable {s : Bool} {h : ℝ → ℝ}

variable {P' Q' : Set ℝ}

theorem oriented_back (J : Camera) (K : Knot) (p k : ℝ) (s : Bool) (i : ℝ) :
    orients s (level J K.back (-p) k) (backwards i) = orients s (level J K p k) i := by
  cases s <;> simp [orients,level,back_signal]

theorem Facing.turn (f : Facing (orients s (level J K p k)) P i)
    (u : MapsTo backwards P P') :
    Facing (orients s (level J K.back (-p) k)) P' (backwards i) := by
  apply (back_cont.tendsto i).frequently
  exact f.mono fun x m => ⟨u m.1,by rw [oriented_back]; exact m.2⟩

theorem Facing.unturn (f : Facing (orients s (level J K.back (-p) k)) P' (backwards i))
    (u : MapsTo backwards P' P) : Facing (orients s (level J K p k)) P i := by
  simpa only [back_twice,neg_neg,back_back] using f.turn u

theorem plus_turn (f : Plus (orients s (level J K p k)) i) :
    Plus (orients s (level J K.back (-p) k)) (backwards i) := by
  apply (back_cont.tendsto i).frequently
  exact f.mono fun x m => by rw [oriented_back]; exact m

theorem LowSafe.unturn (u : LowSafe J K.back (-p) k P' (backwards j) s)
    (a : MapsTo backwards P P') : LowSafe J K p k P j s := by
  intro i mi b
  obtain ⟨n,t⟩ := u _ (a.closure back_cont mi) b.back
  exact ⟨fun p => n (plus_turn p),fun f => t (f.turn a)⟩

theorem OpenRule.unturn (u : OpenRule J K.back (-p) k P' Q' s)
    (a : MapsTo backwards P P') (d : MapsTo backwards Q Q') : OpenRule J K p k P Q s :=
  fun i mi j mj b e n => u _ (a mi) _ (d mj) b.back (by rwa [back_ordinate]) n.back

theorem CanMoveWing.unturn (u : CanMoveWing J K.back (-p) k P' Q')
    (a : MapsTo backwards P P') (d : MapsTo backwards Q Q') : CanMoveWing J K p k P Q := by
  obtain ⟨s,g,f⟩ := u
  exact ⟨s,g.unturn a d,fun _ mi _ mj b e =>
    (f _ (a mi) _ (d mj) b.back (by rwa [back_ordinate])).unturn a⟩

theorem WideRules.unturn (u : WideRules J K.back (-p) k P' Q')
    (a : MapsTo backwards P P') (d : MapsTo backwards Q Q') : WideRules J K p k P Q := by
  obtain ⟨D,v,h⟩ := u
  exact ⟨backwards ⁻¹' D,fun j m => mem_interior_iff_mem_nhds.mpr
      ((back_cont.tendsto j) (mem_interior_iff_mem_nhds.mp (v (d m)))),
    fun s => (h s).unturn a (mapsTo_preimage _ _)⟩

theorem WingReport.unturn (u : WingReport J K.back (-p) k P' Q' (backwards b) (backwards c))
    (a : MapsTo backwards P P') (a' : MapsTo backwards P' P) (d : MapsTo backwards Q Q') :
    WingReport J K p k P Q b c := by
  constructor
  · rcases u.tryWing with h|h
    · exact .inl (h.unturn a d)
    right
    refine ⟨by simpa only [back_ordinate] using h.on,?_,?_⟩
    · intro s
      rcases h.signs s with f|⟨e,f⟩
      · exact .inl (f.unturn a')
      exact .inr ⟨by simpa only [proj_backwards] using e,f.unturn a'⟩
    intro j mj b e s f
    simpa only [proj_backwards] using h.far _ (d mj) b.back (by rwa [back_ordinate]) s (f.turn a)
  intro on two
  have y : TwoDepartures (level J K.back (-p) k) P' := by
    intro s
    obtain ⟨x,m,n⟩ := two s
    exact ⟨_,a m,by rwa [oriented_back]⟩
  rcases u.both (by rwa [back_ordinate]) y with h|⟨h,g⟩
  · exact .inl (h.unturn a d)
  exact .inr ⟨h.unturn a d,fun s f => g s (f.turn a)⟩

theorem WingReport.right (u : WingReport J K.back (-p) k
    (Ioo (backwards r) (backwards l)) (Ico (backwards R) (backwards r)) (backwards r) (backwards l)) :
    WingReport J K p k (Ioo l r) (Ioc r R) r l :=
  u.unturn back_order.mapsTo_Ioo
    (by simpa only [back_back] using back_order.mapsTo_Ioo (a := backwards r) (b := backwards l))
    back_order.mapsTo_Ioc

end
end Tame.Level

end
