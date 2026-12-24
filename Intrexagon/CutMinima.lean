module

public import Intrexagon.StraddleCompact

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Support Placed Chord
noncomputable section

structure ClearArc (J : Camera) (K : Knot) (p L t R : ℝ) : Prop
    extends Target J K p L t R where
  v : Chosen J K p t
  fail : ¬ View.BoxAt K t

  bounds : ∃ a b : ℚ, L = (a:ℝ) ∧ R = (b:ℝ)
  left : ∀ i ∈ Ico L t, ¬ Hard J K p t i
  right : ∀ i ∈ Ioc t R, ¬ Hard J K p t i

structure FirstF (J : Camera) (K : Knot) (p : ℝ) (m : Mode) (L l t R a r : ℝ) : Prop where
  mem : (a,r) ∈ Fset J K p m L l t R
  first : ∀ i c, (i,c) ∈ Fset J K p m L l t R → r ≤ c
  tie : ∀ i, (i,r) ∈ Fset J K p m L l t R → a ≤ i

structure LastB (J : Camera) (K : Knot) (p : ℝ) (m : Mode) (L t r R l d : ℝ) : Prop where
  mem : (l,d) ∈ Bset J K p m L t r R
  last : ∀ i j, (i,j) ∈ Bset J K p m L t r R → i ≤ l

variable {J : Camera} {K : Knot} {p L l t r d R : ℝ} {m : Mode}

theorem FirstF.of_compact (cp : IsCompact (Fset J K p m L l t R))
    (hit : (Fset J K p m L l t R).Nonempty) :
    ∃ a r, FirstF J K p m L l t R a r := by
  obtain ⟨⟨i,r⟩,ir,low⟩ := cp.exists_isMinOn hit continuous_snd.continuousOn
  have cp' := cp.inter_right (isClosed_eq continuous_snd (continuous_const (y := r)))
  obtain ⟨⟨a,u⟩,⟨au,e⟩,min⟩ := cp'.exists_isMinOn ⟨(i,r),ir,rfl⟩ continuous_fst.continuousOn
  change u = r at e
  subst u
  exact ⟨a,r,au,fun x c h => low (a := (x,c)) h,
    fun x h => min (a := (x,r)) ⟨h,rfl⟩⟩

theorem LastB.of_compact (cp : IsCompact (Bset J K p m L t r R))
    (hit : (Bset J K p m L t r R).Nonempty) :
    ∃ b d, LastB J K p m L t r R b d := by
  obtain ⟨⟨b,d⟩,bd,max⟩ := cp.exists_isMaxOn hit continuous_fst.continuousOn
  exact ⟨b,d,bd,fun x c h => max (a := (x,c)) h⟩

theorem Target.cont_proj (s : Target J K p L t R) : ContinuousOn (proj J K p) (Icc L R) := by
  intro i m
  exact ((s.live _ m).near tendsto_const_nhds tendsto_id).2.2.mono_left nhdsWithin_le_nhds

theorem Target.cont_alt (s : Target J K p L t R) : ContinuousOn (alt J K p) (Icc L R) := by
  intro i m
  exact ((s.live _ m).near tendsto_const_nhds tendsto_id).2.1.mono_left nhdsWithin_le_nhds

theorem Target.fiber_min (s : Target J K p L t R) (cp : IsCompact (Bset J K p m L t d R))
    (hit : (l,d) ∈ Bset J K p m L t d R) :
    ∃ b y, (b,y) ∈ Bset J K p m L t d R ∧ proj J K p b = proj J K p l ∧
      ∀ i j, (i,j) ∈ Bset J K p m L t d R → proj J K p i = proj J K p l → b ≤ i := by
  have map : MapsTo Prod.fst (Bset J K p m L t d R) (Icc L R) :=
    fun _ x => ⟨x.1.1,x.1.2.le.trans s.tr.le⟩
  have c := s.cont_proj.comp continuous_fst.continuousOn map
  have cp' := cp.of_isClosed_subset
    (c.preimage_isClosed_of_isClosed cp.isClosed (isClosed_singleton (x := proj J K p l)))
    (fun _ e => e.1)
  obtain ⟨⟨b,y⟩,⟨by',e⟩,low⟩ := cp'.exists_isMinOn ⟨(l,d),hit,rfl⟩ continuous_fst.continuousOn
  exact ⟨b,y,by',e,fun i j q w => low (a := (i,j)) ⟨q,w⟩⟩

end
end Tame.Level

end
