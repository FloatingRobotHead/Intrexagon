module

public import Intrexagon.AngularComparison

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Angle
open Set Filter Topology Placed Chord Support
noncomputable section

variable {J : Camera} {K : Knot} {p t a b c d i j k x y z u v w s L R : ℝ} {D F V W : Set ℝ}
  {C : Set Pt}
open Graph Level

theorem factor_above (n : depth J K t p < 0) (fi : front J K p i) :
    alt J K p t < alt J K p i ↔ depth J K t i < 0 := by
  rw [alt,alt,inv_lt_inv₀ (faces.mpr n) fi,depth_change J K t,depth_change J K t,depth_self,
    sub_lt_sub_iff_right]

theorem Scene.orientation (s : Scene J K t D C p)
    (b : Bond J K p t i) (w : ¬ OrdinaryFull J K p t i) :
    ∃ F : Axis, F.Shows C (proj J K t p) ∧ F.Curved (proj J K t p) ∧
      F.PlacedOn J K t p i (-1) ∧
      ∀ᶠ j in 𝓝 t, SameAngle J K t p j → F.PlacedOn J K t p j 1 := by
  obtain ⟨_,a,d,σ,g,e,h,c,b,k⟩ := weak_central s.sel (angle_higher s.world.faithful s.neg b)
    (Or.inl ⟨b,w⟩)
  have n : σ ≠ 0 := by rcases e with rfl|rfl <;> norm_num
  rw [proj_look] at c
  exact ⟨⟨a,d,g,σ,h.nz,n⟩,h,c,by simpa only [Axis.PlacedOn,neg_one_mul] using b,
    by simpa only [Axis.PlacedOn,one_mul] using k⟩

theorem Scene.weak_axis (s : Scene J K t D C p)
    (w : ∃ i, Bond J K p t i ∧ ¬ OrdinaryFull J K p t i) :
    ∃ F : Axis, F.Shows C (proj J K t p) ∧ F.Curved (proj J K t p) ∧
      ∃ W ∈ 𝓝 t, ∀ i ∈ W, Bond J K p t i →
        F.PlacedOn J K t p i 1 ∧ (¬ OrdinaryFull J K p t i → OnCone J K t C i) := by
  obtain ⟨i,b,y⟩ := w
  obtain ⟨F,f,c,_,k⟩ := s.orientation b y
  refine ⟨F,f,c,_,k,?_⟩
  intro j m d
  have u := angle_higher s.world.faithful s.neg d
  refine ⟨m u,fun n => ?_⟩
  obtain ⟨G,g,e,v,_⟩ := s.orientation d n
  exact f.opposite g u d.high one_ne_zero (m u) v (f.curved g s.angle c e) s.angle

theorem Scene.pairwise (s : Scene J K t D C p) :
    ∃ W ∈ 𝓝 t, ∀ i ∈ W, ∀ j ∈ W, Bond J K p t i → Bond J K p t j →
      Force J K p i j → Force J K p t j := by
  by_cases any : ∃ i, Bond J K p t i ∧ ¬ OrdinaryFull J K p t i
  · obtain ⟨F,f,c,W,k,on⟩ := s.weak_axis any
    refine ⟨W,k,fun i mi j mj a b h => ⟨b,?_⟩⟩
    by_contra n
    have u := angle_higher s.world.faithful s.neg a
    have z := angle_higher s.world.faithful s.neg b
    exact f.comparison s.angle c s.neg u z h.1 (Or.inr (factor_negative s.neg a.high a.lt))
      (on i mi a).1 (f.on_side z ((on j mj b).2 n) (-1)) h.2
  exact ⟨Set.univ,univ_mem,fun _ _ j _ _ b _ => ⟨b,by_contra fun v => any ⟨j,b,v⟩⟩⟩

structure UpperArc (J : Camera) (K : Knot) (p L t R : ℝ) : Prop extends OrdArc J K p L t R where
  above : Above J K p L t R
  active : ∀ i ∈ Icc L R, ∀ j ∈ Icc L R, ActivePair J K p i j →
    proj J K p i = proj J K p t → Force J K p t i ∨ Force J K p t j

theorem Scene.higher_arc (s : Scene J K t D C p) (h : Higher J K t p) (v : V ∈ 𝓝 t) :
    ∃ L R, UpperArc J K p L t R ∧ Icc L R ⊆ V := by
  obtain ⟨W,m,y⟩ := s.pairwise
  obtain ⟨L,R,d,q⟩ := s.around (inter_mem v (inter_mem m h))
  have z : Above J K p L t R := by
    intro i mi ne e
    have k : Central J K t p i := ⟨d.live _ mi,e⟩
    exact (factor_above s.neg k.1).mpr ((q mi).2.2 ((k.either s.world.faithful s.neg s.time
      ⟨by linarith [d.pl,mi.1],mi.2.trans_lt d.rp⟩).resolve_left ne))
  have bond {i} (mi : i ∈ Icc L R) (u : proj J K p i = proj J K p t) (n : i ≠ t) :
      Bond J K p t i := ⟨faces.mpr s.neg,d.live _ mi,u.symm,z i mi n u⟩
  have run {i j} (mi : i ∈ Icc L R) (mj : j ∈ Icc L R)
      (u : proj J K p i = proj J K p t) (f : Force J K p i j) :
      Force J K p t i ∨ Force J K p t j := by
    by_cases e : i = t
    · exact Or.inr (e ▸ f)
    have a := bond mi u e
    have n : j ≠ t := fun p => (a.lt.trans f.1.lt).ne (congrArg _ p.symm)
    exact Or.inr (y i (q mi).2.1 j (q mj).2.1 a (bond mj (f.1.same.symm.trans u) n) f)
  refine ⟨L,R,⟨d,z,?_⟩,fun _ x => (q x).1⟩
  rintro i mi j mj (b|f) e
  · exact (run mj mi (b.bond.same.trans e) ⟨b.bond,b.ordinary (d.off _ mi)⟩).symm
  exact run mi mj e ⟨f.bond,f.ordinary (d.off _ mj)⟩

end
end Tame.Angle

end
