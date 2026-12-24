module

public import Intrexagon.AngularBack
public import Intrexagon.AngularResidual
public import Intrexagon.OrdinaryAcross

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Angle
open Set Filter Topology Placed Chord Support
noncomputable section

variable {J : Camera} {K : Knot} {p t a b i k y z v w r s L R : ℝ} {D W : Set ℝ} {A : Pt}
  {C : Set Pt}
open Graph

structure Ready (J : Camera) (K : Knot) (t : ℝ) (D : Set ℝ) (C : Set Pt) (p : ℝ) : Prop
    extends Good J K t D C p where
  world : World J K t D C
  core : Level.OrdinaryBase J K p
  dust : CleanPlane J K p
  rev : CleanPlane J K.back (-p)
  fail : ¬ View.BoxAt K t

theorem World.ready (v : World J K t D C) (no : ¬ Minor.HasCertificate K) (fail : ¬ View.BoxAt K t) :
    ∀ᶠ A : C in residual C, ∀ p ∈ D, proj J K t p = A → Ready J K t D C p := by
  filter_upwards [v.geometry,generic_good K t J D C v.toViewing] with A z g p m e
  obtain ⟨w,h,k⟩ := z ⟨p,m⟩ (Subtype.ext e)
  exact ⟨g p m e,v,⟨w,no⟩,h,k,fail⟩

theorem Ready.off (g : Ready J K t D C p) : Level.ordinate J K p t ≠ 0 := by
  rw [Level.ordinate,center g.neg]
  exact mul_ne_zero (inv_ne_zero g.neg.ne) (g.world.aligned.1 p g.mem)

theorem Ready.around (g : Ready J K t D C p) (w : W ∈ 𝓝 t) :
    ∃ L R, Level.OrdArc J K p L t R ∧ Icc L R ⊆ W := by
  have f := faces.mpr g.neg
  have y := (f.near tendsto_const_nhds tendsto_id).2.2.snd_nhds.eventually_ne g.off
  have m := ((f.near tendsto_const_nhds tendsto_id).1.and y).and
    ((eventually_mem_set.mpr w).and (eventually_mem_set.mpr (isOpen_Ioo.mem_nhds g.time)))
  obtain ⟨a,b,⟨at',tb⟩,s⟩ := mem_nhds_iff_exists_Ioo_subset.mp m
  obtain ⟨l,al,lt⟩ := exists_rat_btwn at'
  obtain ⟨r,tr,rb⟩ := exists_rat_btwn tb
  have h := (Icc_subset_Ioo al rb).trans s
  have ll := (h (left_mem_Icc.mpr (lt.trans tr).le)).2.2.1
  have rr := (h (right_mem_Icc.mpr (lt.trans tr).le)).2.2.2
  exact ⟨l,r,⟨⟨lt,tr,rr,by linarith,fun _ i => (h i).1.1⟩,g.core,
    fun _ i => (h i).1.2,l,r,rfl,rfl⟩,fun _ i => (h i).2.1⟩

theorem Ready.recurs (g : Ready J K t D C p) : Recurs J K t (proj J K t p) := by
  by_contra n
  obtain ⟨L,R,w,s⟩ := g.around (not_frequently.mp n)
  apply g.fail
  apply w.isolated g.dust g.rev
  intro i m e
  have y : Central J K t p i := ⟨w.live _ m,e⟩
  have mi : i ∈ Ioo (p-1) p := ⟨by linarith [w.pl,m.1],m.2.trans_lt w.rp⟩
  exact (y.either g.world.faithful g.neg g.time mi).resolve_right (s m)

theorem World.returns (v : World J K t D C) (no : ¬ Minor.HasCertificate K) (fail : ¬ View.BoxAt K t) :
    ∀ᶠ A : C in residual C, Recurs J K t A := by
  filter_upwards [v.ready no fail] with A g
  obtain ⟨p,m,e⟩ := v.cover.onto.symm.subset A.property
  rw [← e]
  exact (g p m e).recurs

end
end Tame.Angle

end
