module

public import Intrexagon.UpperPush

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear
variable {J : Camera} {K : Knot} {p t a b c d i j k x y z L l r R : ℝ} {f g : ℝ → Strip} {ε : ℝ}
  {M : Strip ≃ₜ Strip} {u v : Z}
open Tip
variable {G : Z ≃ₜ Z} {X : Set Z} {ρ : ℝ}

def Sealed (f : ℝ → Strip) (L b t : ℝ) :=
  (f t).2 ∉ shadow f (Icc L b)

theorem EndPush.sealed (u : EndPush f L b t l a c r ρ X G M) (p : 0 < ρ)
    (bt : b < t) : Sealed (M ∘ f) L b t := by
  rintro ⟨j,mj,e⟩
  simp only [Function.comp_apply,u.inner (right_mem_Icc.mpr bt.le)] at e
  rcases lt_or_ge (dist (f j).2 (f t).2) ρ with d|d
  · rw [u.acts _ (u.ext _ mj d)] at e
    exact u.separate j mj (e.symm ▸ u.tip)
  rw [u.shuttle.stop _ d] at e
  exact d.not_gt (by rw [e,dist_self]; exact p)

theorem EndPush.step (u : EndPush f L b t l a c r ρ X G M)
    (h : Ascent f L b t) (la : l < a)
    (z : ∀ v ∈ closedBall (f t).2 ρ, v ∉ ErrorFootprint f (Ioo b t) (Ico L b)) :
    LocalStep f L b t M := by
  have wall' : EqOn M id (wall (f t).2 ρ) := fun _ n => u.shuttle.stop _ (not_lt.mp n)
  refine ⟨u.shuttle.vertical,u.thin h,u.inner (right_mem_Icc.mpr h.cut.2.le),
    LocalStep.near_cut wall' u.tiny,?_⟩
  rintro j mj i mi ⟨q,d,e⟩ y
  rw [u.inner (Ioo_subset_Icc_self d)] at y
  have far : ρ ≤ dist (f j).2 (f t).2 := by
    by_contra! m
    have a' := u.ext j (Ico_subset_Icc_self q) m
    have s := u.shuttle.stays m
    rw [y] at s
    rcases u.core i (Ioo_subset_Icc_self d) s with v|v
    · exact la.not_ge (a'.1.trans (e.trans v)).le
    rw [u.acts _ a'] at y
    exact u.separate j (Ico_subset_Icc_self q) (y.symm ▸ v.2)
  rw [u.shuttle.stop _ far] at y
  have gt : ρ < dist (f i).2 (f t).2 := lt_of_not_ge fun n =>
    z _ n ⟨i,⟨d,j,q,e,y.symm⟩,rfl⟩
  have fixed {j : ℝ} (m : j ∈ Icc L t) (a : ρ < dist (f j).2 (f t).2) :
      Still f (Icc L t) M j := by
    filter_upwards [((h.cont.snd j m).dist tendsto_const_nhds).eventually (lt_mem_nhds a)]
      with k v using u.shuttle.stop _ v.le
  exact ⟨fixed mj (y.symm ▸ gt),fixed mi gt⟩

theorem Pending.seal (h : Pending J K p f L b t) (dust : Graph.CleanPlane J K p)
    (o : InOrderNear f L b t) :
    Prepares f (fun g => Pending J K p g L b t ∧ Sealed g L b t) := by
  intro ε a
  by_cases hit : (f t).2 ∈ shadow f (Icc L b)
  swap
  · exact ⟨Homeomorph.refl _,(PL.linear (ContinuousLinearEquiv.refl ℝ Strip)).made,
      fun _ => (dist_self _).trans_lt a,fun _ _ => rfl,h,hit⟩
  obtain ⟨l,x,c,r,g⟩ := h.tip_gap o hit
  obtain ⟨γ,p,v⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (eventually_iff.mp o)
  obtain ⟨ρ,pos,q,X,G,M,u⟩ := h.push o g (lt_min a p)
  have le := q.le.trans (half_le_self (lt_min a p).le)
  have z : ∀ y ∈ closedBall (f t).2 ρ, y ∉ ErrorFootprint f (Ioo b t) (Ico L b) :=
    fun _ n => v (closedBall_subset_closedBall (le.trans (min_le_right _ _)) n)
  exact ⟨M,u.shuttle.approx,fun w => (u.shuttle.small (lt_min a p) q.le w).trans_le (min_le_left _ _),
    fun _ m => u.shuttle.out _ (fun y => g.neg.not_ge (le_trans m y.2.le)),
    h.next (u.step h.toAscent g.la z) dust,u.sealed pos h.cut.2⟩

theorem Pending.close (h : Pending J K p f L b t) (v : OrdArc J K p L t R)
    (dust : Graph.CleanPlane J K p) (src : Angle.Backward J K p L b t)
    (off : proj J K p b ≠ proj J K p t) (e : Sealed f L b t) :
    ClosedMotion f L b t abovePlane := by
  have d : SplitAt L b t (Ioc b t) (Ico L b) := .inr ⟨rfl,rfl⟩
  have k := d.pieces h.cut h.cont h.inj
  have lock : ∀ i ∈ Icc L t, f i ∈ abovePlane → i = t :=
    fun _ m a => m.2.eq_or_lt.resolve_right (fun l => (h.negative _ ⟨m.1,l⟩).not_ge a)
  have fr : HalfFrame f L b t t (Ioc b t) (Ico L b) abovePlane := by
    refine ⟨h.cut,d,k,h.thin,above_closed,above_safe,(h.negative b (Ioo_subset_Ico_self h.cut)).not_ge,
      lock,?_,?_⟩
    · intro i m a eq
      exact (h.apart ((congrArg (fun x => (f x).2) (lock _ (k.first m) a)).symm.trans eq)).elim
    intro i m a
    exact ((m.2.trans h.cut.2).ne (lock _ (k.last m) a)).elim
  have tr : Traced J K p f (Icc L t) (Ioc b t) (Ico L b) := by
    intro i mi j mj l eq
    rcases mi.2.eq_or_lt with z|z
    · subst i; exact (e ⟨_,Ico_subset_Icc_self mj,eq.symm⟩).elim
    exact h.traces i ⟨mi.1,z⟩ _ mj l eq
  have data : OrdinaryData J K p L t R L b t f (Ioc b t) (Ico L b) abovePlane := by
    refine ⟨v.toTarget,v.core,dust,.inl ⟨rfl,rfl⟩,.inr ⟨rfl,rfl,off.symm,src⟩,
      fr,.inl h.zero.ge,?_,fun _ => h.apart,tr,tr.errors k dust.sparse,h.fiber⟩
    rintro _ ⟨i,⟨_,j,mj,_,eq⟩,a⟩
    exact e ⟨j,Ico_subset_Icc_self mj,eq.symm.trans a⟩
  exact fr.finish Tip.repaired (Clear.prepared.clear data)

end
end Tame.Level

end
