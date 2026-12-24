module

public import Intrexagon.UpperTip

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear
variable {J : Camera} {K : Knot} {p t a b c d i j k x y z L l r : ℝ} {f g : ℝ → Strip} {δ : ℝ}
  {M : Strip ≃ₜ Strip} {u v : Z}
open Tip
variable {G : Z ≃ₜ Z} {X : Set Z} {ρ : ℝ}

structure EndPush (f : ℝ → Strip) (L b t l a c r ρ : ℝ) (X : Set Z)
    (G : Z ≃ₜ Z) (M : Strip ≃ₜ Strip) : Prop where
  shuttle : Shuttle M (f t).2 l r ρ
  tiny : ρ < dist (f b).2 (f t).2
  ext : ∀ j ∈ Icc L b, dist (f j).2 (f t).2 < ρ → (f j).1 ∈ Ioo a c
  core : ∀ i ∈ Icc b t, dist (f i).2 (f t).2 < ρ →
    (f i).1 < l ∨ (r < (f i).1 ∧ (f i).2 ∈ X)
  acts : ∀ x : Strip, x.1 ∈ Ioo a c → (M x).2 = G x.2
  separate : ∀ j ∈ Icc L b, G (f j).2 ∉ X
  tip : (f t).2 ∈ X

theorem Pending.push (h : Pending J K p f L b t) (o : InOrderNear f L b t)
    (g : TipGap f L b t l a c r) (p : 0 < δ) :
    ∃ ρ > 0, ρ < δ/2 ∧ ∃ X G M, EndPush f L b t l a c r ρ X G M := by
  obtain ⟨X,y⟩ := h.tip o g
  let E := shadow f (Icc L b)
  have k := h.cont.mono h.exterior
  have comp : IsCompact E := isCompact_Icc.image_of_continuousOn k.snd
  have conn : IsPreconnected E := isPreconnected_Icc.image _ k.snd
  obtain ⟨i,mi,ne⟩ := Tip.separates (h.thin (f t).2) h.cut.1 h.exterior
  have more : ∃ v ∈ E, v ≠ (f t).2 := ⟨_,⟨i,mi,rfl⟩,ne⟩
  obtain ⟨α,pa,near⟩ := Tip.localize (p := fun i => (f i).1 ∈ Ioo a c)
    (v := (f t).2) isCompact_Icc k.snd
    (fun j m e => (k.fst j m).eventually (Ioo_mem_nhds (g.near j m e) (g.all j m)))
  obtain ⟨β,pb,core⟩ := y.near
  obtain ⟨ρ,pos,m⟩ := exists_between (lt_min (lt_min pa pb)
    (lt_min (half_pos p) (dist_pos.mpr h.apart.symm)))
  obtain ⟨⟨v,w⟩,d,z⟩ := (lt_min_iff.mp m).imp lt_min_iff.mp lt_min_iff.mp
  obtain ⟨G,ag,sp,clear⟩ := Tip.separate comp conn g.hit more y.tip y.once ρ pos
  obtain ⟨s,t',q,full,off⟩ := cutoff g.la g.cr
  obtain ⟨M,ap,e⟩ := sp.taper ag pos t' (fun x => (q x).1)
  refine ⟨ρ,pos,d,X,G,M,⟨ap,?_,?_,?_⟩,z,fun _ m u => near _ m (u.trans v),
    fun _ m u => core _ m (u.trans w),?_,fun j m => clear _ ⟨j,m,rfl⟩,?_⟩
  · intro x
    rw [e,tube]
  · intro x n
    rw [e,tube,off _ n]
    simp [pinch]
  · intro x n
    rw [e,tube,sp.pinch_fixed (by rw [abs_of_nonneg (q _).1]; exact (q _).2) n]
  · intro x u
    rw [e,tube,full _ (Ioo_subset_Icc_self u),pinch_one]
  obtain ⟨g',x,y',z',xz,v',_,rfl,k',_⟩ := y.tip
  exact ⟨y',v'.elim (fun e => e ▸ left_mem_Icc.mpr xz.le) (fun e => e ▸ right_mem_Icc.mpr xz.le),k'⟩

theorem EndPush.inner (u : EndPush f L b t l a c r ρ X G M)
    (m : i ∈ Icc b t) : M (f i) = f i := by
  rcases lt_or_ge (dist (f i).2 (f t).2) ρ with d|d
  · exact u.shuttle.out _ (fun y => (u.core i m d).elim (fun e => e.not_gt y.1)
      (fun e => e.1.not_gt y.2))
  exact u.shuttle.stop _ d

theorem EndPush.thin (u : EndPush f L b t l a c r ρ X G M) (h : Ascent f L b t) :
    ∀ v, Thin (M ∘ f) (Icc L t) v := by
  apply thin_of_changed ordConnected_Icc h.thin
  intro i mi n
  have ib := lt_of_not_ge fun z => n (u.inner ⟨z,mi.2⟩)
  have d := lt_of_not_ge (fun v => n (u.shuttle.stop _ v))
  have y := u.ext i ⟨mi.1,ib.le⟩ d
  exact ⟨G,((h.cont.fst i mi).eventually (isOpen_Ioo.mem_nhds y)).mono fun _ => u.acts _⟩

end
end Tame.Level

end
