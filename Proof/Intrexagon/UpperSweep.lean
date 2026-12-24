module

public import Intrexagon.UpperClear

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear
variable {J : Camera} {K : Knot} {p t a b c d i j k x y z L l r : ℝ} {f g : ℝ → Strip}
  {D V : Set ℝ} {ε : ℝ} {M : Strip ≃ₜ Strip} {u v : Z}

def InOrderNear (f : ℝ → Strip) (L b t : ℝ) :=
  ∀ᶠ v in 𝓝 (f t).2, v ∉ ErrorFootprint f (Ioo b t) (Ico L b)

theorem Pending.uniform (h : Pending J K p f L b t) (dust : Graph.CleanPlane J K p)
    (k : u ∉ ({(f t).2,(f b).2} : Set Z)) :
    UniformAt f (Icc L t) (adverse f (Ioo b t) (Ico L b)) u := by
  obtain ⟨a,r⟩ := interval_ranks (s:=L) (t:=t) (show u ≠ (f b).2 from fun e => k (.inr e))
  have d : Disjoint (Ioo b t) (Ico L b) := disjoint_left.mpr fun _ x y => x.1.not_gt y.2
  refine weak_uniform h.open_pieces d ?_ a (h.errors dust).cones
  intro i mi
  have it := mi.1.2.lt_of_ne (fun e => k (Or.inl (mi.2.symm.trans (by rw [e]))))
  filter_upwards [r i mi,self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds it)]
    with j z mj jt
  exact ⟨fun m => ⟨(z.mp ⟨m.1,mj.2⟩).1,it⟩,fun m => ⟨(z.mpr ⟨m.1,mi.1.2⟩).1,jt⟩⟩

theorem Pending.sweep (h : Pending J K p f L b t) (dust : Graph.CleanPlane J K p)
    (o : Unblocked f L b t) :
    Prepares f (fun g => Pending J K p g L b t ∧ InOrderNear g L b t) := by
  let S := adverse f (Ioo b t) (Ico L b)
  obtain ⟨U,V,ou,ov,dis,a,c,cov⟩ := h.small.separate isClosed_singleton isClosed_singleton
    (disjoint_singleton.mpr h.apart)
  have mt : (f t).2 ∈ U := a rfl
  have mb : (f b).2 ∈ V := c rfl
  have cl := compact_bad isCompact_Icc h.cont S
  have td := thin_closure isCompact_Icc h.cont h.small
    ((finite_singleton (f b).2).insert (f t).2) (fun _ => h.uniform dust)
  have plan (v) (m : v ∈ closure (bad f (Icc L t) S) ∩ (U \ {(f t).2})) :
      UniformAt f (Icc L t) S v ∧ Clear.Free f (Icc L t) abovePlane v := by
    have n : v ≠ (f t).2 := m.2.2
    refine ⟨h.uniform dust (fun e => e.elim n fun x =>
      disjoint_left.mp dis m.2.1 ((show v = (f b).2 from x).symm ▸ mb)),?_⟩
    intro i mi e
    rcases mi.1.2.eq_or_lt with eq|l
    · subst i; exact n mi.2.symm
    exact (h.negative _ ⟨mi.1.1,l⟩).not_ge e
  intro ε pos
  obtain ⟨D,d,M,g,sm⟩ := global_sweep (h.cut.1.trans h.cut.2) h.cont h.inj h.thin above_closed
    h.small cl td (ou.sdiff isClosed_singleton) plan pos
  have fixed (x : Strip) (m : x.2 ∈ V) : M x = x :=
    g.outside _ (fun y => disjoint_left.mp dis (d y).1 m)
  have ct : M (f t) = f t := g.fixed h.zero.ge
  have past {i j} (mi : i ∈ Icc L t) (mj : j ∈ Icc L t) (y : S i j)
      (e : (M (f i)).2 = (M (f j)).2) :
      M (f i) = f i ∧ M (f j) = f j ∧ (f i).2 ∈ V ∧ (f j).2 ∈ V := by
    obtain ⟨x,z,q⟩ := g.remaining i mi j mj y e
    rw [x,z] at e
    have bad' : (f i).2 ∈ bad f (Icc L t) S := ⟨i,mi,j,mj,y,rfl,e.symm⟩
    have n : (f i).2 ≠ (f t).2 := by
      intro u
      exact o ⟨j,⟨y.2.1,i,y.1,y.2.2,e.symm⟩,e.symm.trans u⟩
    have t' : (f i).2 ∈ V := (cov bad').resolve_left (fun b => q ⟨subset_closure bad',b,n⟩)
    exact ⟨x,z,t',e ▸ t'⟩
  have step : LocalStep f L b t M := by
    refine ⟨g.height,g.thin h.thin ordConnected_Icc,ct,?_,?_⟩
    · filter_upwards [ov.mem_nhds mb] with v m x e
      exact fixed x (e.symm ▸ m)
    intro i mi j mj y e
    obtain ⟨_,_,s,t⟩ := past mi mj y e
    exact ⟨((h.cont.snd i mi).eventually (ov.mem_nhds s)).mono (fun _ => fixed _),
      ((h.cont.snd j mj).eventually (ov.mem_nhds t)).mono (fun _ => fixed _)⟩
  refine ⟨_,g.approx,sm,g.fixed,h.next step dust,?_⟩
  unfold InOrderNear
  rw [Function.comp_apply,ct]
  filter_upwards [ou.mem_nhds mt] with v z
  rintro ⟨j,⟨mj,i,mi,l,e⟩,rfl⟩
  simp only [Function.comp_apply,g.height] at l
  obtain ⟨_,y,_,w⟩ := past (h.open_pieces.last mi) (h.open_pieces.first mj) ⟨mi,mj,l⟩ e.symm
  simp only [Function.comp_apply,y] at z
  exact disjoint_left.mp dis z w

end
end Tame.Level

end
