module

public import Intrexagon.Framed

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Clear
open Set Filter Topology Metric Flow Turn Stack Engulf
noncomputable section

open Level
variable {A b C e p L t R ε δ i j : ℝ} {P Q : Set ℝ} {f : ℝ → Strip} {F : Set Strip}
  {J : Tame.Placed.Camera} {K : Knot} {M : Strip ≃ₜ Strip}
variable {Y : Set ℝ} {x y z a d l : ℝ} {H : Set Z}
variable {g : ℝ → Strip} {u : Z} {X : Set Z} {w γ ρ : ℝ}
variable {G : Z ≃ₜ Z}

theorem CutShift.framed (a : CutShift g A b C P Q F G M z w ρ γ X)
    (h : Pieces g (Icc A C) P Q) (mb : b ∈ Icc A C) (q : WeakErrors g (Icc A C) P Q) :
    FramedErrors (M ∘ g) (Icc A C) P Q := by
  apply parallel_errors h q a.axis
  intro i m j n l e
  obtain ⟨x,y,_,p⟩ := a.survives h mb m n l e
  exact ⟨x,y,p⟩

theorem CutShift.no_cut (a : CutShift g A b C P Q F G M z w ρ γ X)
    (h : Pieces g (Icc A C) P Q) (mb : b ∈ Icc A C) :
    ((M ∘ g) b).2 ∉ ErrorFootprint (M ∘ g) P Q := by
  rintro ⟨i,⟨m,j,n,l,e⟩,y⟩
  exact (a.survives h mb m n l e).2.2.1 y

theorem CutShift.thin (a : CutShift g A b C P Q F G M z w ρ γ X)
    (h : Pieces g (Icc A C) P Q) (thin : ∀ v, Thin g (Icc A C) v) (v : Z) : Thin (M ∘ g) (Icc A C) v := by
  apply thin_of_changed ordConnected_Icc thin
  intro s m n
  obtain ⟨_,_,y⟩ := (a.lift.inspect h.cont m).resolve_left fun k => n (k.at_point m)
  exact ⟨_,y⟩

theorem prepared : PreparedMoves := by
  intro J K p L t R A b C f g P Q Y F h δ pos
  obtain ⟨ε,e,stable⟩ := h.frame.stable
  have q := half_pos pos
  obtain ⟨G,M,z,w,ρ,γ,X,a,fix,m⟩ := shift_exists h (lt_min e q)
  have mb := Ioo_subset_Icc_self h.frame.cut
  have fr := stable M (fun x => (m x).trans_le (min_le_left _ _)) a.lift.fixed (a.thin h.frame.tk h.frame.thin)
  have y : (M ∘ g) t ∈ F → ((M ∘ g) t).2 ∉ ErrorFootprint (M ∘ g) P Q := by
    rintro pin ⟨i,⟨mi,j,mj,l,e⟩,hit⟩
    obtain ⟨x,y,_,s⟩ := a.survives h.frame.tk mb mi mj l e
    apply h.center (locked_image a.lift.fixed pin).2
    refine ⟨i,⟨mi,j,mj,x,y⟩,?_⟩
    have mt : t ∈ Icc A C := by
      rcases h.base.endpoints with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact ⟨h.base.target.lt.le,le_rfl⟩
      exact ⟨le_rfl,h.base.target.tr.le⟩
    have ct : (M (g t)).2 = (g t).2 := by
      rcases a.lift.inspect h.frame.tk.cont mt with v|⟨_,_,v⟩
      · rw [v.at_point mt]
      rw [v.self_of_nhdsWithin mt,fix]
    simp only [Function.comp_apply,ct] at hit
    rcases s with ⟨v,_⟩|⟨v,_⟩
    · rwa [v.at_point (h.frame.tk.first mi)] at hit
    exact G.injective (((v.here (h.frame.tk.first mi)).symm.trans hit).trans fix.symm)
  have w := a.framed h.frame.tk mb h.weak
  obtain ⟨N,d,s,k,o,x⟩ := w.open_motion fr y (a.no_cut h.frame.tk mb) _ q
  exact ⟨_,a.lift.approx.trans d,small_pair (fun u => (m u).trans_le (min_le_right _ _)) s,
    fixed_trans a.lift.fixed k,o,x⟩

theorem ordinary : OrdinaryMoves := fun h _ => prepared.clear h

end
end Tame.Clear

namespace Tame.Level
open Set Filter Topology Chord Placed Support Flow Turn Stack
noncomputable section
variable {A b C e p L t R ε δ i j : ℝ} {P Q : Set ℝ} {f : ℝ → Strip} {F : Set Strip}
  {J : Camera} {K : Knot} {M : Strip ≃ₜ Strip} {m : Mode}

theorem Parted.center_height (u : Parted J K p L t R ε f)
    (r : Target J K p L t R) (v : Chosen J K p t) : (f t).2.2 = 0 :=
  (congrArg Prod.snd (u.left.fixed (show t ∈ Icc L t from ⟨r.lt.le,le_rfl⟩))).trans (chosen_zero v)

theorem SignedCut.plane (h : SignedCut J K p .plane A b C P Q f F)
    (r : Target J K p L t R) (v : Survey J K p t .plane)
    (d : Graph.CleanPlane J K p) (ends : (A = L ∧ C = t) ∨ (A = t ∧ C = R))
    (a : HalfRead J K p f (Icc A C)) (fr : HalfFrame f A b C t P Q F)
    (fix : f t ∈ F) (z : (f t).2.2 = 0) : OpenMotion f A C P Q F := by
  have bounds : L ≤ A ∧ C ≤ R := by
    rcases ends with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨le_rfl,r.tr.le⟩
    exact ⟨r.lt.le,le_rfl⟩
  have c : ContinuousOn (ordinate J K p) (Icc A C) :=
    r.cont_proj.snd.mono (Icc_subset_Icc bounds.1 bounds.2)
  obtain ⟨η,pη,fib⟩ := a.cut_fiber fr c
  obtain ⟨ρ,pρ,stable⟩ := fr.stable
  intro δ pos
  have hp := half_pos pos
  obtain ⟨γ,pg,gmin⟩ := exists_between (lt_min (lt_min hp pρ) pη)
  obtain ⟨⟨gd,gr⟩,ge⟩ := (lt_min_iff.mp gmin).imp_left lt_min_iff.mp
  obtain ⟨M,g,x,k⟩ := h.motion γ pg
  have frame := stable M (fun u => (g.short u).trans gr) g.fixed (g.thin _ _ Subset.rfl fr.thin)
  have tr := h.trace r v bounds.1 bounds.2 a fr.tk g x
  have data : OrdinaryData J K p L t R A b C (M ∘ f) P Q F :=
    ⟨r,v.base,d,ends,.inl h.source,frame,.inl (by simpa only [Function.comp_apply,g.fixed fix,id_eq] using fix),
      fun _ err => (tr.errors frame.tk d.sparse).off _ err
        ((congrArg (fun u : Strip => u.2.2) (g.fixed fix)).trans z),
      fun n e => n ((congrArg Prod.snd e.symm).trans
        ((congrArg (fun u : Strip => u.2.2) (g.fixed fix)).trans z)),
      tr,tr.errors frame.tk d.sparse,fib γ ge M g k⟩
  obtain ⟨N,u,s,y,o,ts⟩ := Clear.prepared.clear data _ hp
  exact ⟨M.trans N,g.appr.trans u,small_pair (fun u => (g.short u).trans gd) s,
    fixed_trans g.fixed y,o,ts⟩

theorem plane_guards (tip : TipRepair)
    (v : Survey J K p t .plane) (sp : Split J K p) (d : Graph.CleanPlane J K p) :
    GuardMotions J K p t .plane := by
  constructor
  · intro L R ε f b r u _ hb g
    obtain ⟨P,Q,h⟩ := g.signed r v sp u hb
    have frame := h.left_frame r v u sp hb
    have z := u.center_height r.toTarget v.reg.v
    have openLeft := h.plane r.toTarget v d (Or.inl ⟨rfl,rfl⟩)
      (u.read_left r.toTarget) frame u.split.zero.ge z
    exact (frame.finish tip openLeft).left
  intro L R ε f b r u _ hb g
  obtain ⟨P,Q,h⟩ := g.signed r v sp u hb
  have frame := h.right_frame r v u sp hb
  have z := u.center_height r.toTarget v.reg.v
  have openRight := h.plane r.toTarget v d (Or.inr ⟨rfl,rfl⟩)
    (u.read_right r v.reg.v) frame u.split.zero.le z
  exact (frame.finish tip openRight).right

theorem all_guards (tip : TipRepair)
    (v : Survey J K p t m) (sp : Split J K p) (d : Dust J K p m) :
    GuardMotions J K p t m := by
  cases m with
  | straight => exact tip.straight v sp
  | plane => exact plane_guards tip v sp (d rfl)

theorem TwoCutMoves.cuts (two : TwoCutMoves) (tip : TipRepair) :
    CutCases := by
  intro J K t C m a no
  by_cases box : View.BoxAt K t
  · exact Eventually.of_forall fun _ _ _ => box
  filter_upwards [a.listed,a.all_layers,a.dust,split_generic a.1] with q list dc d sp v form
  have h : Survey J K q t m := ⟨v,list,dc v.v,no⟩
  have rev : ¬ View.BoxAt K.back (backwards t) := fun b => box (View.box_back_iff.mp b)
  have sb := split_back sp
  exact (two h box sp d.1).box (two h.back rev sb d.2) v.v sp
    (fun s => (all_guards tip h sp d.1).box v.v h.levels no sp d.1 s)
    (fun s => (all_guards tip h.back sb d.2).box v.v.back h.back.levels h.back.absent sb d.2 s)
    box form

end
end Tame.Level

end
