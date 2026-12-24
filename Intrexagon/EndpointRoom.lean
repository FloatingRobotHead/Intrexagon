module

public import Intrexagon.SignedGuards

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

def SplitAt (A b C : ℝ) (P Q : Set ℝ) :=
  (P = Ico A b ∧ Q = Ioc b C) ∨ (P = Ioc b C ∧ Q = Ico A b)

def SafeSlab (F : Set Strip) :=
  ∀ x y : Strip, x ∉ F → y ∉ F → ∀ z : Strip, x.1 ≤ z.1 → z.1 ≤ y.1 → z ∉ F

theorem above_safe : SafeSlab abovePlane :=
  fun _ _ _ n _ _ l m => n (le_trans m l)

theorem below_safe : SafeSlab belowPlane :=
  fun _ _ n _ _ l _ m => n (le_trans l m)

structure HalfFrame (f : ℝ → Strip) (A b C e : ℝ) (P Q : Set ℝ) (F : Set Strip) : Prop where
  cut : b ∈ Ioo A C
  div : SplitAt A b C P Q
  tk : Pieces f (Icc A C) P Q
  thin : ∀ v, Thin f (Icc A C) v
  closed : IsClosed F
  slab : SafeSlab F
  avoid : f b ∉ F
  locked : ∀ i ∈ Icc A C, f i ∈ F → i = e
  room : EndRoom f P Q b F

variable {A b C e i j η : ℝ} {P Q : Set ℝ} {f : ℝ → Strip} {F : Set Strip} {M : Strip ≃ₜ Strip}

theorem locked_image (fix : EqOn M id F) (mi : M (f i) ∈ F) :
    M (f i) = f i ∧ f i ∈ F := by
  have z : M (M (f i)) = M (f i) := fix mi
  have v := M.injective z
  exact ⟨v,v ▸ mi⟩

theorem HalfFrame.near (h : HalfFrame f A b C e P Q F) :
    ∀ᶠ x in 𝓝 (f b), (e ∈ P → f e ∈ F → (f e).2 = x.2 → (f e).1 ≤ x.1) ∧
      (e ∈ Q → f e ∈ F → (f e).2 = x.2 → x.1 ≤ (f e).1) := by
  by_cases eq : (f e).2 = (f b).2
  · by_cases g : f e ∈ F
    · have ne : (f e).1 ≠ (f b).1 := fun z => h.avoid ((Prod.ext z eq : f e = f b) ▸ g)
      rcases ne.lt_or_gt with lt|lt
      · filter_upwards [(continuous_fst.tendsto (f b)).eventually (lt_mem_nhds lt)] with x hx
        exact ⟨fun _ _ _ => le_of_lt hx,fun m => (lt.not_ge (h.room.2 e m g eq)).elim⟩
      filter_upwards [(continuous_fst.tendsto (f b)).eventually (gt_mem_nhds lt)] with x hx
      exact ⟨fun m => (lt.not_ge (h.room.1 e m g eq)).elim,fun _ _ _ => le_of_lt hx⟩
    exact Eventually.of_forall fun _ => ⟨fun _ m => (g m).elim,fun _ m => (g m).elim⟩
  filter_upwards [(continuous_snd.tendsto (f b)).eventually_ne (Ne.symm eq)] with x n
  exact ⟨fun _ _ y => (n y.symm).elim,fun _ _ y => (n y.symm).elim⟩

theorem HalfFrame.stable (h : HalfFrame f A b C e P Q F) :
    ∃ η > 0, ∀ M : Strip ≃ₜ Strip, Stack.Small M η → EqOn M id F →
      (∀ v, Thin (M ∘ f) (Icc A C) v) → HalfFrame (M ∘ f) A b C e P Q F := by
  obtain ⟨η,pos,g⟩ := Metric.mem_nhds_iff.mp h.near
  refine ⟨η,pos,?_⟩
  intro M small fix thin
  have w := g (show M (f b) ∈ ball (f b) η from small _)
  refine ⟨h.cut,h.div,h.tk.mapped M,thin,h.closed,h.slab,fun z => h.avoid (locked_image fix z).2,
    fun _ m z => h.locked _ m (locked_image fix z).2,?_,?_⟩
  · intro i mi t
    obtain ⟨eq,u⟩ := locked_image fix t
    obtain rfl := h.locked i (h.tk.first mi) u
    simp only [Function.comp_apply,eq]
    exact w.1 mi u
  intro i mi t
  obtain ⟨eq,u⟩ := locked_image fix t
  obtain rfl := h.locked i (h.tk.last mi) u
  simp only [Function.comp_apply,eq]
  exact w.2 mi u

variable {J : Camera} {K : Knot} {m : Mode} {L t R p ε : ℝ}

theorem SplitAt.pieces {k : ℝ → Strip} (h : SplitAt A b C P Q) (hb : b ∈ Ioo A C)
    (cont : ContinuousOn k (Icc A C)) (inj : InjOn k (Icc A C)) : Pieces k (Icc A C) P Q := by
  have u : Ico A b ⊆ Icc A C := fun _ a => ⟨a.1,(a.2.trans hb.2).le⟩
  have w : Ioc b C ⊆ Icc A C := fun _ a => ⟨(hb.1.trans a.1).le,a.2⟩
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨isCompact_Icc,cont,inj,u,w⟩
  exact ⟨isCompact_Icc,cont,inj,w,u⟩

theorem SignedCut.left_frame (h : SignedCut J K p m L b t P Q f abovePlane)
    (r : OrderedSides J K p m L t R) (v : Survey J K p t m)
    (u : Parted J K p L t R ε f) (s : Split J K p) (hb : b ∈ Ioo L t) :
    HalfFrame f L b t t P Q abovePlane := by
  have cut : SplitAt L b t P Q := h.source.order
  have a := r.track v.reg.v
  have d : Icc L t ⊆ Icc L R := Icc_subset_Icc_right r.tr.le
  refine ⟨hb,cut,(cut.pieces hb (a.cont.mono d) (a.inj.mono d)).lower u.left,?_,
    above_closed,above_safe,(u.split.below b ⟨hb.1.le,hb.2⟩).not_ge,?_,h.room⟩
  · exact fun z => thin_on (fun _ m => (u.left.fixed m).symm) ((s.thin r.short r.live z).mono d)
  intro i mi l
  exact mi.2.eq_or_lt.resolve_right fun it => (u.split.below i ⟨mi.1,it⟩).not_ge l

theorem Parted.thin_right (u : Parted J K p L t R ε f)
    (r : OrderedSides J K p m L t R) (s : Split J K p) (z : Z) : Thin f (Icc t R) z := by
  have d : Icc t R ⊆ Icc L R := Icc_subset_Icc_left r.lt.le
  have same : ∀ {i j}, i ∈ Icc t R → j ∈ Icc t R → (f i).2 = (f j).2 →
      proj J K p i = proj J K p j := fun mi mj e =>
    r.refines u.sign (d mi) (d mj) ((u.right.fixed mi).symm.trans (e.trans (u.right.fixed mj)))
  intro i mi j mj lt x y
  obtain ⟨w,mw,n⟩ := s.thin r.short r.live (proj J K p i) _ (d mi) _ (d mj)
    lt rfl (same mj mi (y.trans x.symm))
  exact ⟨w,mw,fun e => n (same (Icc_subset_Icc mi.1 mj.2 (Ioo_subset_Icc_self mw))
    mi (e.trans x.symm))⟩

theorem SignedCut.right_frame (h : SignedCut J K p m t b R P Q f belowPlane)
    (r : OrderedSides J K p m L t R) (v : Survey J K p t m)
    (u : Parted J K p L t R ε f) (s : Split J K p) (hb : b ∈ Ioo t R) :
    HalfFrame f t b R t P Q belowPlane := by
  have cut : SplitAt t b R P Q := h.source.order
  have a := r.shift_track v.reg.v u.sign
  have d : Icc t R ⊆ Icc L R := Icc_subset_Icc_left r.lt.le
  refine ⟨hb,cut,(cut.pieces hb (a.cont.mono d) (a.inj.mono d)).lower u.right,
    u.thin_right r s,below_closed,below_safe,(u.split.above b ⟨hb.1,hb.2.le⟩).not_ge,?_,h.room⟩
  intro i mi l
  exact (mi.1.eq_or_lt.resolve_right fun it => (u.split.above i ⟨it,mi.2⟩).not_ge l).symm

end
end Tame.Level

end
