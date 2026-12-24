module

public import Intrexagon.OpposingTrace

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear
variable {A b C e p L t R δ i j : ℝ} {D P Q : Set ℝ} {f : ℝ → Strip} {F : Set Strip}
  {J : Camera} {K : Knot}
variable {Y : Set ℝ} {x y z a d l r : ℝ} {H : Set Z}
variable {g : ℝ → Strip} {u : Z} {X T : Set Z} {w : ℝ}

theorem PreparedTip.last (h : PreparedTip J K p L t R A b C f g P Q Y F) :
    g b = f b := h.equal (mem_insert _ _)

theorem PreparedTip.off (h : PreparedTip J K p L t R A b C f g P Q Y F) :
    (g b).2.2 ≠ 0 := by
  have e := (h.base.fiber.2 h.nz b (Ioo_subset_Icc_self h.frame.cut) rfl).1.here
    (Ioo_subset_Icc_self h.frame.cut)
  rw [h.last,e]
  exact h.nz

theorem endpoint_window (xy : x < y) (edge : x = b ∨ y = b)
    {p : ℝ → Prop} (e : ∀ᶠ i in 𝓝[Icc x y] b, p i) :
    ∃ l r : ℝ, l < r ∧ Icc l r ⊆ Icc x y ∧ Icc l r ∈ 𝓝[Icc x y] b ∧
      (l = b ∨ r = b) ∧ (∀ i ∈ Icc l r, p i) := by
  have w : b ∈ Icc x y := edge.elim (fun h => h ▸ left_mem_Icc.mpr xy.le)
    (fun h => h ▸ right_mem_Icc.mpr xy.le)
  obtain ⟨l,r,q,a,n,k⟩ := Tip.window xy w e
  have m := mem_of_mem_nhdsWithin w n
  obtain ⟨xl,ry⟩ := Icc_subset_Icc_iff q.le |>.mp a
  exact ⟨l,r,q,a,n,edge.imp (fun h => le_antisymm m.1 (h.symm.trans_le xl))
    (fun h => le_antisymm (ry.trans_eq h) m.2),k⟩

theorem first_window (h : HalfFrame g A b C t P Q F) {p : ℝ → Prop}
    (e : ∀ᶠ i in 𝓝[insert b P] b, p i) :
    ∃ l r : ℝ, l < r ∧ Icc l r ⊆ insert b P ∧ Icc l r ∈ 𝓝[insert b P] b ∧
      (l = b ∨ r = b) ∧ (∀ i ∈ Icc l r, p i) := by
  obtain ⟨x,y,z,s,v⟩ := (Tip.intervals h).1
  rw [s] at e ⊢
  exact endpoint_window z v e

theorem near_between (v : Icc l r ∈ 𝓝[D] b) :
    ∀ᶠ s in 𝓝[D] b, s = b ∨ s ∈ Ioo l r := by
  have ends (u : ℝ) : ∀ᶠ x in 𝓝 b, x = u → x = b := by
    by_cases e : b = u
    · exact Eventually.of_forall fun _ m => m.trans e.symm
    exact (eventually_ne_nhds e).mono fun _ x h => (x h).elim
  filter_upwards [v,((ends l).and (ends r)).filter_mono nhdsWithin_le_nhds] with x m h
  exact or_iff_not_imp_left.mpr fun u =>
    ⟨m.1.lt_of_ne (fun k => u (h.1 k.symm)),m.2.lt_of_ne (fun k => u (h.2 k))⟩

def TipProtected (g : ℝ → Strip) (b : ℝ) (P Q : Set ℝ) :=
  ∀ z < (g b).1, ∃ H : Set Z, Convex ℝ H ∧
    (∀ᶠ v in 𝓝 (g b).2, v ∈ belowTrace g Q b z → v ∉ interior H) ∧
    ∀ᶠ s in 𝓝[insert b P] b, (g s).2 ∈ H ∧ (s = b ∨ (s ∈ P ∧
      (s ∈ conflicts g P Q → (interior H).Nonempty)))

theorem TipProtected.of_shields (dust : Graph.CleanPlane J K p) (law : LineLaw J K p .plane)
    (equ : EqOn g f (insert b Q)) (tr : Traced J K p g D P Q)
    (tracks : Tracks g b P (proj J K p))
    (shields : ∀ z < (f b).1, ∃ l r, Icc l r ∈ 𝓝[insert b P] b ∧ r < l+1 ∧
      (∀ u ∈ Icc l r, front J K p u) ∧ Shield f Q (f b).2 z (body J K p l r)) :
    TipProtected g b P Q := by
  intro z low
  have last : g b = f b := equ (mem_insert _ _)
  obtain ⟨l,r,k,short,live,safe⟩ := shields z (by rwa [← last])
  refine ⟨body J K p l r,convex_convexHull ℝ _,?_,?_⟩
  · rw [last]
    filter_upwards [safe] with u z
    rintro ⟨j,m,rfl⟩
    have s := equ m.1
    exact z j (below_last m low) ((congrArg Prod.fst s.symm).trans_le m.2) (congrArg Prod.snd s.symm)
  filter_upwards [tracks _ k,near_between k,self_mem_nhdsWithin] with s x e ms
  refine ⟨x,or_iff_not_imp_left.mpr fun ne => ⟨ms.resolve_left ne,?_⟩⟩
  rintro ⟨a,j,b,v,u⟩
  have o := tr _ a _ b v u
  exact dust.thick law o.aligned o.off o.weak (e.resolve_left ne) short live

theorem PreparedTip.region (h : PreparedTip J K p L t R A b C f g P Q Y F)
    : TipProtected g b P Q := by
  apply TipProtected.of_shields h.base.dust h.base.survey.lines h.equal h.traces h.tracks
  intro z zb
  have n := Ioo_subset_Icc_self h.frame.cut
  obtain ⟨V,v,all⟩ := h.guard.shields h.base h.nz n rfl
    (z := z) (fun _ _ _ l => l.trans_lt zb)
  have y : b ∉ Y := fun m => h.guard.not_cut m rfl
  have q : ∀ᶠ i in 𝓝[insert b P] b, i ∈ V ∧ i ∉ Y :=
    mem_nhdsWithin_of_mem_nhds (inter_mem v (h.guard.outer.1.isClosed.isOpen_compl.mem_nhds y))
  obtain ⟨l,r,lr,d,k,_,inside⟩ := first_window h.frame q
  have sub : Icc l r ⊆ Icc A C := d.trans
    (insert_subset n h.frame.tk.first)
  have ss : Icc l r ⊆ insert b (P \ Y) :=
    fun _ m => (d m).imp_right fun x => ⟨x,(inside _ m).2⟩
  exact ⟨l,r,k,h.base.short (sub (left_mem_Icc.mpr lr.le)) (sub (right_mem_Icc.mpr lr.le)),
    fun _ x => h.base.live _ (sub x),all l r lr (fun _ m => (inside _ m).1) ss⟩

theorem TipProtected.zone (region_low : TipProtected g b P Q)
    (h : MarkedRanks g A b C P Q) (ac : A < C) (small : Thin g (Icc A C) (g b).2)
    (window : ∀ {p : ℝ → Prop}, (∀ᶠ i in 𝓝[insert b P] b, p i) →
      ∃ x y, x < y ∧ Icc x y ⊆ insert b P ∧ Icc x y ∈ 𝓝[insert b P] b ∧
        (x = b ∨ y = b) ∧ (∀ i ∈ Icc x y, p i))
    {D : Set ℝ} (kD : IsCompact D) (sub : D ⊆ belowTimes g Q b z)
    (core : ∀ᶠ v in 𝓝 (g b).2, v ∈ belowTrace g Q b z → v ∈ Tip.shadow g D)
    (low : z < (g b).1) (no : ∀ i ∈ P, (g i).2 = (g b).2 → (g i).1 < z)
    (thin : Graph.Thin T) :
    ∃ X, (∀ᶠ s in 𝓝[insert b P] b, (g s).2 ∈ X) ∧
      ∀ δ > 0, ∃ G, Clearance (g b).2 X (belowTrace g Q b z) T δ G ∧ G (g b).2 ∉ T := by
  obtain ⟨w,l0,d⟩ := exists_between low
  have c := h.tk.cont
  have s := insert_subset h.mb h.tk.first
  have bm := mem_insert b P
  obtain ⟨H,hH,q,region⟩ := region_low _ low
  obtain ⟨x,y,xy,i,n,k,m⟩ := window (region.and
    ((c.fst.mono s b bm).eventually (lt_mem_nhds d)))
  let X := Tip.shadow g (Icc x y)
  have eb := mem_of_mem_nhdsWithin bm n
  have here : (g b).2 ∈ X := ⟨_,eb,rfl⟩
  refine ⟨X,?_,?_⟩
  · filter_upwards [n] with s v using ⟨s,v,rfl⟩
  intro δ p
  apply local_clearance core _ p
  intro ρ p
  suffices ∃ G, Clearance (g b).2 X (Tip.shadow g D) T ρ G by
    obtain ⟨_,a⟩ := this
    have inc : D ⊆ Icc A C := fun _ t => h.tk.last (below_last (sub t) low)
    exact a.skip thin (kD.image_of_continuousOn (c.snd.mono inc)) p
  by_cases b0 : (interior H).Nonempty
  · apply clear_convex hH b0 here _ _ thin p
    · rintro _ ⟨j,v,rfl⟩
      exact (m _ v).1.1
    filter_upwards [q] with v y
    rintro ⟨j,a,rfl⟩
    exact y ⟨j,sub a,rfl⟩
  have cut : Tip.SoleTip X (g b).2 := by
    refine ⟨fun t => (g t).2,x,b,y,xy,k,c.snd.mono (i.trans s),rfl,rfl,?_⟩
    intro j v eq
    rcases (m j v).1.2 with ht|ht
    · exact ht
    exact ((no j ht.1 eq).not_gt (l0.trans (m j v).2)).elim
  have sub' : D ⊆ {i ∈ Q | (g i).1 ≤ z} :=
    fun _ t => ⟨below_last (sub t) low,(sub t).2⟩
  apply h.straight_lower ac small kD sub' l0 cut here _ T p
  rintro j mj a ⟨i,v,e⟩
  rcases (m i v).1.2 with rfl|h
  · exact e.symm
  exact (b0 (h.2 ⟨h.1,j,mj,a.trans (m i v).2,e⟩)).elim

theorem PreparedTip.zone (h : PreparedTip J K p L t R A b C f g P Q Y F)
    (low : z < (g b).1) (no : ∀ i ∈ P, (g i).2 = (g b).2 → (g i).1 < z)
    (thin : Graph.Thin T) :
    ∃ X, (∀ᶠ s in 𝓝[insert b P] b, (g s).2 ∈ X) ∧
      ∀ δ > 0, ∃ G, Clearance (g b).2 X (belowTrace g Q b z) T δ G ∧ G (g b).2 ∉ T := by
  exact h.region.zone h.frame.ranked (h.frame.cut.1.trans h.frame.cut.2) (h.frame.thin _)
    (fun e => first_window h.frame e) (below_compact h.frame z) (Subset.refl _)
    (Eventually.of_forall fun _ => id) low no thin

end
end Tame.Level

end
