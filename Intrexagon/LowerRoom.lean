module

public import Intrexagon.GuardBody

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear
variable {A b C e p L t R i j : ℝ} {D P Q : Set ℝ} {f : ℝ → Strip} {F : Set Strip} {J : Camera}
  {K : Knot}
variable {Y : Set ℝ} {x y z a d l r : ℝ} {H : Set Z}

def Shield (f : ℝ → Strip) (Q : Set ℝ) (u : Z) (z : ℝ) (H : Set Z) :=
  ∀ᶠ v in 𝓝 u, ∀ j ∈ Q, (f j).1 ≤ z → (f j).2 = v → v ∉ interior H

theorem compact_below {g : ℝ → ℝ} (c : IsCompact D) (v : ContinuousOn g D)
    (h : ∀ j ∈ D, g j < z) : ∃ x < z, ∀ j ∈ D, g j < x := by
  rcases D.eq_empty_or_nonempty with rfl|k
  · exact ⟨z-1,sub_lt_self _ one_pos,fun _ m => (notMem_empty _ m).elim⟩
  obtain ⟨j,m,y⟩ := c.exists_isMaxOn k v
  obtain ⟨x,l,a⟩ := exists_between (h j m)
  exact ⟨x,a,fun _ v => (y v).trans_lt l⟩

theorem OrdinaryData.last (h : OrdinaryData J K p L t R A b C f P Q F) :
    IsCompact (insert b Q) ∧ insert b Q ⊆ Icc A C := by
  obtain ⟨_,_,_,y,_⟩ := (Tip.intervals h.frame).2
  exact ⟨by rw [y]; exact isCompact_Icc,
    insert_subset (Ioo_subset_Icc_self h.frame.cut) h.frame.tk.last⟩

theorem OrdinaryData.higher_gap (h : OrdinaryData J K p L t R A b C f P Q F)
    (m : i ∈ P) (y : (f i).2 = (f b).2) :
    ∃ z > (f i).1, ∀ j ∈ insert b Q, (f j).2 = (f b).2 → (f j).1 ≤ z → (f j).1 < (f i).1 := by
  have h0 : i ≠ b := by
    rcases h.frame.div with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact m.2.ne
    exact m.1.ne'
  have k := h.last.1.image_of_continuousOn (h.frame.tk.cont.mono h.last.2)
  have out : f i ∉ f '' insert b Q := by
    rintro ⟨j,v,e⟩
    obtain rfl := h.frame.tk.inj (h.last.2 v) (h.frame.tk.first m) e
    exact v.elim h0 (disjoint_left.mp (split_disjoint h.frame.div) m)
  obtain ⟨ρ,q,r⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (k.isClosed.isOpen_compl.mem_nhds out)
  refine ⟨(f i).1+ρ,lt_add_of_pos_right _ q,?_⟩
  intro j v g l
  by_contra! no
  have w : f j ∈ closedBall (f i) ρ := by
    rw [mem_closedBall,Prod.dist_eq,g,y,dist_self,max_le_iff,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr no)]
    exact ⟨by linarith,q.le⟩
  exact r w (mem_image_of_mem _ v)

theorem OrdinaryData.lower_bound (h : OrdinaryData J K p L t R A b C f P Q F)
    (n : ordinate J K p b ≠ 0) (m : i ∈ Icc A C) (y : (f i).2 = (f b).2)
    (g : ∀ j ∈ insert b Q, (f j).2 = (f b).2 → (f j).1 ≤ z → (f j).1 < (f i).1) :
    ∃ w < alt J K p i, ∀ᶠ v in 𝓝 (f b).2,
      ∀ j ∈ Q, (f j).1 ≤ z → (f j).2 = v → proj J K p j = v ∧ alt J K p j < w := by
  let D := {j ∈ insert b Q | (f j).1 ≤ z}
  have sub : D ⊆ Icc A C := fun _ a => h.last.2 a.1
  have c : IsCompact D := h.last.1.of_isClosed_subset
    ((h.frame.tk.cont.fst.mono h.last.2).preimage_isClosed_of_isClosed
      h.last.1.isClosed (isClosed_Iic (a := z))) (fun _ v => v.1)
  have k := visits_compact c (h.frame.tk.cont.mono sub) (f b).2
  have l (j) (v : j ∈ visits f D (f b).2) : alt J K p j < alt J K p i :=
    ((h.fiber.2 n i m y).2 j (sub v.1) v.2 (g j v.1.1 v.2 v.1.2)).lt
  have ct : ContinuousOn (alt J K p) (Icc A C) :=
    fun _ a => (alt_ct (h.live _ a)).continuousWithinAt
  obtain ⟨w,pos,v⟩ := compact_below k (ct.mono (fun _ m => sub m.1)) l
  have near (j) (mj : j ∈ D) (e : (f j).2 = (f b).2) :
      ∀ᶠ u in 𝓝[D] j, proj J K p u = (f u).2 ∧ alt J K p u < w := by
    have a := (h.fiber.2 n _ (sub mj) e).1
    filter_upwards [a.filter_mono (nhdsWithin_mono j sub),
      (ct.mono sub j mj).eventually (gt_mem_nhds (v j ⟨mj,e⟩))] with u p q using ⟨p.symm,q⟩
  obtain ⟨ρ,r,k⟩ := Tip.localize c (h.frame.tk.cont.snd.mono sub) near
  refine ⟨w,pos,?_⟩
  filter_upwards [ball_mem_nhds (f b).2 r] with u q j a l e
  subst u
  exact k _ ⟨mem_insert_of_mem _ a,l⟩ q

theorem GuardAt.shields (r0 : GuardAt J K p A b C P Q Y)
    (h : OrdinaryData J K p L t R A b C f P Q F) (n : ordinate J K p b ≠ 0)
    (m : i ∈ Icc A C) (y : (f i).2 = (f b).2)
    (g : ∀ j ∈ insert b Q, (f j).2 = (f b).2 → (f j).1 ≤ z → (f j).1 < (f i).1) :
    ∃ V ∈ 𝓝 i, ∀ l r : ℝ, l < r → Icc l r ⊆ V → Icc l r ⊆ insert b (P \ Y) →
      Shield f Q (f b).2 z (body J K p l r) := by
  obtain ⟨w,q,t⟩ := h.lower_bound n m y g
  refine ⟨{x | w < alt J K p x},(alt_ct (h.live i m)).eventually (lt_mem_nhds q),?_⟩
  intro l r lr v s
  filter_upwards [t] with u a j b l e
  obtain ⟨q,p⟩ := a j b l e
  rw [← q]
  exact r0.protect h n lr s b (fun _ x => p.trans (v x))

def nearbyHull (p : ℝ → Z) (P : Set ℝ) (b s : ℝ) :=
  convexHull ℝ (p '' (P ∩ ball b (2 * dist s b)))

structure PushZone (f : ℝ → Strip) (P Q : Set ℝ) (z : ℝ) (u : Z)
    (Zon : ℝ → Set Z) (V : Set ℝ) (H : Set Z) (a : ℝ) : Prop where
  shape : Convex ℝ H
  thick : (interior H).Nonempty
  touch : u ∈ H
  rim : u ∉ interior H
  shield : Shield f Q u a H
  piece : ∀ i ∈ V, i ∈ P ∧ z < (f i).1 ∧ (f i).1 < a ∧ (f i).2 ∈ H ∧ H ⊆ Zon i

theorem OrdinaryContact.hull {U : Set ℝ} (cc : OrdinaryContact J K p f D i j)
    (tk : Pieces f D P Q) (tar : Target J K p L t R) (sub : D ⊆ Icc L R)
    (dust : Graph.CleanPlane J K p) (laws : LineLaw J K p .plane)
    (ib : i ≠ b) (w : U ∈ 𝓝 i) (inside : U ⊆ P) :
    ∃ l r, l < r ∧ Icc l r ⊆ U ∧ (interior (body J K p l r)).Nonempty ∧
      (f i).2 ∈ body J K p l r ∧
      ∀ᶠ k in 𝓝[D] i, k ∈ P ∧ (f k).2 ∈ body J K p l r ∧
        body J K p l r ⊆ nearbyHull (proj J K p) P b k := by
  obtain ⟨ρ,d0,d1⟩ := exists_between (lt_two_mul_self (dist_pos.mpr ib))
  obtain ⟨ε,pos,s⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem w (isOpen_ball.mem_nhds (show i ∈ ball b ρ from d0)))
  rw [Real.closedBall_eq_Icc] at s
  have li := sub_lt_self i pos
  have ir := lt_add_of_pos_right i pos
  have lr := li.trans ir
  have inc := (s.trans inter_subset_left).trans inside
  have whole := (inc.trans tk.first).trans sub
  have big := dust.thick laws cc.aligned cc.off cc.weak ⟨li,ir⟩
    (tar.small (whole (left_mem_Icc.mpr lr.le)).1 (whole (right_mem_Icc.mpr lr.le)).2)
    (fun _ e => tar.live _ (whole e))
  refine ⟨_,_,lr,s.trans inter_subset_left,big,?_,?_⟩
  · rw [cc.high.here (tk.first (inc ⟨li.le,ir.le⟩))]
    exact in_body _ _ _ ⟨li.le,ir.le⟩
  have ct : Continuous (fun x => 2 * dist x b) := by fun_prop
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds li ir),cc.high,
    mem_nhdsWithin_of_mem_nhds ((ct.tendsto _).eventually (lt_mem_nhds d1))] with k m c e
  refine ⟨inc m,c.symm ▸ in_body _ _ _ m,convexHull_mono (image_mono ?_)⟩
  exact fun _ v => ⟨inc v,ball_subset_ball e.le (s v).2⟩

theorem Shield.push {u : Z} {Zon : ℝ → Set Z} (sh : Shield f Q u a H)
    (tk : Pieces f D P Q) (mi : i ∈ P) (mj : j ∈ Q) (e : (f j).2 = u)
    (lo : (f j).1 < (f i).1) (low : z < (f i).1) (high : (f i).1 < a)
    (c : Convex ℝ H) (big : (interior H).Nonempty) (touch : u ∈ H)
    (ne : ∀ᶠ k in 𝓝[D] i, k ∈ P ∧ (f k).2 ∈ H ∧ H ⊆ Zon k) :
    ∃ V ∈ 𝓝[D] i, ∃ H a, PushZone f P Q z u Zon V H a := by
  let V := {k ∈ P | z < (f k).1 ∧ (f k).1 < a ∧ (f k).2 ∈ H ∧ H ⊆ Zon k}
  refine ⟨V,?_,H,a,c,big,touch,sh.self_of_nhds j mj (lo.trans high).le e,sh,fun _ v => v⟩
  filter_upwards [ne,(tk.cont.fst i (tk.first mi)).eventually (Ioo_mem_nhds low high)]
    with k h w using ⟨h.1,w.1,w.2,h.2⟩

theorem GuardAt.push_zone (r0 : GuardAt J K p A b C P Q Y)
    (h : OrdinaryData J K p L t R A b C f P Q F) (n : ordinate J K p b ≠ 0)
    (m : i ∈ P \ Y) (y : (f i).2 = (f b).2) (g : z < (f i).1)
    (mj : j ∈ Q) (e : (f j).2 = (f i).2) (lo : (f j).1 < (f i).1) :
    ∃ V ∈ 𝓝[Icc A C] i, ∃ H a,
      PushZone f P Q z (f b).2 (nearbyHull (proj J K p) P b) V H a := by
  have mi := h.frame.tk.first m.1
  have cc := h.traces _ m.1 _ mj lo e.symm
  obtain ⟨a,ia,gap⟩ := h.higher_gap m.1 y
  obtain ⟨W,w,ss⟩ := r0.shields h n mi y gap
  have ib : i ≠ b := by
    rcases h.frame.div with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact m.1.2.ne
    exact m.1.1.ne'
  obtain ⟨l,r,lr,inc,big,touch,ne⟩ := cc.hull h.frame.tk h.target
    (Icc_subset_Icc h.bounds.1 h.bounds.2) h.dust h.survey.lines ib
    (inter_mem w (r0.opened.mem_nhds m)) (fun _ v => v.2.1)
  have shield := ss l r lr (inc.trans inter_subset_left)
    (fun _ v => mem_insert_of_mem _ (inc v).2)
  exact shield.push h.frame.tk m.1 mj (e.trans y) lo g ia
    (convex_convexHull ℝ _) big (y ▸ touch) ne

end
end Tame.Level

end
