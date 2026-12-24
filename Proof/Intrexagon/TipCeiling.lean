module

public import Intrexagon.OneSidedTip

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Tip
open Set Filter Topology Metric Level Flow Turn Stack
noncomputable section

def MissHeight (f : ℝ → Strip) (D : Set ℝ) (u : Z) (z : ℝ) :=
  ∀ i ∈ D, (f i).2 = u → (f i).1 ≠ z

structure Ceiling (f : ℝ → Strip) (A b C : ℝ) (P Q : Set ℝ) (F : Set Strip) (z : ℝ) : Prop where
  high : (f b).1 < z
  safe : ∀ x : Strip, (f b).1 ≤ x.1 → x.1 ≤ z → x ∉ F
  below : ∀ i ∈ P, (f i).2 = (f b).2 → (f i).1 < z
  above : ∀ j ∈ Q, (f j).2 = (f b).2 → z < (f j).1
  free : MissHeight f (Icc A C) (f b).2 z

variable {A b C e i j l r z : ℝ} {P Q : Set ℝ} {f : ℝ → Strip} {F : Set Strip} {u : Z}

theorem peak (h : Site f A b C P Q F) (hit : Rises f P b) :
    ∃ i ∈ P, (f i).2 = (f b).2 ∧ (f b).1 < (f i).1 ∧
      ∀ j ∈ P, (f j).2 = (f b).2 → (f j).1 ≤ (f i).1 := by
  obtain ⟨c,s⟩ := And.intro h.compact.1 h.sub.1
  have v := (h.tk.cont.mono s).snd.preimage_isClosed_of_isClosed c.isClosed
    (isClosed_singleton (x := (f b).2))
  obtain ⟨x,mx,a,l⟩ := hit
  have t : x ∈ insert b P ∩ (fun j => (f j).2) ⁻¹' {(f b).2} := ⟨mem_insert_of_mem _ mx,a⟩
  obtain ⟨i,⟨mi,e⟩,u⟩ := (c.of_isClosed_subset v inter_subset_left).exists_isMaxOn
    ⟨_,t⟩ (h.tk.cont.fst.mono (inter_subset_left.trans s))
  have r : (f b).1 < (f i).1 := l.trans_le (u t)
  exact ⟨i,(mem_insert_iff.mp mi).resolve_left (fun z => r.ne (by rw [z])),e,r,
    fun j mj eq => u ⟨mem_insert_of_mem _ mj,eq⟩⟩

theorem ceiling (h : Site f A b C P Q F) (ord : WholeBefore f P Q) (hit : Rises f P b) :
    ∃ z, Ceiling f A b C P Q F z := by
  obtain ⟨i,mi,eq,lt,mx⟩ := peak h hit
  obtain ⟨c,s,ds⟩ := And.intro h.compact.2 (And.intro h.sub.2 h.dis)
  have out : f i ∉ F ∪ f '' insert b Q := by
    rintro (m|⟨j,m,e⟩)
    · exact lt.not_ge (h.room.1 i mi m eq)
    have w := h.tk.inj (s m) (h.tk.first mi) e
    subst j
    exact disjoint_left.mp ds mi ((mem_insert_iff.mp m).resolve_left fun x => lt.ne (by rw [x]))
  have cl := h.closed.union (c.image_of_continuousOn (h.tk.cont.mono s)).isClosed
  obtain ⟨ρ,pos,n⟩ := Metric.mem_nhds_iff.mp (cl.isOpen_compl.mem_nhds out)
  let z := (f i).1 + ρ / 2
  have g : (f i).1 < z := lt_add_of_pos_right _ (half_pos pos)
  have near (x : Strip) (e : x.2 = (f i).2) (l : (f i).1 ≤ x.1) (r : x.1 ≤ z) :
      x ∉ F ∪ f '' insert b Q := by
    apply n
    rw [mem_ball,Prod.dist_eq,max_lt_iff,e,dist_self,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr l)]
    exact ⟨by unfold z at r; linarith,pos⟩
  have safe := h.slab (f b) (z,(f i).2) h.avoid
    (fun m => near (z,(f i).2) rfl g.le le_rfl (Or.inl m))
  have low : ∀ j ∈ P, (f j).2 = (f b).2 → (f j).1 < z :=
    fun j mj e => (mx j mj e).trans_lt g
  have high : ∀ j ∈ Q, (f j).2 = (f b).2 → z < (f j).1 := by
    intro j mj e
    have y := e.trans eq.symm
    exact lt_of_not_ge fun k => near _ y (ord _ mi _ mj y.symm) k
      (Or.inr ⟨j,mem_insert_of_mem _ mj,rfl⟩)
  refine ⟨z,lt.trans g,safe,low,high,?_⟩
  intro j mj e
  rcases h.cover j mj e with (rfl|p)|(rfl|q)
  · exact (lt.trans g).ne
  · exact (low j p e).ne
  · exact (lt.trans g).ne
  exact (high j q e).ne'

end
end Tame.Tip

end
