module

public import Intrexagon.CoincidentLevel

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Tip
open Set Filter Topology Metric Level Flow Turn Stack
noncomputable section

variable {A b C e i j l r z : ℝ} {P Q D : Set ℝ} {f : ℝ → Strip} {u : Z}
variable {a d ρ : ℝ}
variable {X E : Set Z}

structure AboveGate (f : ℝ → Strip) (P : Set ℝ) (b z : ℝ) (E : Set Z) : Prop where
  comp : IsCompact E
  conn : IsPreconnected E
  hit : (f b).2 ∈ E
  other : ∃ v ∈ E, v ≠ (f b).2
  fromP : ∀ v ∈ E, ∃ i ∈ P, z ≤ (f i).1 ∧ (f i).2 = v
  near : ∃ ρ > 0, ∀ i ∈ P, z ≤ (f i).1 → dist (f i).2 (f b).2 < ρ → (f i).2 ∈ E

structure BelowGate (f : ℝ → Strip) (Q : Set ℝ) (b z : ℝ) (X : Set Z) : Prop where
  tip : SoleTip X (f b).2
  hit : (f b).2 ∈ X
  fromQ : ∀ v ∈ X, ∃ i ∈ Q, (f i).1 < z ∧ (f i).2 = v
  near : ∃ ρ > 0, ∀ i ∈ Q, (f i).1 ≤ z → dist (f i).2 (f b).2 < ρ → (f i).2 ∈ X

theorem Gate.above (g : Gate f A C Q b d z) (h : DoubleSite f A C P Q b d) :
    ∃ E, AboveGate f P b z E := by
  let D := {i ∈ P | z ≤ (f i).1}
  let B := shadow f D
  let E := closure (connectedComponentIn B (f b).2)
  have pd : D ⊆ P := fun _ m => m.1
  have sub := pd.trans h.tk.first
  have c := h.tk.cont.snd.mono sub
  have k : IsCompact D := h.cp.of_isClosed_subset
    ((h.tk.cont.fst.mono h.tk.first).preimage_isClosed_of_isClosed h.cp.isClosed isClosed_Ici) pd
  have kc : IsCompact B := k.image_of_continuousOn c
  have inc : E ⊆ B := closure_minimal (connectedComponentIn_subset _ _) kc.isClosed
  have md : d ∈ D := ⟨h.both'.1,g.high.le⟩
  have hit : (f b).2 ∈ B := ⟨d,md,g.same.symm⟩
  have inside (i) (mi : i ∈ D) (e : (f i).2 = (f b).2) :
      ∃ x y, x < y ∧ Icc x y ⊆ D ∧ Icc x y ∈ 𝓝[D] i ∧ shadow f (Icc x y) ⊆ E := by
    have lt := mi.2.lt_of_ne (g.free i (sub mi) e).symm
    have cont := h.tk.cont.fst.mono h.tk.first
    obtain ⟨x,y,l,w,n,_,t⟩ := (h.p.windows (f := f)).window mi.1 e
      ((cont i mi.1).eventually (lt_mem_nhds lt))
    have s : Icc x y ⊆ D := fun j m => ⟨w m,(t j m).le⟩
    have p := nhdsWithin_mono i pd n
    refine ⟨x,y,l,s,p,Subset.trans ?_ subset_closure⟩
    exact (isPreconnected_Icc.image _ (c.mono s)).subset_connectedComponentIn
      ⟨i,mem_of_mem_nhdsWithin mi p,e⟩ (image_mono s)
  refine ⟨E,kc.of_isClosed_subset isClosed_closure inc,
    isPreconnected_connectedComponentIn.closure,subset_closure (mem_connectedComponentIn hit),
    ?_,?_,?_⟩
  · obtain ⟨x,y,l,s,_,a⟩ := inside d md g.same.symm
    obtain ⟨j,mj,n⟩ := separates (h.thin (f b).2) l (s.trans sub)
    exact ⟨_,a ⟨_,mj,rfl⟩,n⟩
  · intro v m
    obtain ⟨i,w,e⟩ := inc m
    exact ⟨_,w.1,w.2,e⟩
  have lt (i) (mi : i ∈ D) (e : (f i).2 = (f b).2) :
      ∀ᶠ j in 𝓝[D] i, (f j).2 ∈ E := by
    obtain ⟨x,y,_,_,p,v⟩ := inside _ mi e
    exact (eventually_mem_set.mpr p).mono fun j m => v ⟨j,m,rfl⟩
  obtain ⟨r,p,y⟩ := localize k c lt
  exact ⟨_,p,fun _ m t => y _ ⟨m,t⟩⟩

theorem Gate.below (g : Gate f A C Q b d z) (h : DoubleSite f A C P Q b d) :
    ∃ X, BelowGate f Q b z X := by
  have c := h.tk.cont.mono h.tk.last
  obtain ⟨x,y,l,s,n,v,w⟩ := (h.q.windows (f := f)).window h.both.2 rfl
    ((c.fst b h.both.2).eventually (gt_mem_nhds g.low))
  let X := shadow f (Icc x y)
  refine ⟨X,⟨fun i => (f i).2,x,b,y,l,v rfl,c.snd.mono s,rfl,rfl,
    fun i m e => g.first i (s m) e (w _ m).le⟩,
    ⟨b,mem_of_mem_nhdsWithin h.both.2 n,rfl⟩,?_,?_⟩
  · rintro _ ⟨j,m,rfl⟩
    exact ⟨j,s m,w j m,rfl⟩
  have lt (i) (mi : i ∈ Q) (e : (f i).2 = (f b).2) :
      ∀ᶠ j in 𝓝[Q] i, (f j).1 ≤ z → (f j).2 ∈ X := by
    rcases le_or_gt (f i).1 z with t|t
    · obtain rfl := g.first i mi e t
      exact (eventually_mem_set.mpr n).mono fun j m _ => ⟨j,m,rfl⟩
    exact ((c.fst i mi).eventually (lt_mem_nhds t)).mono fun _ a q => (a.not_ge q).elim
  obtain ⟨r,p,k⟩ := localize h.cq c.snd lt
  exact ⟨r,p,fun i m t e => k i m e t⟩

theorem Gate.only (g : Gate f A C Q b d z) (h : DoubleSite f A C P Q b d)
    (a : AboveGate f P b z E) (v : BelowGate f Q b z X) : E ∩ X ⊆ {(f b).2} := by
  rintro x ⟨m,n⟩
  obtain ⟨i,mi,l,u⟩ := a.fromP x m
  obtain ⟨j,mj,r,t⟩ := v.fromQ x n
  by_contra q
  have omitted (k) (e : (f k).2 = x) : k ≠ b ∧ k ≠ d :=
    ⟨fun w => q (by rw [← e,w]; rfl),fun w => q (by rw [← e,w]; exact g.same.symm)⟩
  exact r.not_ge (l.trans (h.ord i ⟨mi,omitted _ u⟩ j ⟨mj,omitted _ t⟩ (u.trans t.symm)))

end
end Tame.Tip

end
