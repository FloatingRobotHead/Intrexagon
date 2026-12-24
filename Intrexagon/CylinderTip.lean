module

public import Intrexagon.ShortTip

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Tip
open Set Filter Topology Metric Level Flow Turn Stack
noncomputable section

structure Shuttle (M : Strip ≃ₜ Strip) (u : Z) (l r ρ : ℝ) : Prop where
  approx : PL.Made M
  vertical : ∀ x, (M x).1 = x.1
  out : ∀ x ∉ band l r, M x = x
  stop : ∀ x : Strip, ρ ≤ dist x.2 u → M x = x

def CylinderSeparation : Prop :=
  ∀ {u E X}, IsCompact E → IsPreconnected E → u ∈ E → (∃ v ∈ E, v ≠ u) →
    SoleTip X u → E ∩ X ⊆ {u} →
    ∀ l a c r : ℝ, l < a → a ≤ c → c < r → ∀ ρ > 0,
      ∃ M, Shuttle M u l r ρ ∧ ∀ x : Strip, x.1 ∈ Icc a c → x.2 ∈ E → (M x).2 ∉ X

variable {A b C e i j l r z δ : ℝ} {P Q : Set ℝ} {f : ℝ → Strip} {F : Set Strip} {u : Z}
  {M : Strip ≃ₜ Strip}
variable {ρ : ℝ}

theorem Shuttle.stays (w : Shuttle M u l r ρ) {x : Strip} (h : dist x.2 u < ρ) :
    dist (M x).2 u < ρ := by
  by_contra! n
  have e := M.injective (w.stop (M x) n)
  rw [e] at n
  exact h.not_ge n

theorem Shuttle.small (w : Shuttle M u l r ρ) (pos : 0 < δ) (sz : ρ ≤ δ/2) :
    Stack.Small M δ := by
  intro x
  rcases lt_or_ge (dist x.2 u) ρ with a|a
  · rw [Prod.dist_eq,w.vertical,dist_self,max_lt_iff]
    refine ⟨pos,(dist_triangle_right _ _ u).trans_lt ?_⟩
    exact (add_lt_add ((w.stays a).trans_le sz) (a.trans_le sz)).trans_eq (add_halves δ)
  rw [w.stop x a,dist_self]
  exact pos

theorem idle (s : Slice f A b C P Q F l r) (ord : WholeBefore f P Q)
    (miss : (f b).2 ∉ shadow f (portion f (insert b P) l r)) (pos : 0 < δ) :
    ∃ M, BandMove f b P Q F (band l r) δ M := by
  refine ⟨Homeomorph.refl _,(PL.linear (ContinuousLinearEquiv.refl ℝ Strip)).made,
    fun _ => (dist_self _).trans_lt pos,fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,?_⟩
  rintro i mi mb j (rfl|mj) eq
  · exact (miss ⟨i,⟨mem_insert_of_mem _ mi,Ioo_subset_Icc_self mb⟩,eq⟩).elim
  exact ord i mi j mj eq

theorem one_band (move : CylinderSeparation) : BandMoves := by
  intro f A b C P Q F l r h ord s δ pos
  by_cases hit : (f b).2 ∈ shadow f (portion f (insert b P) l r)
  swap
  · exact idle s ord hit pos
  obtain ⟨E,lo⟩ := trace_low h s hit
  obtain ⟨X,hi⟩ := trace_high h s
  obtain ⟨a,c,la,ac,cr,γ,pg,k⟩ := inner_band h s hit
  obtain ⟨α,pa,y⟩ := lo.near
  obtain ⟨β,pb,w⟩ := hi.near
  let ρ := min (min α β) (min γ (δ/2))
  have pρ : 0 < ρ := lt_min (lt_min pa pb) (lt_min pg (half_pos pos))
  have ra : ρ ≤ α := (min_le_left _ _).trans (min_le_left _ _)
  have rb : ρ ≤ β := (min_le_left _ _).trans (min_le_right _ _)
  have rg : ρ ≤ γ := (min_le_right _ _).trans (min_le_left _ _)
  have rd : ρ ≤ δ/2 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨M,t,clear⟩ := move lo.comp lo.conn lo.hit lo.other hi.tip (meet_once s ord lo hi)
    l a c r la ac cr ρ pρ
  refine ⟨M,t.approx,t.small pos rd,fun x m => t.out _ (fun xm => s.safe _ xm m),t.out,
    fun x h => t.stop x (rd.trans ((half_le_self pos.le).trans h)),?_,?_⟩
  · intro j mj
    rcases lt_or_ge (dist (f j).2 (f b).2) ρ with d|d
    · apply t.out
      intro e
      exact (w _ mj (d.trans_le rb)).elim
        (fun z => z.not_ge e.2.le) (fun z => z.1.not_ge e.1.le)
    exact t.stop _ d
  intro i mi mb j mj eq
  rw [t.vertical]
  rcases lt_or_ge (dist (f i).2 (f b).2) ρ with d|d
  · have ne := t.stays d
    rw [eq] at ne
    rcases w _ mj (ne.trans_le rb) with high|low
    · exact (mb.2.trans high).le
    have im : i ∈ portion f (insert b P) l r := ⟨mem_insert_of_mem _ mi,Ioo_subset_Icc_self mb⟩
    exact (clear _ (k i im (d.trans_le rg)) (y i im (d.trans_le ra)) (eq.symm ▸ low.2)).elim
  rw [t.stop _ d] at eq
  rcases mj with rfl|q
  · exact (d.not_gt (by rw [eq,dist_self]; exact pρ)).elim
  exact ord _ mi _ q eq

theorem repair_of_cylinder (move : CylinderSeparation) : TipRepair := repair (one_band move)

end
end Tame.Tip

end
