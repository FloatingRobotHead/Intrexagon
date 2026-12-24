module

public import Intrexagon.PushTargets

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear

variable {A b C e p L t R δ i j : ℝ} {P Q : Set ℝ} {f : ℝ → Strip} {F : Set Strip} {J : Camera}
  {K : Knot} {M : Strip ≃ₜ Strip}
variable {Y : Set ℝ} {x y z a l r : ℝ} {H : Set Z}
variable {u : Z} {Zon : ℝ → Set Z}

def highErrors (f : ℝ → Strip) (P Q : Set ℝ) (u : Z) (z : ℝ) :=
  {s ∈ conflicts f P Q | (f s).2 = u ∧ z < (f s).1}

def GapAt (f : ℝ → Strip) (I : Set ℝ) (u : Z) (z : ℝ) :=
  ∀ s ∈ I, (f s).2 = u → (f s).1 ≠ z

theorem Capped.gap (cap : Capped f b Y) (h : HalfFrame f A b C t P Q F)
    (k : IsCompact Y) (s : Y ⊆ P) :
    ∃ z < (f b).1, GapAt f (Icc A C) (f b).2 z ∧
      ∀ i ∈ Y, (f i).2 = (f b).2 → (f i).1 < z := by
  have g := h.tk
  have v := g.cont.mono (s.trans g.first)
  obtain ⟨a,l,m⟩ := compact_below (visits_compact k v (f b).2) (v.fst.mono (fun _ h => h.1))
    (fun _ y => cap _ y.1 y.2)
  obtain ⟨z,c,az,zb⟩ := ((h.thin (f b).2).gaps g.comp g.cont g.inj).exists_between l
  exact ⟨z,zb,c,fun i x y => (m i ⟨x,y⟩).trans az⟩

structure HighPush (f : ℝ → Strip) (A b C : ℝ) (P Q : Set ℝ) (z : ℝ)
    (F : Set Strip) (Zon : ℝ → Set Z) (M : Strip ≃ₜ Strip) : Prop
    extends Pushed f (Icc A C) P Q z F (f b).2 (ErrorFootprint f P Q) Zon
      (highErrors f P Q (f b).2 z) M where
  gap : GapAt f (Icc A C) (f b).2 z
  cut : z < (f b).1

structure MarkedRanks (f : ℝ → Strip) (A b C : ℝ) (P Q : Set ℝ) : Prop where
  tk : Pieces f (Icc A C) P Q
  mb : b ∈ Icc A C
  off : b ∉ P
  split : Disjoint P Q
  near : ∀ j ∈ Q, ∀ᶠ t in 𝓝[Icc A C] j, t ∈ Q

theorem HalfFrame.ranked (h : HalfFrame f A b C t P Q F) : MarkedRanks f A b C P Q := by
  refine ⟨h.tk,Ioo_subset_Icc_self h.cut,?_,split_disjoint h.div,?_⟩
  · rcases h.div with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact fun m => lt_irrefl _ m.2
    exact fun m => lt_irrefl _ m.1
  intro j mj
  have n : j ≠ b := by
    rcases h.div with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact mj.1.ne'
    exact mj.2.ne
  exact (split_stable h.div (h.tk.last mj) n).mono fun _ v => v.2.mpr mj

theorem HighPush.other (p : HighPush f A b C P Q z F Zon M)
    (h : MarkedRanks f A b C P Q) : EqOn (M ∘ f) f (insert b Q) := by
  intro s m
  have y := insert_subset h.mb h.tk.last
  by_contra n
  have w := (p.change _ (y m) n).piece
  rcases m with e|v
  · subst s
    exact h.off w
  exact disjoint_left.mp h.split w v

theorem HighPush.right_still (p : HighPush f A b C P Q z F Zon M)
    (h : MarkedRanks f A b C P Q) (mj : j ∈ Q) : Still f (Icc A C) M j := by
  filter_upwards [h.near j mj] with k v
  exact p.other h (mem_insert_of_mem _ v)

theorem HighPush.low (p : HighPush f A b C P Q z F Zon M)
    (h : MarkedRanks f A b C P Q) (m : i ∈ P) (n : j ∈ Q)
    (l : ((M ∘ f) j).1 < ((M ∘ f) i).1) (e : ((M ∘ f) i).2 = ((M ∘ f) j).2) :
    M (f i) = f i ∧ (f j).1 < (f i).1 ∧ (f i).2 = (f j).2 ∧
      ((f i).2 = (f b).2 → (f i).1 < z) := by
  have x := h.tk.first m
  simp only [Function.comp_apply,p.height] at l
  rw [p.other h (mem_insert_of_mem _ n),Function.comp_apply] at e
  have fixed : M (f i) = f i := by_contra fun a => (p.change _ x a).clear _ n l e
  rw [fixed] at e
  refine ⟨fixed,l,e,fun y => lt_of_not_ge ?_⟩
  intro a
  exact p.moves i ⟨⟨m,j,n,l,e⟩,y,a.lt_of_ne (p.gap _ x y).symm⟩ (by rwa [fixed])

theorem HighPush.traced (p : HighPush f A b C P Q z F Zon M)
    (h : MarkedRanks f A b C P Q) (a : Traced J K e f (Icc A C) P Q) :
    Traced J K e (M ∘ f) (Icc A C) P Q := by
  intro i mi j mj l g
  obtain ⟨fix,lt,v,at_u⟩ := p.low h mi mj l g
  have m := h.tk.first mi
  have st : Still f (Icc A C) M i := by
    by_cases y : (f i).2 = (f b).2
    · filter_upwards [self_mem_nhdsWithin,(h.tk.cont.fst i m).eventually (gt_mem_nhds (at_u y))]
        with k u x using by_contra fun r => x.not_gt (p.change _ u r).above
    exact p.quiet _ m ⟨i,⟨mi,j,mj,lt,v⟩,rfl⟩ y fix j mj lt v
  have b := a i mi j mj lt v
  exact ⟨b.aligned,b.off,b.weak,b.high.still st,b.low.still (p.right_still h mj)⟩

theorem HighPush.low_band (p : HighPush f A b C P Q z F Zon M)
    (h : MarkedRanks f A b C P Q) (hit : (f b).2 ∈ ErrorFootprint (M ∘ f) P Q) :
    ∀ s ∈ P, ((M ∘ f) s).2 = (f b).2 → ((M ∘ f) s).1 < z := by
  obtain ⟨i,⟨m,j,n,l,e⟩,y⟩ := hit
  obtain ⟨fix,lt,w,v⟩ := p.low h m n l e
  have ei : (f i).2 = (f b).2 := (congrArg Prod.snd fix).symm.trans y
  have x := lt.trans (v ei)
  intro s a g
  by_contra! q
  have jn := p.other h (mem_insert_of_mem _ n)
  have ls := (congrArg Prod.fst jn).trans_lt (x.trans_le q)
  have es := g.trans (ei.symm.trans (w.trans (congrArg Prod.snd jn).symm))
  obtain ⟨u,_,_,r⟩ := p.low h a n ls es
  exact q.not_gt ((congrArg Prod.fst u).trans_lt (r ((congrArg Prod.snd u).symm.trans g)))

theorem GuardAt.push_high (g : GuardAt J K p A b C P Q Y)
    (h : OrdinaryData J K p L t R A b C f P Q F) (nz : ordinate J K p b ≠ 0)
    (c : Capped f b Y) (pos : 0 < δ) :
    ∃ z M, Stack.Small M δ ∧ HighPush f A b C P Q z F (nearbyHull (proj J K p) P b) M := by
  obtain ⟨k,y⟩ := g.outer
  obtain ⟨z,low,gap,high⟩ := c.gap h.frame k y
  let B := highErrors f P Q (f b).2 z
  have s : B ⊆ visits f (Icc A C) (f b).2 := fun i m => ⟨h.frame.tk.first m.1.1,m.2.1⟩
  have free : Tame.Clear.Free f (Icc A C) F (f b).2 := by
    intro i m a
    obtain rfl := h.frame.locked i m.1 a
    have mb := Ioo_subset_Icc_self h.frame.cut
    have e := (h.fiber.2 nz b mb rfl).1.here mb
    exact h.apart ((congrArg Prod.snd e).trans_ne nz) m.2
  have loc : ∀ i ∈ B, ∃ V ∈ 𝓝[Icc A C] i, ∃ H a, PushZone f P Q z (f b).2
      (nearbyHull (proj J K p) P b) V H a := by
    rintro i ⟨⟨mi,j,mj,l,e⟩,u,w⟩
    exact g.push_zone h nz ⟨mi,fun m => w.not_gt (high i m u)⟩ u w mj e.symm l
  obtain ⟨M,b,r⟩ := push_targets h.frame.tk.cont h.frame.tk.comp h.frame.tk.inj
    (h.frame.thin _) h.frame.closed free h.weak.small s loc pos
  exact ⟨z,M,b,r,gap,low⟩

end
end Tame.Level

end
