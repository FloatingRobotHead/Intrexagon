module

public import Intrexagon.BandTrace

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Tip
open Set Filter Topology Metric Level Flow Turn Stack
noncomputable section

def SoleTip (X : Set Z) (u : Z) :=
  ∃ (g : ℝ → Z) (x b y : ℝ), x < y ∧ (x = b ∨ y = b) ∧ ContinuousOn g (Icc x y) ∧
    X = g '' Icc x y ∧ g b = u ∧ ∀ j ∈ Icc x y, g j = u → j = b

structure HighTrace (f : ℝ → Strip) (Q : Set ℝ) (b l r : ℝ) (X : Set Z) : Prop where
  tip : SoleTip X (f b).2
  fromBelow : ∀ v ∈ X, ∃ j ∈ insert b Q, (f j).1 < l ∧ (f j).2 = v
  near : ∃ ρ > 0, ∀ j ∈ insert b Q, dist (f j).2 (f b).2 < ρ →
    r < (f j).1 ∨ ((f j).1 < l ∧ (f j).2 ∈ X)

variable {A b C e i j l r : ℝ} {P Q D : Set ℝ} {f : ℝ → Strip} {F : Set Strip} {u : Z}

theorem trace_high (h : Site f A b C P Q F) (s : Slice f A b C P Q F l r) :
    ∃ X, HighTrace f Q b l r X := by
  obtain ⟨k,w⟩ := And.intro h.compact.2 h.sub.2
  have mb : b ∈ insert b Q := mem_insert _ _
  have lc := (h.tk.cont.fst.mono w b mb).eventually (gt_mem_nhds s.lower)
  obtain ⟨x,y,lt,g,m,b0,t⟩ := h.windows.2.window mb rfl lc
  let X := shadow f (Icc x y)
  refine ⟨X,⟨fun i => (f i).2,x,b,y,lt,b0 rfl,h.tk.cont.snd.mono (g.trans w),rfl,rfl,?_⟩,?_,?_⟩
  · intro j mj eq
    rcases g mj with e|n
    · exact e
    exact ((s.high j n eq).not_ge ((t j mj).le.trans s.width.le)).elim
  · rintro _ ⟨j,mj,rfl⟩
    exact ⟨j,g mj,t j mj,rfl⟩
  apply localize (p := fun j => r < (f j).1 ∨ ((f j).1 < l ∧ (f j).2 ∈ X))
    k (h.tk.cont.snd.mono w)
  intro j mj eq
  rcases mj with rfl|m0
  · exact (eventually_mem_set.mpr m).mono fun j mj => Or.inr ⟨t j mj,j,mj,rfl⟩
  exact ((h.tk.cont.fst.mono w j (mem_insert_of_mem _ m0)).eventually
    (lt_mem_nhds (s.high j m0 eq))).mono fun _ u => Or.inl u

theorem meet_once {E X : Set Z} (s : Slice f A b C P Q F l r)
    (ord : WholeBefore f P Q) (a : LowTrace f P b l r E) (c : HighTrace f Q b l r X) :
    E ∩ X ⊆ {(f b).2} := by
  rintro v ⟨m,n⟩
  obtain ⟨i,⟨mi,hi⟩,ei⟩ := a.inside m
  obtain ⟨j,mj,hj,ej⟩ := c.fromBelow _ n
  rcases mi with rfl|p
  · exact ei.symm
  rcases mj with rfl|q
  · exact ej.symm
  exact (hj.not_ge (hi.1.trans (ord i p j q (ei.trans ej.symm)))).elim

theorem inner_band (h : Site f A b C P Q F) (s : Slice f A b C P Q F l r)
    (hit : (f b).2 ∈ shadow f (portion f (insert b P) l r)) :
    ∃ a c, l < a ∧ a ≤ c ∧ c < r ∧
      ∃ ρ > 0, ∀ i ∈ portion f (insert b P) l r, dist (f i).2 (f b).2 < ρ →
        (f i).1 ∈ Icc a c := by
  obtain ⟨k,m⟩ := And.intro h.compact.1 h.sub.1
  let D := portion f (insert b P) l r
  have kd : IsCompact D := compact_portion k (h.tk.cont.mono m) _ _
  have sub : D ⊆ Icc A C := fun _ a => m a.1
  have c := h.tk.cont.mono sub
  let Y := D ∩ (fun i => (f i).2) ⁻¹' {(f b).2}
  have ky : IsCompact Y := kd.of_isClosed_subset
    (c.snd.preimage_isClosed_of_isClosed kd.isClosed isClosed_singleton) inter_subset_left
  obtain ⟨i,mi,y⟩ := hit
  have n : i ∈ Y := ⟨mi,y⟩
  have cont : ContinuousOn (fun i => (f i).1) Y := c.fst.mono inter_subset_left
  obtain ⟨v,mv,low⟩ := ky.exists_isMinOn ⟨_,n⟩ cont
  obtain ⟨w,mw,high⟩ := ky.exists_isMaxOn ⟨_,n⟩ cont
  obtain ⟨a,la,av⟩ := exists_between (mv.1.2.1.lt_of_ne (s.left v (sub mv.1) mv.2).symm)
  obtain ⟨d,wd,dr⟩ := exists_between (mw.1.2.2.lt_of_ne (s.right w (sub mw.1) mw.2))
  refine ⟨a,d,la,(av.trans_le (low mw)).le.trans wd.le,dr,
    localize (p := fun i => (f i).1 ∈ Icc a d) kd c.snd ?_⟩
  intro j mj eq
  have j0 : j ∈ Y := ⟨mj,eq⟩
  exact ((c.fst j mj).eventually (Ioo_mem_nhds
    (av.trans_le (low j0)) ((high j0).trans_lt wd))).mono fun _ u => Ioo_subset_Icc_self u

end
end Tame.Tip

end
