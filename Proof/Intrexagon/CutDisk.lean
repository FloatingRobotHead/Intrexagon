module

public import Intrexagon.BandTrace

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Tip
open Set Filter Topology Metric Level Flow Turn Stack
noncomputable section

variable {A b C e i j l z : ℝ} {P Q D : Set ℝ} {f : ℝ → Strip} {u : Z}
variable {d ρ : ℝ}

def trim (f : ℝ → Strip) (P : Set ℝ) (u : Z) (ρ : ℝ) :=
  {i ∈ P | dist (f i).2 u ≤ ρ}

theorem trim_sub : trim f P u ρ ⊆ P := fun _ m => m.1

theorem compact_trim (k : IsCompact P) (c : ContinuousOn f P) (u : Z) (ρ : ℝ) :
    IsCompact (trim f P u ρ) :=
  k.of_isClosed_subset (c.snd.preimage_isClosed_of_isClosed k.isClosed
    (isClosed_closedBall (x := u) (ε := ρ))) trim_sub

theorem Windows.trimmed (w : Windows f P b) (c : ContinuousOn f P) (p : 0 < ρ) :
    Windows f (trim f P (f b).2 ρ) b := by
  intro i mi e
  have near : ball (f b).2 ρ ∈ 𝓝 (f i).2 := by rw [e]; exact ball_mem_nhds _ p
  have t : ∀ᶠ j in 𝓝[P] i, dist (f j).2 (f b).2 ≤ ρ :=
    ((c.snd i mi.1).eventually near).mono fun _ m => (mem_ball.mp m).le
  obtain ⟨x,y,l,s,n,h,k⟩ := w.window mi.1 e t
  exact ⟨x,y,l,fun j m => ⟨s m,k j m⟩,nhdsWithin_mono _ trim_sub n,h⟩

def Omit (P : Set ℝ) (b d : ℝ) := {i ∈ P | i ≠ b ∧ i ≠ d}

structure Junction (f : ℝ → Strip) (A C : ℝ) (P Q : Set ℝ) (b d : ℝ) : Prop where
  cut : b ∈ Ioo A C
  tk : Pieces f (Icc A C) P Q
  thin : ∀ v, Thin f (Icc A C) v
  cp : IsCompact P
  cq : IsCompact Q
  both : b ∈ P ∩ Q
  windows : Windows f P b ∧ Windows f Q b
  meet : ∀ i ∈ P, i ∈ Q → i = b ∨ i = d
  cover : Icc A C ⊆ P ∪ Q
  ord : WholeBefore f (Omit P b d) (Omit Q b d)

theorem Junction.restrict (h : Junction f A C P Q b d)
    (p : 0 < ρ) (s : ρ < dist (f d).2 (f b).2) :
    ∃ U V, Site f A b C U V ∅ ∧ WholeBefore f U V ∧
      insert b U = trim f P (f b).2 ρ ∧ insert b V = trim f Q (f b).2 ρ := by
  let T (D : Set ℝ) := trim f D (f b).2 ρ
  let U (D : Set ℝ) := T D \ {b}
  have ex (D : Set ℝ) : U D ⊆ Omit D b d := by
    intro i m
    exact ⟨m.1.1,m.2,fun e => s.not_ge (e ▸ m.1.2)⟩
  have eq (D : Set ℝ) (e : b ∈ D) : insert b (U D) = T D := by
    have y : b ∈ T D := ⟨e,(dist_self _).le.trans p.le⟩
    ext i
    simp only [U,mem_insert_iff,Set.mem_sdiff,mem_singleton_iff]
    grind
  have usub (D : Set ℝ) : U D ⊆ D := fun _ m => m.1.1
  have cp := h.tk.cont.mono h.tk.first
  have cq := h.tk.cont.mono h.tk.last
  have up := eq P h.both.1
  have uq := eq Q h.both.2
  refine ⟨U P,U Q,⟨h.cut,⟨h.tk.comp,h.tk.cont,h.tk.inj,(usub P).trans h.tk.first,
    (usub Q).trans h.tk.last⟩,h.thin,isClosed_empty,fun _ _ _ _ _ _ _ m => m.elim,
    notMem_empty _,⟨fun _ _ m => m.elim,fun _ _ m => m.elim⟩,?_,?_,?_,?_⟩,
    fun _ m _ n => h.ord _ (ex _ m) _ (ex _ n),up,uq⟩
  · rw [up,uq]
    exact ⟨compact_trim h.cp cp _ _,compact_trim h.cq cq _ _⟩
  · rw [up,uq]
    exact ⟨h.windows.1.trimmed cp p,h.windows.2.trimmed cq p⟩
  · refine disjoint_left.mpr fun i m n => ?_
    exact (h.meet _ (usub _ m) (usub _ n)).elim (ex _ m).2.1 (ex _ m).2.2
  intro i mi e
  rw [up,uq]
  have z : dist (f i).2 (f b).2 ≤ ρ := by rw [e,dist_self]; exact p.le
  exact (h.cover mi).imp (fun y => ⟨y,z⟩) (fun y => ⟨y,z⟩)

end
end Tame.Tip

end
