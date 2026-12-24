module

public import Intrexagon.SignFreedom

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear

variable {J : Camera} {K : Knot} {p a b d i j k x y z L R : ℝ} {m : Mode} {f g : ℝ → Strip}
  {I P Q : Set ℝ} {F : Set Strip} {δ : ℝ} {M : Strip ≃ₜ Strip} {u v : Z}
variable {s : Bool} {duty : ℝ → ℝ → Option Bool}

def DirectedAt (f : ℝ → Strip) (P Q : Set ℝ) (d : ℝ → Option Bool) (i j : ℝ) : Prop :=
  ∃ s : Bool, d i ≠ some (!s) ∧ d j ≠ some s ∧
    (((∀ᶠ a in 𝓝 i, d a = some s) ∧ GermSign f (bothTests f P Q) i s) ∨
      ((∀ᶠ a in 𝓝 j, d a = some (!s)) ∧ GermSign f (bothTests f P Q) j (!s)))

def DirectLevel (J : Camera) (K : Knot) (p : ℝ) (P Q : Set ℝ) (k : ℝ)
    (d : ℝ → Option Bool) : Prop :=
  ∀ i ∈ P, ∀ j ∈ Q, Bond J K p j i → ordinate J K p i = k →
    DirectedAt (Chord.image J K p) P Q d i j

structure TwoRanks (J : Camera) (K : Knot) (p : ℝ) (I P Q : Set ℝ) : Prop where
  tk : Pieces (Chord.image J K p) I P Q
  live : ∀ i ∈ I, front J K p i
  apart : ∀ i ∈ P, i ∉ closure Q
  back : ∀ j ∈ Q, j ∉ closure P

theorem DirectedAt.drives (a : DirectedAt f P Q (duty (f i).2.2) i j)
    (tk : Pieces f I P Q) (h : (i,j) ∈ tests f P Q) (eq : (f i).2 = (f j).2)
    (out : i ∉ closure Q) (back : j ∉ closure P) (sg : Signed m (f i).2.2)
    (cf : IsClosed F) (off : f i ∉ F ∧ f j ∉ F) (pos : 0 < δ) :
    Drives (signStops f m P Q duty F δ) (events f (bothTests f P Q)) (f i) (f j) := by
  obtain ⟨s,u,v,hg⟩ := a
  have w : (i,j) ∈ bothTests f P Q := Or.inl h
  have y := congrArg Prod.snd eq
  refine ⟨s,stop_assigned w eq u,stop_assigned (bothFlip w) eq.symm (by rwa [← y]),?_⟩
  rintro ⟨ob,oc⟩
  rcases hg with ⟨n,z⟩|⟨n,z⟩
  · exact z.free tk (tk.first h.1) (fun a => out a.2) sg n cf off.1 pos ob
  rw [y] at sg n
  exact z.free tk (tk.last h.2.1) (fun a => back a.1) sg n cf off.2 pos oc

theorem JointSweep.original (g : JointSweep M f P Q (signStops f m P Q duty F δ) δ)
    (mi : i ∈ P) (mj : j ∈ Q) (lo : (M (f j)).1 < (M (f i)).1)
    (eq : (M (f i)).2 = (M (f j)).2) :
    (i,j) ∈ tests f P Q ∧ (f i).2 = (f j).2 ∧
      ¬ Drives (signStops f m P Q duty F δ) (events f (bothTests f P Q)) (f i) (f j) := by
  rw [g.height,g.height] at lo
  have x := congrArg Prod.fst eq
  rw [g.horiz,g.horiz] at x
  have h : (i,j) ∈ tests f P Q := ⟨mi,mj,lo,x⟩
  have a := g.old _ _ (Or.inl h) eq
  exact ⟨h,Prod.ext x a.1,a.2⟩

theorem JointSweep.untouched (g : JointSweep M f P Q (signStops f m P Q duty F δ) δ)
    (h : (i,j) ∈ bothTests f P Q) (eq : (f i).2 = (f j).2)
    (sg : ¬ Signed m (f i).2.2) : (M : Strip → Strip) =ᶠ[𝓝 (f i)] id := by
  filter_upwards [stop_unsigned (F := F) (δ := δ) (duty := duty) (s := true) h eq sg,
    stop_unsigned (F := F) (δ := δ) (duty := duty) (s := false) h eq sg] with x a b
  exact g.fixed _ a b

theorem TwoRanks.clear (v : TwoRanks J K p I P Q)
    (q : ∀ k, Signed m k → ∃ d, DirectLevel J K p P Q k d)
    (cf : IsClosed F) (fr : FreeSigned J K p m (Chord.image J K p) P Q F) :
    ClearsSigned J K p m (Chord.image J K p) I P Q F := by
  classical
  intro δ pos
  have ex (k : ℝ) : ∃ d, Signed m k → DirectLevel J K p P Q k d := by
    by_cases sg : Signed m k
    · obtain ⟨d,h⟩ := q k sg
      exact ⟨d,fun _ => h⟩
    exact ⟨fun _ => none,fun b => (sg b).elim⟩
  choose d hd using ex
  let f := Chord.image J K p
  obtain ⟨M,g⟩ := jointSweep pos f P Q (signStops f m P Q d F δ)
  have fix : EqOn M id (F ∪ stillSet δ m) := fun x a => g.fixed x (Or.inl a) (Or.inl a)
  have pr (i) (mi : i ∈ P) (j) (mj : j ∈ Q) (b : Bond J K p j i)
      (n : ¬ Signed m (ordinate J K p i)) :=
    let h : (i,j) ∈ bothTests f P Q := Or.inl ⟨mi,mj,b.lt,congrArg Prod.fst b.same.symm⟩
    And.intro (g.untouched h b.same.symm n)
      (g.untouched (bothFlip h) b.same (by change ¬ Signed m (ordinate J K p j); rwa [b.on]))
  refine ⟨M,⟨g.appr,g.short,fix.mono subset_union_left,
    fun _ i a b => g.fixed _ (stop_joint a b) (stop_joint a b),
    fun _ _ => g.horiz _,?_,fun L R _ => g.thin L R⟩,pr,
    still_yields (no_lower _ _) (fix.mono subset_union_right)⟩
  intro i mi j mj lo eq
  obtain ⟨test,same,no⟩ := g.original mi mj lo eq
  have b : Bond J K p j i :=
    ⟨v.live _ (v.tk.last mj),v.live _ (v.tk.first mi),same.symm,test.2.2.1⟩
  have n : ¬ Signed m (ordinate J K p i) := by
    intro sg
    exact no ((hd _ sg i mi j mj b rfl).drives (duty := d) v.tk test same
      (v.apart _ mi) (v.back _ mj) sg cf (fr _ mi _ mj b sg) pos)
  obtain ⟨u,w⟩ := pr i mi j mj b n
  exact ⟨u.eq_of_nhds,w.eq_of_nhds,n⟩

end
end Tame.Level

end
