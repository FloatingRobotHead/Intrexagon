module

public import Intrexagon.RightFirst

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear

variable {J : Camera} {K : Knot} {p t a b d i j k x y z L l r R : ℝ} {m : Mode}
  {f g : ℝ → Strip} {δ : ℝ} {M : Strip ≃ₜ Strip} {u v : Z}
variable {s : Bool} {h : ℝ → ℝ} {w : ℝ}
variable {V : Set ℝ}
variable {duty : ℝ → Option Bool}
variable (q : NearShort J K p m L a l t r R)
include q

theorem LeftOnly.high (z : LeftOnly J K p k L l r R f) (off : ordinate J K p r ≠ k)
    (x : MClash f k L l r R i j)
    (h : ∀ b ∈ Icc L l, Bond J K p b i → ¬ Access J K p k s b i) :
    UpOK f k (Ioo l r) (wings L l r R) i s := by
  intro b mb w
  obtain ⟨u,e⟩ := q.read_low z.toCurrent x mb w
  have bl : b ∈ Icc L l := by
    by_cases a : b ∈ wings L l r R
    · exact Ico_subset_Icc_self (z.left _ _ (x.otherLow w a))
    rcases outer_boundary mb a with h|h
    · subst b; exact right_mem_Icc.mpr q.frame.left.le
    obtain rfl := mem_singleton_iff.mp h
    exact (off (u.on.trans e)).elim
  exact (z.inner _ (Ioo_subset_Icc_self x.first) s).both (z.outer _ bl (!s)) (h _ bl u)

theorem LeftOnly.late (z : LeftOnly J K p k L l r R f) (off : ordinate J K p r ≠ k)
    (u : Nonquiet J K p t k) (d : LateGuide J K p k L l t r duty) :
    SelectPlan f (Ioo l r) (wings L l r R) k (fun i _ => t < i) duty := by
  intro i mi j mj b y
  have x : MClash f k L l r R i j := ⟨mi,mj,b,y⟩
  have a := d.middle q.lt mj
  obtain ⟨g,h⟩ := q.read_pair z.toCurrent x
  rcases (q.no_center u h (closed_wings (subset_closure mj)) g).lt_or_gt with ti|it
  · obtain ⟨s,r,_,v⟩ := d.good _ ⟨ti,mi.2⟩ h
    exact .inl ⟨s,by simp [r.self_of_nhds],by simp [a],
      .inl ⟨r,(z.high q off x v).germ z.ranks mi y⟩⟩
  exact .inr ⟨it.not_gt,(d.early it).self_of_nhds,a⟩

theorem LeftOnly.final (z : LeftOnly J K p k L l r R f) (off : ordinate J K p r ≠ k)
    (u : Nonquiet J K p t k) (d : LateGuide J K p k L l t r duty)
    (a0 : EarlyGuide J K p k L l t r R s)
    (e : SelectSweep m M f (Icc L R) (Ioo l r) (wings L l r R) V k δ duty)
    (g : Filtered m M f (Icc L R) (Ioo l r) (wings L l r R) V k δ (fun i _ => t < i)) :
    LeftFinish J K p k L l t r R (M ∘ f) s := by
  have early (i j) (x : MClash (M ∘ f) k L l r R i j) : i < t := by
    obtain ⟨f,y⟩ := q.read_pair z.toCurrent (x.old g)
    exact lt_of_le_of_ne (le_of_not_gt (x.kept g))
      (q.no_center u y (closed_wings (subset_closure x.last)) f).symm
  have inner (i) (mi : i ∈ Icc l r) (it : i < t) :=
    e.dormant (z.inner i mi s) q.ranks.tk.first ((d.early it).mono fun _ h _ => h)
  have outer (j) (mj : j ∈ Icc L l) :=
    e.protected (z.outer _ mj (!s)) q.ranks.tk.last (fun _ y => d.middle q.lt y)
  refine ⟨z.toCurrent.after q.frame g,early,?_,inner l (left_mem_Icc.mpr q.frame.gap.le) q.lt,
    outer l (right_mem_Icc.mpr q.frame.left.le),?_⟩
  · intro i j x
    have it := early i j x
    have mj := z.left _ _ (x.old g)
    obtain ⟨b,y⟩ := q.read_pair z.toCurrent (x.old g)
    exact (inner i (Ioo_subset_Icc_self x.first) it).both (outer j (Ico_subset_Icc_self mj))
      (a0.rule i ⟨x.first.1,it⟩ j mj b y)
  intro i j x h
  exact off ((congrArg Prod.snd h).symm.trans (q.read_pair z.toCurrent (x.old g)).2)

end
end Tame.Level

end
