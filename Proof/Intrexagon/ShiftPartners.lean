module

public import Intrexagon.FirstExcursion

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Chord Support Placed Horizontal
noncomputable section

variable {J : Camera} {K : Knot} {p t b d q x y z w : ℝ}
  {g : ℝ → ℝ} {s : Bool} {W : Set ℝ}

theorem NoTies.move_keep (v : NoTies J K p t)
    (pinned : AtPlane J K p q x w) (m : AtPlane J K p d x y) (ne : w ≠ y)
    (fix : q ∈ pins (signal J K p) t) (u : W ∈ 𝓝 d) :
    Horizontal.Movable (sites J K p (keep (signal J K p) d ∩ W)) (x,y) := by
  have h := (Clean.movable v (pinpoint pinned fix) (near_mark m u)
    ne one_ne_zero 0).resolve_left (pinned_fixed pinned _ _)
  simpa [change,reframe] using h

theorem NoTies.flat_partner (v : NoTies J K p t)
    (pinned : AtPlane J K p q x w) (m : AtPlane J K p b x z) (ne : w ≠ z)
    (fix : q ∈ pins (signal J K p) t) (bq : b < q)
    (all : ∀ i ∈ Icc b q, signal J K p i = 0) : Flat (signal J K p) b := by
  by_contra no
  apply v.distinct pinned m ne fix
  have nf : ∃ᶠ i in 𝓝 b, signal J K p i ≠ 0 :=
    (fun e => no (e.mono fun _ n => not_not.mp n))
  exact Or.inr (Or.inr ⟨nf,Or.inl ⟨q,bq,all⟩⟩)

theorem retain_oriented {i : ℝ} (h : i ∈ keep g d) (v : Plus (orients s g) d) :
    Plus (orients s g) i := by
  cases s with
  | true => exact h.2.1 v
  | false => exact (plus_neg _ _).mpr (h.2.2 ((plus_neg _ _).mp v))

theorem NoTies.rematch (v : NoTies J K p t)
    (pinned : AtPlane J K p q x w) (first : AtPlane J K p b x z) (last : AtPlane J K p d x y)
    (fb : w ≠ z) (fd : w ≠ y) (sep : y < z)
    (fix : q ∈ pins (signal J K p) t) (bq : b < q)
    (all : ∀ i ∈ Icc b q, signal J K p i = 0)
    (sign : Far (orients s (signal J K p)) d b)
    {V : Set ℝ} (vb : V ∈ 𝓝 b) (wd : W ∈ 𝓝 d) :
    ∃ i ∈ V, ∃ j ∈ W, ∃ r ≠ x, ∃ u v, v < u ∧ AtPlane J K p i r u ∧
      AtPlane J K p j r v ∧ Plus (orients s (signal J K p)) j := by
  have flat := v.flat_partner pinned first fb fix bq all
  have fm : Flat (orients s (signal J K p)) b := by
    cases s with
    | true => exact flat
    | false => exact flat.neg
  have dep := sign.resolve_right (flat_iff.mp fm).2
  obtain ⟨k,yk,kz⟩ := exists_between sep
  have c := (v.free_here pinned first fb fix).cover first flat vb (Ioi_mem_nhds kz)
  have e := v.move_keep pinned last fd fix wd
  obtain ⟨r,⟨⟨j,⟨hj,mj⟩,on⟩,xr⟩,⟨i,mi,u,ku,m⟩,ry⟩ :=
    (e.2.and_eventually (((continuous_fst.tendsto (x,y)).eventually c).and
      ((continuous_snd.tendsto (x,y)).eventually (gt_mem_nhds yk)))).exists
  exact ⟨i,mi,j,mj,r.1,xr.ne',u,r.2,lt_trans ry ku,m,on,retain_oriented hj dep⟩

end
end Tame.Level

end
