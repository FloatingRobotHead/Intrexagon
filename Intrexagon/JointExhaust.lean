module

public import Intrexagon.OrdinaryGuards
public import Intrexagon.PinnedReserve

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear
variable {J : Camera} {K : Knot} {p t a b c i k x y z L l r R : ℝ} {f g : ℝ → Strip}
  {D B V : Set ℝ} {F : Set Strip} {δ ε : ℝ} {M N : Strip ≃ₜ Strip} {v : Z}

abbrev Available (f : ℝ → Strip) (L l r R b : ℝ) (B : Set ℝ) :=
  ReservedAt f (Icc L R) (Ioo l r) (wings L l r R) b {b} ∅ B

def Clearable (f : ℝ → Strip) (L l r R b : ℝ) (B : Set ℝ) :=
  ∀ i ∈ B, i ∈ visits f (Icc L R) (f b).2 → ∃ V ∈ 𝓝 i, Available f L l r R b V

theorem MiddleData.pin_available (h : MiddleData J K p L l t r R f)
    (s : SingleJoint f L l r R b) (k : CanPin f (Icc L R) (wings L l r R) B b (f b).2) :
    Available f L l r R b B := by
  obtain ⟨cl,U,T,q⟩ := k
  have sm := h.weak.small
  rw [← adverse_bad h.frame.pieces] at sm
  obtain ⟨W,z,bv,o,k,high⟩ := Thin.windows (h.frame.thin _) h.frame.cont h.frame.inj
    isCompact_Icc ⟨s.mem,rfl⟩ cl q.miss q.core
  let H := {x ∈ W | z < (f x).1}
  have hi (x) (wx : x ∈ W) (gx : z < (f x).1) (mx : x ∈ visits f (Icc L R) (f b).2) :
      ∀ᶠ y in 𝓝[Icc L R] x, y ∈ H :=
    ((o x mx).mono fun _ h => h.mpr wx).and ((h.frame.cont.fst x mx.1).eventually (lt_mem_nhds gx))
  intro M F D e a
  exact reserve_one (B := B) (s.uniform h.frame h.weak W bv o) h.frame.whole h.frame.cont
    h.frame.inj sm q.side q.sparse cl s.mem bv
    H (sep_subset _ _) (by
      intro x mx bx
      have wx : x ∈ W := Classical.byContradiction fun n => (k x mx n).1 bx
      have gx := (high x wx).resolve_left fun low =>
        q.pin x mx low ((q.edge x mx bx).mono fun _ v => v.1)
      exact (hi x wx gx mx).and (q.edge x mx bx)) (by
      intro x mx
      by_cases xw : x ∉ W
      · right; left
        filter_upwards [(k x mx xw).2] with y ky _ h t
        rcases t with t|t
        · exact ((h.2.trans t.2.2).not_gt ky.1).elim
        exact ky.2 t.1
      replace xw := not_not.mp xw
      rcases high x xw with low|gx
      · right; right
        filter_upwards [self_mem_nhdsWithin,o x mx,
          (h.frame.cont.fst x mx.1).eventually (gt_mem_nhds low)] with y iy wy lt using
          ⟨wy.mpr xw,fun eq => q.pin y ⟨iy,eq⟩ lt⟩
      exact .inl (hi x xw gx mx)) e a

end
end Tame.Level

end
