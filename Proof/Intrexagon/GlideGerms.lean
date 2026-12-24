module

public import Intrexagon.GlideStrict

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Angle
open Set Filter Topology Metric Turn Stack Flow
noncomputable section

variable {f : ℝ → Strip} {I D H : Set ℝ} {u v : Z} {i j x y t a b c d : ℝ}
  {M : Strip ≃ₜ Strip} {ρ : ℝ → ℝ} {A : Set Z}
variable (g : Glide f I D H t v A ρ c M)
include g

theorem Glide.still (m : i ∈ I) (d : ρ (f i).1 < dist (f i).2 (f t).2) :
    Clear.Still f I M i := by
  have e := (g.radius.cont.continuousAt.tendsto.comp (g.route.near i m).fst.tendsto).eventually_lt
    ((g.route.near i m).snd.tendsto.dist tendsto_const_nhds) d
  filter_upwards [self_mem_nhdsWithin,e.filter_mono nhdsWithin_le_nhds] with j mj h
  rw [← g.route.cover] at mj
  rcases mj with x|x
  · refine Prod.ext (g.height _) ?_
    dsimp only [Function.comp_apply] at h
    rw [g.shift j x,step,max_eq_left (sub_nonpos.mpr h.le),mul_zero,zero_smul,add_zero]
  exact g.fix _ x

theorem Glide.collision (mi : i ∈ D) (ne : i ≠ t) (mj : j ∈ I)
    (l : (f j).1 < (f i).1) (eq : (M (f i)).2 = (M (f j)).2) :
    Clear.Still f I M i ∧ Clear.Still f I M j := by
  obtain ⟨d,e⟩ := g.clearance mi ne mj l eq
  have h : ρ (f j).1 ≤ ρ (f i).1 := by
    rcases lt_or_ge (f t).1 (f j).1 with k|k
    · exact (g.radius.strict _ _ k l).le
    exact (le_of_not_gt fun q => k.not_gt ((g.radius.pos _).mp q)).trans (g.radius.nn _)
  rw [e] at d
  exact ⟨g.still (g.route.sub mi) (by rwa [e]),g.still mj (h.trans_lt d)⟩

theorem Glide.center : M (f t) = f t := g.fix _ g.route.pin

theorem Glide.isolated (mi : i ∈ D) (eq : (M (f i)).2 = (M (f t)).2) : i = t := by
  by_contra ne
  by_cases p : (f t).1 < (f i).1
  · obtain ⟨d,e⟩ := g.clearance mi ne (g.route.held g.route.pin) p eq
    rw [e,dist_self] at d
    exact d.not_ge (g.radius.nn _)
  have z : step f t c ρ i = 0 := by
    refine le_antisymm (le_of_not_gt ?_) (g.nn _)
    exact fun y => p ((g.radius.pos _).mp (dist_nonneg.trans_lt (g.inside y)))
  rw [g.center,g.shift _ mi,z,zero_smul,add_zero] at eq
  exact p (g.route.visits _ mi ne eq)

theorem Glide.original (mi : i ∈ D) (mj : j ∈ D) (n : i ≠ j)
    (e : (M (f i)).2 = (M (f j)).2) : Clear.Still f I M i := by
  have k : i ≠ t := fun h => n (h.trans (g.isolated mj (e.symm.trans (by rw [h]))).symm)
  have k' : j ≠ t := fun h => n (by rw [h]; exact g.isolated mi (e.trans (by rw [h])))
  rcases lt_trichotomy (f j).1 (f i).1 with l|l|l
  · exact (g.collision mi k (g.route.sub mj) l e).1
  · exact (n (g.route.inj (g.route.sub mi) (g.route.sub mj) (M.injective
      (Prod.ext ((g.height _).trans (l.symm.trans (g.height _).symm)) e)))).elim
  exact (g.collision mj k' (g.route.sub mi) l e.symm).2

theorem Glide.thin (conv : OrdConnected I) (old : ∀ v, Thin f I v) (v : Z) :
    Thin (M ∘ f) I v := by
  apply (old v).preserve conv
  intro x m right y ne
  have moved : M (f x) ≠ f x := fun e => ne ((congrArg Prod.snd e).symm.trans y)
  have out : x ∉ H := fun e => moved (g.fix _ e)
  have sub : I ∩ Hᶜ ⊆ D := fun t b =>
    (show t ∈ D ∪ H by rw [g.route.cover]; exact b.1).resolve_right b.2
  have n : Hᶜ ∈ 𝓝[>] x := mem_nhdsWithin_of_mem_nhds (g.route.fixed.isClosed.isOpen_compl.mem_nhds out)
  apply Eventually.frequently
  filter_upwards [inter_mem right n,self_mem_nhdsWithin] with z hz p eq
  exact moved ((g.original (sub ⟨m,out⟩) (sub hz) (show x < z from p).ne
    (y.trans eq.symm)).at_point m)

end
end Tame.Angle

end
