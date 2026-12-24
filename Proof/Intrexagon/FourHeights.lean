module

public import Intrexagon.DoubleModel
public import Intrexagon.OrderedHeights

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Stack
open Set Turn Metric PL
noncomputable section

structure Bands (r : ℝ) (a b c d : Z → ℝ) : Prop where
  pos : 0 < r
  ca : Continuous a
  cb : Continuous b
  cc : Continuous c
  cd : Continuous d
  low : ∀ u ∈ disk, a u < b u
  mid : ∀ u ∈ disk, b u ≤ c u
  high : ∀ u ∈ disk, c u < d u
  same : ∀ u ∈ disk, b u = c u ↔ ‖u‖ ≤ r

variable {r : ℝ} {a b c d : Z → ℝ}

private theorem match_order {a b c d w : ℝ}
    (ab : a < b) (bc : b ≤ c) (cd : c < d)
    (pos : 0 ≤ w) (small : w < 1) (zero : w = 0 ↔ b = c)
    (i j : Fin 4) :
    ![a,b,c,d] i ≤ ![a,b,c,d] j ↔ ![-1,-w,w,1] i ≤ ![-1,-w,w,1] j := by
  have edge := neg_lt_neg small
  rcases bc.eq_or_lt with eq|lt
  ·
    let π : Fin 4 → Fin 3 := ![0,1,1,2]
    have collapse {x y z : ℝ} (xy : x < y) (yz : y < z) :
        ![x,y,y,z] i ≤ ![x,y,y,z] j ↔ π i ≤ π j := by
      have inc : StrictMono ![x,y,z] := by
        rw [Fin.strictMono_iff_lt_succ]
        simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
        exact ⟨xy,yz⟩
      have e : ![x,y,y,z] = ![x,y,z] ∘ π := by
        apply funext
        simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
        exact ⟨rfl,rfl,rfl,rfl⟩
      rw [e]
      exact inc.le_iff_le
    rw [eq,zero.mpr eq,neg_zero]
    exact (collapse (ab.trans_eq eq) cd).trans (collapse neg_one_lt_zero zero_lt_one).symm
  have forward {x y z t : ℝ} (xy : x < y) (yz : y < z) (zt : z < t) :
      StrictMono ![x,y,z,t] := by
    rw [Fin.strictMono_iff_lt_succ]
    simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
    exact ⟨xy,yz,zt⟩
  have hw := pos.lt_of_ne (Ne.symm (mt zero.mp lt.ne))
  exact (forward ab lt cd).le_iff_le.trans
    (forward edge ((neg_neg_of_pos hw).trans hw) small).le_iff_le.symm

theorem Bands.match_heights (e : Bands r a b c d) :
    ∃ H : Strip ≃ₜ Strip, Rising H ∧ ∀ u ∈ disk,
      (H (a u,u)).1 = -1 ∧ (H (b u,u)).1 = -notch r u ∧
      (H (c u,u)).1 = notch r u ∧ (H (d u,u)).1 = 1 := by
  let I := Fin 4 × ↥disk
  have : CompactSpace ↥disk := isCompact_iff_compactSpace.mp disk_compact
  have : Nonempty ↥disk := ⟨⟨0,center⟩⟩
  let base (i : I) := i.2.val
  let z (i : I) := ![a (base i),b (base i),c (base i),d (base i)] i.1
  let w (i : I) := ![-1,-notch r (base i),notch r (base i),1] i.1
  have cz : Continuous z := by
    rw [continuous_prod_of_discrete_left]
    simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
    exact ⟨e.ca.comp continuous_subtype_val,e.cb.comp continuous_subtype_val,
      e.cc.comp continuous_subtype_val,e.cd.comp continuous_subtype_val⟩
  have cw : Continuous w := by
    have cn := (notch_cont r).comp (continuous_subtype_val (p := fun u => u ∈ disk))
    rw [continuous_prod_of_discrete_left]
    simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
    exact ⟨continuous_const,cn.neg,cn,continuous_const⟩
  have order (i j : I) (eq : base i = base j) : z i ≤ z j ↔ w i ≤ w j := by
    have hx : base j ∈ disk := j.2.property
    obtain ⟨p,s,n⟩ := notch_bounds e.pos hx
    unfold z w
    rw [eq]
    exact match_order (e.low _ hx) (e.mid _ hx) (e.high _ hx) p s
      (n.trans (e.same _ hx).symm) _ _
  have data : Vertical.Data base z w :=
    ⟨continuous_subtype_val.comp continuous_snd,cz,cw,order⟩
  obtain ⟨H,h,f⟩ := data.rising
  refine ⟨H,h,fun u hu => ?_⟩
  exact ⟨congrArg Prod.fst (f (0,⟨u,hu⟩)),congrArg Prod.fst (f (1,⟨u,hu⟩)),
    congrArg Prod.fst (f (2,⟨u,hu⟩)),congrArg Prod.fst (f (3,⟨u,hu⟩))⟩

end
end Tame.Stack

end
