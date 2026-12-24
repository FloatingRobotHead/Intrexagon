module

public import Intrexagon.SquareMatch

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Square
open Set Function Topology Metric Filter WeakSakuma Poly
noncomputable section
variable {x y z p : Plane} {a b c r k l : ℝ} {F G : Plane ≃ₜ Plane} {f g : Plane → ℝ}
open Tame.Cut
variable {S : Set R3} {d e u v : Plane → R3}

theorem agree_small (h : Round S) (i : Disk d) (j : Disk e)
    (m : panel d ⊆ S) (n : panel e ⊆ S) (t : (face d ∩ face e).Nonempty) :
    ∃ (s : ℝ) (F G : Plane ≃ₜ Plane), |s| = 1 ∧ Act F ∧ Act G ∧
      ∀ z ∈ slab, d (F (half z)) = e (G (half (mirror s z))) := by
  obtain ⟨x,b,y,a,L,u,k⟩ := common_branch h i j m n t
  obtain ⟨F,q,l⟩ := move b
  obtain ⟨s,w,G,q',l'⟩ := affine L u a
  have h0 : Tendsto (mirror s) (𝓝 0) (𝓝 0) := by
    simpa only [mirror_zero] using (mirror_cont s).tendsto 0
  have f : ∀ᶠ z in 𝓝 0, d (F z) = e (G (mirror s z)) := by
    filter_upwards [l,k,h0.eventually l'] with z i j u
    rw [i,u,mirror_eq w]
    exact j
  obtain ⟨r,t,b⟩ := Metric.eventually_nhds_iff.mp f
  obtain ⟨δ,p,g⟩ := exists_between (lt_min t one_pos)
  obtain ⟨M,v,n⟩ := squeeze p (lt_min_iff.mp g).2.le
  refine ⟨s,_,_,w,q.comp v,q'.comp v,fun z r0 => ?_⟩
  have t0 : mirror s z ∈ slab := (mirror_norm w z).trans_le r0
  rw [Homeomorph.trans_apply,Homeomorph.trans_apply,n _ (half_in r0),n _ (half_in t0)]
  unfold half
  rw [← mirror_smul,← mirror_smul]
  apply b
  rw [dist_zero_right,norm_smul_of_nonneg p.le]
  exact (mul_le_of_le_one_right p.le (half_in' r0)).trans_lt (lt_min_iff.mp g).1

theorem divide_image (p : Divide S d e) {A : R3 → R3} (h : Fit A S S) (l : Form S A)
    (m : EqOn A id (panel d)) : Divide S d (A ∘ e) := by
  have t : MapsTo e slab S := image_subset_iff.mp p.right
  refine ⟨⟨p.a,⟨h.cont.comp p.b.cont t,h.inj.comp p.b.inj t,l.comp p.b.pl t⟩,?_,?_⟩,?_⟩
  · intro z k
    rw [comp_apply,← p.eq k]
    exact (m (mem_image_of_mem _ (rim_subset_slab k))).symm
  · rw [image_comp]
    apply disjoint_left.mpr
    rintro x a ⟨y,b,c⟩
    have i := h.inj (p.right (face_sub _ b)) (p.left (face_sub _ a))
      (c.trans (m (face_sub _ a)).symm)
    exact disjoint_left.mp p.dis a (i ▸ b)
  rw [panel,panel,image_comp]
  have r := h.image
  conv_lhs at r => rw [p.union,image_union,m.image_eq,image_id]
  exact r.symm

theorem nest (p : Divide S d e) (i : Disk u) (n : panel u ⊆ face e) :
    ∃ (s : ℝ) (v : Plane → R3), |s| = 1 ∧ Divide S d v ∧
      ∀ z ∈ slab, v (half z) = u (mirror s z) := by
  have m := n.trans ((face_sub _).trans p.right)
  obtain ⟨a,b,c⟩ := p.round.other i m
  have q : Divide S u a := ⟨b,c⟩
  have small : panel d ⊆ face a :=
    fun _ h => q.symm.out (p.left h) (fun t => disjoint_left.mp p.symm.miss (n t) h)
  obtain ⟨B,t,k,g,z⟩ := widen q p.a.compact.isClosed small
  have hit : (face e ∩ face B).Nonempty :=
    ⟨_,n (mem_image_of_mem _ (inner_slab zero_inner)),_,core_in (half_in (inner_slab zero_inner)),
      z 0 (inner_slab zero_inner)⟩
  obtain ⟨s,F,G,w,l,r,h⟩ := agree_small p.round p.b t p.right k hit
  obtain ⟨B',b',c'⟩ := p.round.other t k
  have R : Divide S B B' := ⟨b',c'⟩
  obtain ⟨A,a0,a1,a2,a3⟩ := r.symm.surface R.symm
  have eq : EqOn A id (panel d) :=
    a2.mono (fun _ h => face_sub _ (R.symm.out (p.left h) (disjoint_right.mp g h)))
  refine ⟨s,_,w,divide_image (l.side p) a0 a1 eq,fun x m => ?_⟩
  have v : mirror s x ∈ slab := (mirror_norm w _).trans_le m
  rw [comp_apply,comp_apply,h x m,a3 _ (r.slab (half_in' v)),G.symm_apply_apply,z _ v]

end
end Tame.Square

end
