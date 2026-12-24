module

public import Intrexagon.Listed
public import Intrexagon.BlockModel

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Support
open Placed Horizontal Set Filter Topology
noncomputable section

variable {p i j k l a b c d x y : ℝ} {J : Camera} {K : Knot}

theorem block_step (o : Ordered i j k l p) (h : AtPlane J K p i 1 a)
    (m : AtPlane J K p j 0 b) (n : AtPlane J K p l 0 d)
    (ac : a < c) (db : d < b)
    (osc : Oscillates (signal J K p) i) (pl : Plus (signal J K p) l)
    (move : Movable (sites J K p (keep (signal J K p) k ∩ Ioo j l)) (1,c)) :
    Minor.HasCertificate K := by
  have small : ∀ᶠ t : Pt in 𝓝 (1,c), 0 < Block.gap a t.2 d (t.1-1) := by
    have cont : Continuous (fun t : Pt => Block.gap a t.2 d (t.1-1)) := by
      unfold Block.gap
      fun_prop
    exact (cont.tendsto (1,c)).eventually (lt_mem_nhds (by simp [Block.gap,ac]))
  obtain ⟨t,⟨⟨u,⟨_,ju,ul⟩,q⟩,gt⟩,pg⟩ := (move.2.and_eventually small).exists
  have eq : 1+(t.1-1) = t.1 := by ring
  exact Block.inscribed o.ij ju ul o.lp o.pi h m (by rw [eq]; exact q) n
    (sub_pos.mpr gt) db pg osc pl

theorem Clean.block
    (clean : Clean (J.X ∘ K.curve) (J.L ∘ K.curve) (extended (signal J K p)) p)
    (f : Faithful J) (z : Linked J K i j k l p)
    (h : Full (signal J K p) i k) (g : Full (signal J K p) l j)
    (flat : ∀ u ∈ Icc i l, signal J K p u = 0) : Minor.HasCertificate K := by
  obtain ⟨e,e'⟩ := ends z.toOrdered h g flat
  obtain ⟨x,y,a,b,c,d,m₁,m₂,m₃,m₄,ac,db⟩ := z.two
  have il := z.ij.trans (z.jk.trans z.kl)
  have A := pinned m₁ e.list
  have D := pinned m₄ e'.list
  have diff : x ≠ y := by
    rintro rfl
    have ne := f.distinct m₁ m₄ il (z.lp.trans z.pi)
    exact (clean.movable A D ne one_ne_zero 0).elim (pinned_fixed m₁ _ _) (pinned_fixed m₄ _ _)
  let s := (x-y)⁻¹
  have ns : s ≠ 0 := inv_ne_zero (sub_ne_zero.mpr diff)
  have hx : change x s y = 1 := inv_mul_cancel₀ (sub_ne_zero.mpr diff)
  have hy : change y s y = 0 := by simp [change]
  have E := localized m₃ (Ioo_mem_nhds z.jk z.kl)
  have move := (clean.movable A E ac.ne ns y).resolve_left (pinned_fixed m₁ _ _)
  have ra := reframed m₁ s y
  have rb := reframed m₂ s y
  have rd := reframed m₄ s y
  rw [hx] at move ra
  rw [hy] at rb rd
  exact block_step z.toOrdered ra rb rd ac db (left_oscillation il flat e.1 e.2.1) e'.1 move

def FullRule (J : Camera) (K : Knot) (p : ℝ) :=
  ∀ i j k l, Linked J K i j k l p → Full (signal J K p) i k →
    Full (signal J K p) l j → Minor.HasCertificate K

end
end Tame.Support

end
