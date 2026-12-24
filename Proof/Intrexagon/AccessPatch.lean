module

public import Intrexagon.BlankBoundary

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Engulf
open Set Filter Topology Metric Flow Turn Stack
noncomputable section

structure Patch (E X B D : Set Z) (M : Z ≃ₜ Z) : Prop where
  approx : PL.Made M
  off : ∀ x ∉ D, Germ M x
  remain : ∀ x ∈ E, M x ∈ X → x ∉ B ∧ Germ M x

variable {E X B D S K : Set Z} {u p : Z} {ρ : ℝ} {F H : Z ≃ₜ Z}

theorem patch_of_gate (k : IsCompact B) (c : IsConnected B) (sub : B ⊆ D)
    (bd : Bornology.IsBounded D) (out : IsConnected Dᶜ) (op : IsOpen D)
    (cx : IsClosed X) (ce : IsClosed E) (pos : 0 < ρ) (good : closedBall p ρ ⊆ D ∩ Eᶜ)
    (e : PL.Made F) (g : ∀ x ∈ E ∪ Dᶜ, Germ F x)
    (f : MapsTo F (X ∩ frontier B) (ball p ρ)) (touch : (F '' B ∩ closedBall p ρ).Nonempty) :
    ∃ M, Patch E X B D M := by
  have within : F '' B ⊆ D := by
    rintro _ ⟨x,a,rfl⟩
    by_contra n
    have y : F x = x := F.injective (g _ (Or.inr n)).here
    rw [y] at n
    exact n (sub a)
  have gates : (F '' X) ∩ frontier (F '' B) ⊆ ball p ρ := by
    rw [← F.image_frontier]
    rintro _ ⟨⟨x,mx,rfl⟩,⟨y,my,a⟩⟩
    obtain rfl := F.injective a
    exact f ⟨mx,my⟩
  obtain ⟨H,a,w,t⟩ := evacuate_germs bd out op (k.image F.continuous)
    (c.image F F.continuous.continuousOn) within pos touch ce.isOpen_compl good
    (F.isClosedMap _ cx) gates
  refine ⟨(F.trans H).symm,(e.trans a).symm,
    fun x n => ((g x (Or.inr n)).join (w x n)).inverse,?_⟩
  intro v mv x
  have h := t _ (mem_image_of_mem F x)
  have eq : H (F ((F.trans H).symm v)) = v := (F.trans H).apply_symm_apply v
  obtain ⟨n,id0⟩ := h.resolve_left (fun bad => bad (eq.symm ▸ mv))
  have y := id0.here.symm.trans eq
  rw [y] at id0 n
  have z := g _ (Or.inl mv)
  exact ⟨fun q => n ⟨v,q,z.here⟩,(z.join id0).inverse⟩

theorem component_limit (cl : IsClosed K) (h : S ⊆ pathComponentIn Kᶜ p)
    (m : u ∈ closure S) (n : u ∉ K) : u ∈ pathComponentIn Kᶜ p := by
  by_contra b
  have f : u ∈ frontier (pathComponentIn Kᶜ p) :=
    ⟨closure_mono h m,fun a => b (interior_subset a)⟩
  exact frontier_reached cl.isOpen_compl p f n

theorem chosen_patch (cx : IsClosed X) (ce : IsClosed E) (conn : IsConnected (E ∪ Dᶜ))
    (bd : Bornology.IsBounded D) (out : IsConnected Dᶜ) (op : IsOpen D)
    (c : IsPathConnected S) (sub : S ⊆ D \ E) (e : u ∈ closure S)
    (k : IsCompact B) (b : IsConnected B) (nb : B ∈ 𝓝 u)
    (inc : B ⊆ D ∩ {y | y ∈ X → y ∈ closure S}) (no : Disjoint (frontier B) (E ∩ X)) :
    ∃ M, Patch E X B D M := by
  obtain ⟨p,mp,sp⟩ := mem_closure_iff.mp e (interior B) isOpen_interior
    (mem_interior_iff_mem_nhds.mpr nb)
  let K := E ∪ Dᶜ
  have ck : IsClosed K := ce.union op.isClosed_compl
  have i : Kᶜ ⊆ D := fun _ x => not_not.mp fun z => x (Or.inr z)
  have a0 : S ⊆ Kᶜ := fun _ m => not_or.mpr ⟨(sub m).2,fun a => a (sub m).1⟩
  have pn : p ∉ K := a0 sp
  have pc := c.subset_pathComponentIn sp a0
  have gate : X ∩ frontier B ⊆ pathComponentIn Kᶜ p := by
    rintro x ⟨m,w⟩
    have a := inc (k.isClosed.frontier_subset w)
    exact component_limit ck pc (a.2 m) (not_or.mpr
      ⟨fun q => disjoint_left.mp no w ⟨q,m⟩,fun q => q a.1⟩)
  obtain ⟨ρ,pos,l⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ck.isOpen_compl.mem_nhds pn)
  have bound := bd.subset (pathComponentIn_subset.trans i : pathComponentIn Kᶜ p ⊆ D)
  have cp : IsCompact (insert p (X ∩ frontier B)) :=
    ((k.of_isClosed_subset isClosed_frontier k.isClosed.frontier_subset).inter_left cx).insert p
  obtain ⟨F,w,g,z⟩ := compress_germs ck conn pn bound cp
    (insert_subset (mem_pathComponentIn_self pn) gate) (mem_pathComponentIn_self pn)
    isOpen_ball (mem_ball_self pos)
  refine patch_of_gate k b (fun _ m => (inc m).1) bd out op cx ce pos
    (fun _ y => ⟨i (l y),fun t => l y (Or.inl t)⟩) w
    (fun _ m => g _ (fun t => pathComponentIn_subset t m))
    (fun _ x => z (Or.inr x)) ?_
  exact ⟨F p,⟨p,interior_subset mp,rfl⟩,ball_subset_closedBall (z (mem_insert _ _))⟩

theorem Patch.unchanged (h : Patch E X B D F) {v : Z} (a : v ∈ E) (x : F v ∈ X) :
    F v = v ∧ v ∉ B ∧ v ∈ X := by
  obtain ⟨n,k⟩ := h.remain v a x
  exact ⟨k.here,n,by rwa [k.here] at x⟩

end
end Tame.Engulf

end
