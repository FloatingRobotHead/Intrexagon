module

public import Intrexagon.Pivot

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Support
open Placed Horizontal Filter Topology Set
noncomputable section

structure Mark (J : Camera) (K : Knot) (p : ℝ) (𝒮 : Set (Set ℝ))
    (S : Set ℝ) (i x a : ℝ) : Prop where
  on : AtPlane J K p i x a
  mem : i ∈ S
  flat : ∀ u ∈ S, signal J K p u = 0
  germ : ∃ R ∈ 𝒮, ∀ᶠ u in 𝓝 i, u ∈ S ↔ u ∈ R

variable {K : Knot} {J : Camera} {U S T A B D E : Set ℝ} {𝒮 : Set (Set ℝ)}
  {p x y i j k l a b c d s r : ℝ}

theorem Mark.site (h : Mark J K p 𝒮 S i x a) (s r : ℝ) :
    (change x s r,a) ∈ sites (reframe J s r) K p S :=
  ⟨i,h.mem,reframed h.on s r⟩

theorem Mark.touch (h : Mark J K p 𝒮 S i x a) (ns : s ≠ 0)
    (fixed : ¬ Movable (sites (reframe J s r) K p S) (change x s r,a)) :
    ∃ R ∈ 𝒮, Touch (J.X ∘ K.curve) (J.L ∘ K.curve) (through J K p x) R i := by
  obtain ⟨R,m,eq⟩ := h.germ
  refine ⟨R,m,(eq.self_of_nhds).mp h.mem,?_,?_⟩
  · rw [through_apply]
    exact on_line h.on
  · rintro ⟨f,g⟩
    apply fixed
    refine Varies.moves h.on h.flat ?_ ns r
    exact ⟨(f.and_eventually eq).mono (fun _ z => ⟨z.2.mpr z.1.1,z.1.2⟩),
      (g.and_eventually eq).mono (fun _ z => ⟨z.2.mpr z.1.1,z.1.2⟩)⟩

theorem Clean.movable (h : Clean (J.X ∘ K.curve) (J.L ∘ K.curve) 𝒮 p)
    (m : Mark J K p 𝒮 S i x a) (n : Mark J K p 𝒮 T j x b)
    (ne : a ≠ b) (ns : s ≠ 0) (r : ℝ) :
    Movable (sites (reframe J s r) K p S) (change x s r,a) ∨
      Movable (sites (reframe J s r) K p T) (change x s r,b) := by
  by_contra! bad
  obtain ⟨R,Rm,u⟩ := m.touch ns bad.1
  obtain ⟨W,Wm,v⟩ := n.touch ns bad.2
  have nz := (positive m.on).ne'
  have sep : J.L (K.curve i) ≠ J.L (K.curve j) := by
    intro eq
    apply ne
    have z := n.on.denom
    have rel : J.L (ray K p j) = J.L (ray K p i) := by simp [ray,eq]
    rw [rel] at z
    apply mul_right_cancel₀ nz
    exact m.on.denom.trans z.symm
  have center : value (J.X ∘ K.curve) (J.L ∘ K.curve) (through J K p x) p = 0 := by
    simp [through_apply,signed,ray]
  exact (h.one Rm Wm center sep u.mem v.mem u.eq v.eq).elim u.fixed v.fixed

private theorem rich_of_pairs {a b c d : Prop} (ab : a ∨ b) (ac : a ∨ c) (ad : a ∨ d)
    (bc : b ∨ c) (db : d ∨ b) (cd : c ∨ d) : rich a b c d := by
  by_cases ha : a
  · by_cases hb : b
    · exact cd.elim (fun hc => Or.inl ⟨ha,hb,hc⟩) (fun hd => Or.inr (Or.inl ⟨ha,hb,hd⟩))
    exact Or.inr (Or.inr (Or.inl ⟨ha,bc.resolve_left hb,db.resolve_right hb⟩))
  exact Or.inr (Or.inr (Or.inr ⟨ab.resolve_left ha,ac.resolve_left ha,ad.resolve_left ha⟩))

theorem Clean.common (h : Clean (J.X ∘ K.curve) (J.L ∘ K.curve) 𝒮 p)
    (ma : Mark J K p 𝒮 A i x a) (mb : Mark J K p 𝒮 B j x b)
    (mc : Mark J K p 𝒮 E k x c) (md : Mark J K p 𝒮 D l x d)
    (ac : a < c) (db : d < b) (ab : a ≠ b) (ad : a ≠ d) (bc : b ≠ c) (cd : c ≠ d)
    (ns : s ≠ 0) (v : Pivot (viewers (reframe J s x) K p U)) :
    Achieved (reframe J s x) K p U A B E D := by
  have va := ma.site s x
  have vb := mb.site s x
  have vc := mc.site s x
  have vd := md.site s x
  have m₁ := h.movable ma mb ab ns x
  have m₂ := h.movable ma mc ac.ne ns x
  have m₃ := h.movable ma md ad ns x
  have m₄ := h.movable mb mc bc ns x
  have m₅ := h.movable md mb db.ne ns x
  have m₆ := h.movable mc md cd ns x
  simp only [change,sub_self,mul_zero] at va vb vc vd m₁ m₂ m₃ m₄ m₅ m₆
  exact (same v va vb vc vd (rich_of_pairs m₁ m₂ m₃ m₄ m₅ m₆) ac db ad bc).achieved

theorem Clean.apart (h : Clean (J.X ∘ K.curve) (J.L ∘ K.curve) 𝒮 p)
    (ma : Mark J K p 𝒮 A i x a) (mb : Mark J K p 𝒮 B j y b)
    (mc : Mark J K p 𝒮 E k x c) (md : Mark J K p 𝒮 D l y d)
    (ac : a < c) (db : d < b) (xy : x ≠ y) (pu : p ∈ U) :
    ∃ s : ℝ, Achieved (reframe J s x) K p U A B E D := by
  have choice : ∃ s : ℝ, s ≠ 0 ∧ change y s x < change x s x := by
    rcases xy.lt_or_gt with l|r
    · exact ⟨-1,by norm_num,by simp [change]; linarith only [l]⟩
    · exact ⟨1,one_ne_zero,by simp [change,r]⟩
  obtain ⟨s,ns,lt⟩ := choice
  exact ⟨s,(different (base_mem _ _ pu) (ma.site s x) (mb.site s x) (mc.site s x) (md.site s x)
    (h.movable ma mc ac.ne ns x) (h.movable md mb db.ne ns x) lt ac db).achieved⟩

end
end Tame.Support

end
