module

public import Intrexagon.Guard

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Support
open Placed Set Filter Topology
noncomputable section

variable {g : ℝ → ℝ} {i j k l p x : ℝ} {J : Camera} {K : Knot}

theorem Full.neg (h : Full g i k) : Full (-g) i k := ⟨h.2,by simpa using h.1⟩

theorem outer (h : Far g l j) (f : Full g i k) : Available₂ g i j k l := by
  rcases h with p|m
  · exact Or.inl ⟨p,f.1⟩
  · exact Or.inr ⟨m,by simpa [Far] using f.2⟩

theorem after (gk : g k = 0) (h : Far g i k) (f : Full g l j)
    (jx : j < x) (xl : x < l) (pos : 0 < g x) : Success g i j k l := by
  refine ⟨x,pos,?_⟩
  rcases lt_trichotomy x k with q|rfl|q
  · exact Or.inl ⟨jx,q,f.1,h⟩
  · exact (pos.ne' gk).elim
  · exact Or.inr (Or.inr ⟨q,xl,outer h f⟩)

theorem extra (gj : g j = 0) (gk : g k = 0) (h : Full g i k) (f : Full g l j)
    (ix : i < x) (xl : x < l) (pos : 0 < g x) : Success g i j k l := by
  rcases lt_trichotomy x j with q|rfl|q
  · exact ⟨x,pos,Or.inr (Or.inl ⟨ix,q,outer f.1 h⟩)⟩
  · exact (pos.ne' gj).elim
  · exact after gk h.1 f q xl pos

def End (g : ℝ → ℝ) (i : ℝ) :=
  Plus g i ∧ Minus g i ∧
  ((∃ r > i, ∀ u ∈ Icc i r, g u = 0) ∨ (∃ r < i, ∀ u ∈ Icc r i, g u = 0))

private theorem full_end (f : Full g i k) (flat : ∀ u ∈ Icc j l, g u = 0)
    (jk : j < k) (kl : k < l) : Plus g i ∧ Minus g i := by
  have eq : ∀ᶠ u in 𝓝 k, g u = 0 :=
    (eventually_mem_set.mpr (Icc_mem_nhds jk kl)).mono flat
  have e : Minus g i ∨ Plus g k := by simpa [Far] using f.2
  exact ⟨f.1.resolve_right (fun m => (m.and_eventually eq).exists.elim
    (fun _ z => z.1.ne z.2)),e.resolve_right (fun p => (p.and_eventually eq).exists.elim
    (fun _ z => z.1.ne' z.2))⟩

theorem ends (o : Ordered i j k l p) (h : Full g i k) (f : Full g l j)
    (flat : ∀ u ∈ Icc i l, g u = 0) : End g i ∧ End g l := by
  have a := full_end h flat (o.ij.trans o.jk) o.kl
  have b := full_end f flat o.ij (o.jk.trans o.kl)
  have il := o.ij.trans (o.jk.trans o.kl)
  exact ⟨⟨a.1,a.2,Or.inl ⟨_,il,flat⟩⟩,⟨b.1,b.2,Or.inr ⟨_,il,flat⟩⟩⟩

theorem Rules.flat (r : Rules J K p) (z : Linked J K i j k l p)
    (h : Full (signal J K p) i k) (f : Full (signal J K p) l j)
    (no : ¬ Minor.HasCertificate K) : ∀ u ∈ Icc i l, signal J K p u = 0 := by
  obtain ⟨_,_,_,_,_,_,a,b,c,d,_,_⟩ := z.two
  rintro x ⟨ix,xl⟩
  rcases ix.eq_or_lt with rfl|ix
  · exact a.level
  rcases xl.eq_or_lt with rfl|xl
  · exact d.level
  by_contra ne
  apply no
  apply r i j k l z
  rcases lt_or_gt_of_ne ne with neg|pos
  · right
    exact extra (by simp [b.level]) (by simp [c.level]) h.neg f.neg ix xl (by simpa using neg)
  · exact Or.inl (extra b.level c.level h f ix xl pos)

end
end Tame.Support

end
