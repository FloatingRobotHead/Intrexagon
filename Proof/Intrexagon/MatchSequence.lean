module

public import Intrexagon.MatchMesh

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Matching
open Function hiding extend
open Set Topology Filter Metric WeakSakuma Banks Poly Subdivision
open Double (Sphere)
open scoped OnePoint
noncomputable section
variable {K : Knot} {H : Space ≃ₜ R3} {a b u v t l r ε δ : ℝ} {X B : Set Sphere}
  {f : Plane → R3} {w : R3 → Sphere} {h j : Sphere → Sphere} {x y : R3}
open Tame.Cut
variable {D : Set Sphere}
attribute [local instance] Double.metric
variable {C F U V W Z : Set Sphere}
variable {𝒜 ℬ 𝒞 : Set (Set Sphere)} {j₁ : Sphere → Sphere}

theorem Change.trans (p : Change Z h 𝒜 ε j ℬ) (q : Change Z j ℬ δ j₁ 𝒞) :
    Change Z h 𝒜 δ j₁ 𝒞 := by
  refine ⟨q.keep.trans p.keep,q.small,?_⟩
  intro U i
  obtain ⟨V,v,l,r⟩ := q.sub _ i
  obtain ⟨W,w,a,b⟩ := p.sub _ v
  exact ⟨W,w,l.trans a,r.trans b⟩

structure Stage (K : Knot) (C D Z : Set Sphere) where
  map : Sphere → Sphere
  balls : Set (Set Sphere)
  assembled : Assembly K univ univ C D Z map balls

namespace Stage

def homeo (s : Stage K C D Z) : Sphere ≃ₜ Sphere :=
  let bij : Bijective s.map := ⟨fun _ _ => s.assembled.fit.inj (mem_univ _) (mem_univ _),
    fun y => (s.assembled.fit.onto (mem_univ y)).imp fun _ h => h.2⟩
  have c : Continuous (Equiv.ofBijective s.map bij) := continuousOn_univ.mp s.assembled.fit.cont
  c.homeoOfEquivCompactToT2

theorem next (s : Stage K C D Z) (c : ∀ t, View.BoxAt K t) (no : ¬ Minor.HasCertificate K)
    (v : 0 < ε) : ∃ r : Stage K C D Z, Change Z s.map s.balls ε r.map r.balls := by
  obtain ⟨j,ℬ,p,q⟩ := s.assembled.refine c no v
  exact ⟨⟨j,ℬ,p⟩,q⟩

theorem sequence (s : Stage K C D Z) (c : ∀ t, View.BoxAt K t) (no : ¬ Minor.HasCertificate K) :
    ∃ H B, Cells.Shrinking C D H B ∧ ∀ n, EqOn (H n) s.map Z := by
  have step (n : ℕ) (r : Stage K C D Z) :=
    r.next c no (show 0 < (1/2:ℝ)^(n+1) by positivity)
  choose F f using step
  let U : ℕ → Stage K C D Z := Nat.rec s F
  have succ (n : ℕ) : Change Z (U n).map (U n).balls ((1/2:ℝ)^(n+1))
      (U (n+1)).map (U (n+1)).balls := f n (U n)
  have later (n m : ℕ) (l : n < m) :
      Change Z (U n).map (U n).balls ((1/2:ℝ)^m) (U m).map (U m).balls := by
    induction m, l using Nat.le_induction with
    | base => exact succ _
    | succ m _ ih => exact ih.trans (succ m)
  refine ⟨fun n => (U n).homeo,fun n => (U n).balls,
    ⟨fun n => (U n).assembled.visits,?_,?_⟩,?_⟩
  · intro n m i x
    rcases i.eq_or_lt with rfl|l
    · exact Or.inl rfl
    obtain ⟨U,u,b⟩ := mem_sUnion.mp ((U m).assembled.cover.symm.subset (mem_univ x))
    obtain ⟨V,v,i,j⟩ := (later _ _ l).sub U u
    exact Or.inr ⟨V,v,i b,j (mem_image_of_mem _ b)⟩
  · intro ε p
    have u := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    filter_upwards [u.eventually (gt_mem_nhds p),eventually_gt_atTop 0] with n i j
    intro V v x a y b
    have q := (later 0 n j).small V v
    exact ⟨(q.1 x a y b).trans i,(q.2 _ (mem_image_of_mem _ a) _ (mem_image_of_mem _ b)).trans i⟩
  rintro (_|n)
  · exact fun _ _ => rfl
  exact (later 0 _ (Nat.succ_pos n)).keep

end Stage
end
end Tame.Matching

end
