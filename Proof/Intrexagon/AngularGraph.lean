module

public import Intrexagon.AngularExchange

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Angle
open Set Filter Topology Placed Chord Support
noncomputable section

variable {J : Camera} {K : Knot} {p t a b c d i j k x y u v w r s : ℝ} {D : Set ℝ} {A B T : Pt}
  {C H U : Set Pt}
open Graph
open scoped NNReal

structure GraphAt (C : Set Pt) (A : Pt) (a b : ℝ) (g : ℝ → ℝ) : Prop where
  nz : b ≠ 0
  lip : ∃ M, LipschitzWith M g
  graph : ∀ᶠ B in 𝓝[C] A, g (shear a b B).1 = (shear a b B).2
  interval : ∀ U ∈ 𝓝[C] A,
    ∀ᶠ x in 𝓝 (shear a b A).1, (x,g x) ∈ shear a b '' U

variable {m : ℝ} {S R' : Set ℝ}

theorem Persistent.graph (h : Persistent (look J a b) K t p i j D m S R')
    (n : b ≠ 0) (c : Coverage J K t p D C) (l : i = t ∨ SameAngle J K t p i)
    (r : j = t ∨ SameAngle J K t p j) (w : Wide C (proj J K t p) a b) :
    ∃ g, GraphAt C (proj J K t p) a b g := by
  obtain ⟨H,u,_,k,e⟩ := h.exchange c l r
  have kc := k.image (cont_shear a b)
  have ne : (shear a b '' H).Nonempty :=
    ⟨_,mem_image_of_mem _ (mem_of_mem_nhdsWithin c.mem u)⟩
  obtain ⟨g,q⟩ := e.tight h.nonneg (lt_add_one m) kc kc ne ne
  have eq (B) (v : B ∈ H) : g (shear a b B).1 = (shear a b B).2 :=
    le_antisymm (q.upper _ (mem_image_of_mem _ v)) (q.lower _ (mem_image_of_mem _ v))
  refine ⟨g,n,⟨⟨_,q.pos⟩,?_⟩,?_,?_⟩
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq,Real.dist_eq,abs_sub_le_iff]
    exact ⟨q.bound _ _,by rw [abs_sub_comm x y]; exact q.bound y x⟩
  · filter_upwards [u] with B v using eq B v
  intro U v
  filter_upwards [w _ (inter_mem u v)] with x ⟨B,⟨bh,bu⟩,ex⟩
  exact ⟨B,bu,Prod.ext ex (by rw [← ex]; exact (eq B bh).symm)⟩

def Broad (C : Set Pt) (A : Pt) :=
  ∀ a b : ℚ, (b:ℝ) ≠ 0 → Wide C A a b

theorem Central.either (h : Central J K t p i) (f : Faithful J) (n : depth J K t p < 0)
    (ht : t ∈ Ioo (p-1) p) (hi : i ∈ Ioo (p-1) p) :
    i = t ∨ SameAngle J K t p i := by
  by_cases s : K.curve i = K.curve t
  · have d := View.self_inj K (p-1)
    rw [sub_add_cancel] at d
    exact Or.inl (d hi ht s)
  exact Or.inr (h.angle f n s)

theorem graph_of_weak (c : Coverage J K t p D C) (w : Broad C (proj J K t p))
    (f : Faithful J) (v : Regular J K D p) (ht : t ∈ Ioo (p-1) p)
    (hi : i ∈ Ioo (p-1) p) (hj : j ∈ Ioo (p-1) p)
    (bond : Level.Bond J K p i j) (cent : proj J K p i = proj J K p t)
    (weak : ¬ OrdinaryFull J K p i j) :
    ∃ (a b : ℚ) (m : ℝ) (S T : Set ℝ) (g : ℝ → ℝ),
      Persistent (look J a b) K t p i j D m S T ∧ GraphAt C (proj J K t p) a b g := by
  obtain ⟨a,b,m,S,T,n,h⟩ := persistent v c.neg bond weak
  have l : Central J K t p i := ⟨bond.low,cent⟩
  have r : Central J K t p j := ⟨bond.high,bond.same.symm.trans cent⟩
  obtain ⟨g,q⟩ := h.graph n c (l.either f c.neg ht hi) (r.either f c.neg ht hj) (w a b n)
  exact ⟨a,b,m,S,T,g,h,q⟩

end
end Tame.Angle

end
