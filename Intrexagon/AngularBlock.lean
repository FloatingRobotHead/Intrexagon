module

public import Intrexagon.AngularBarrier

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Angle
open Set Filter Topology Placed Chord Support
noncomputable section

variable {J : Camera} {K : Knot} {p t a b c d i j k x y u v w r s : ℝ} {D F V : Set ℝ}
  {C U : Set Pt}
open Graph Engulf Level
variable {g : ℝ → ℝ} {m : ℝ} {S T' : Set ℝ}

theorem angle_higher (f : Faithful J) (n : depth J K t p < 0)
    (l : Bond J K p t i) : SameAngle J K t p i := by
  apply Central.angle ⟨l.high,l.same.symm⟩ f n
  intro h
  exact l.lt.ne (by simp only [alt,ray,h])

theorem Scene.barrier (s : Scene J K t D C p)
    (d : Bond J K p i j) (w : ¬ OrdinaryFull J K p i j)
    (si : SameAngle J K t p i) (sj : SameAngle J K t p j) (nz : factor J K t p i ≠ 0)
    (u : reciprocal J K t p i < reciprocal J K t p j) :
    ∃ U, Barrier J K t p C j U ∧ ∀ᶠ x in 𝓝 i, proj J K p x ∈ closure U := by
  have c := s.sel.cover
  have same := (si.central s.neg d.low).2
  obtain ⟨x,y,m,S,T',n,h⟩ := persistent s.regular s.neg d w
  obtain ⟨g,q⟩ := h.graph n c (Or.inr si) (Or.inr sj) (s.broad x y n)
  let F : Axis := ⟨x,y,g,1,n,one_ne_zero⟩
  have o : (proj J K p i).2 ≠ 0 := (congrArg Prod.snd same).trans_ne s.off
  obtain ⟨U,f,k,e,b⟩ := Axis.tighten (F := F) rfl d h.left h.right h.nonneg o
    (h.keep.self_of_nhdsWithin s.mem).2
  rw [same,center s.neg] at f
  obtain ⟨_,sign,res⟩ := h.sides q c si sj d
  refine ⟨U,⟨f,reaches_side c si d.low nz e,b,F,q,k,?_,?_⟩,e⟩
  · simpa only [Axis.PlacedOn,F,mul_one] using sign
  intro on
  have o := (res (Or.inr on)).resolve_right fun r => u.not_gt r.1
  rw [proj_look] at o
  simpa only [Axis.Curved,F,one_mul] using q.strict s.angle s.view.rich s.view.faithful o.2

theorem Barrier.union {Y : Set (Set Pt)} (fin : Y.Finite) (ne : Y.Nonempty)
    (k : ∀ U ∈ Y, Barrier J K t p C j U) (m : proj J K t p ∈ C)
    (s : SameAngle J K t p j) (f : front J K p j) :
    Side (⋃₀ Y) (proj J K t p) ∧
      ∀ᶠ y in 𝓝 j, proj J K p y ∉ ⋃₀ Y ∧
        (proj J K p y ∈ closure (⋃₀ Y) → proj J K p y ∈ weak J K p (ordinary J K p)) := by
  obtain ⟨U,u⟩ := ne
  refine ⟨Side.star fin (fun _ v => (k _ v).1) u
    (fun _ v => (k _ u).overlap (k _ v) m s f),?_⟩
  have v := (eventually_all_finite fin).mpr (fun U u => (k U u).2.2.1)
  filter_upwards [v] with x y
  constructor
  · rintro ⟨V,a,b⟩
    exact (y V a).1 b
  rw [fin.closure_sUnion]
  intro s
  obtain ⟨V,a,b⟩ := mem_iUnion₂.mp s
  exact (y V a).2 b

end
end Tame.Angle

end
