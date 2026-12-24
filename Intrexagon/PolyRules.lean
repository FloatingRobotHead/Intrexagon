module
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Group.AddTorsor
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap

@[expose] public section
namespace Tame.Poly
open Set Function Topology Filter Metric
noncomputable section
variable {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
variable {ι κ : Type*} {U V : Set ι} {x : ι → X} {y z : ι → Y} {w : ι → Z}

def Writes (U : Set ι) (x : ι → X) (y : ι → Y) : Prop :=
  ∃ A : Set (X →ᵃ[ℝ] Y), A.Finite ∧ ∀ i ∈ U, ∃ a ∈ A, y i = a (x i)

abbrev Form (U : Set X) (f : X → Y) := Writes U id f

namespace Writes

theorem affine (U : Set ι) (x : ι → X) (a : X →ᵃ[ℝ] Y) :
    Writes U x (fun i => a (x i)) := ⟨{a},finite_singleton a,fun _ _ => ⟨a,rfl,rfl⟩⟩

theorem const (U : Set ι) (x : ι → X) (y : Y) : Writes U x (fun _ => y) :=
  affine U x (AffineMap.const ℝ _ y)

theorem ident (U : Set ι) (x : ι → X) : Writes U x x :=
  affine U x (AffineMap.id ℝ _)

theorem mono (p : Writes U x y) (s : V ⊆ U) : Writes V x y := by
  obtain ⟨A,a,b⟩ := p
  exact ⟨A,a,fun i h => b i (s h)⟩

theorem congr (p : Writes U x y) (e : EqOn y z U) : Writes U x z := by
  obtain ⟨A,a,b⟩ := p
  exact ⟨A,a,fun i h => by rw [← e h]; exact b i h⟩

theorem move (p : Writes U x y) {x' : ι → X} (e : EqOn x x' U) : Writes U x' y := by
  obtain ⟨A,a,b⟩ := p
  refine ⟨A,a,fun i h => ?_⟩
  rw [← e h]
  exact b i h

theorem reparam (p : Writes U x y) {f : κ → ι} {S : Set κ} (m : MapsTo f S U) :
    Writes S (fun i => x (f i)) (fun i => y (f i)) := by
  obtain ⟨A,a,b⟩ := p
  exact ⟨A,a,fun i h => b _ (m h)⟩

theorem join (p : Writes U x y) (q : Writes V x y) : Writes (U ∪ V) x y := by
  obtain ⟨A,a,b⟩ := p
  obtain ⟨B,c,d⟩ := q
  refine ⟨A ∪ B,a.union c,?_⟩
  rintro i (h|h)
  · exact (b i h).imp fun _ k => ⟨Or.inl k.1,k.2⟩
  exact (d i h).imp fun _ k => ⟨Or.inr k.1,k.2⟩

theorem either (p : Writes U x y) (q : Writes U x z) {f : ι → Y}
    (sel : ∀ i ∈ U, f i = y i ∨ f i = z i) : Writes U x f := by
  obtain ⟨A,a,b⟩ := p
  obtain ⟨B,c,d⟩ := q
  refine ⟨A ∪ B,a.union c,?_⟩
  intro i h
  rcases sel i h with e|e
  · exact (b i h).imp fun _ k => ⟨Or.inl k.1,e.trans k.2⟩
  exact (d i h).imp fun _ k => ⟨Or.inr k.1,e.trans k.2⟩

theorem trans (p : Writes U x y) (q : Writes U y w) : Writes U x w := by
  obtain ⟨A,a,b⟩ := p
  obtain ⟨B,c,d⟩ := q
  refine ⟨image2 (fun f g => g.comp f) A B,a.image2 _ c,?_⟩
  intro i h
  obtain ⟨f,t,u⟩ := b i h
  obtain ⟨g,l,r⟩ := d i h
  exact ⟨g.comp f,mem_image2.mpr ⟨f,t,g,l,rfl⟩,r.trans (congrArg g u)⟩

theorem post (p : Writes U x y) (a : Y →ᵃ[ℝ] Z) : Writes U x (fun i => a (y i)) :=
  p.trans (affine _ _ a)

theorem prod (p : Writes U x y) (q : Writes U x w) : Writes U x (fun i => (y i,w i)) := by
  obtain ⟨A,a,b⟩ := p
  obtain ⟨B,c,d⟩ := q
  refine ⟨image2 (fun f g => f.prod g) A B,a.image2 _ c,?_⟩
  intro i h
  obtain ⟨f,t,u⟩ := b i h
  obtain ⟨g,l,r⟩ := d i h
  exact ⟨f.prod g,mem_image2.mpr ⟨f,t,g,l,rfl⟩,Prod.ext u r⟩

theorem fst {t : ι → Y × Z} (p : Writes U x t) : Writes U x (fun i => (t i).1) :=
  p.post AffineMap.fst

theorem snd {t : ι → Y × Z} (p : Writes U x t) : Writes U x (fun i => (t i).2) :=
  p.post AffineMap.snd

theorem add (p : Writes U x y) (q : Writes U x z) : Writes U x (fun i => y i + z i) :=
  (p.prod q).post (AffineMap.fst + AffineMap.snd)

theorem sub (p : Writes U x y) (q : Writes U x z) : Writes U x (fun i => y i - z i) :=
  (p.prod q).post (AffineMap.fst - AffineMap.snd)

theorem smul (p : Writes U x y) (r : ℝ) : Writes U x (fun i => r • y i) :=
  p.post (r • AffineMap.id ℝ _)

theorem neg (p : Writes U x y) : Writes U x (fun i => -y i) :=
  p.post (-(AffineMap.id ℝ _))

theorem mul {g : ι → ℝ} (p : Writes U x g) (r : ℝ) : Writes U x (fun i => r * g i) :=
  p.smul r

theorem act {g : ι → ℝ} (p : Writes U x g) (v : Y) : Writes U x (fun i => g i • v) :=
  p.post (LinearMap.toSpanSingleton ℝ Y v).toAffineMap

theorem mx {g h : ι → ℝ} (p : Writes U x g) (q : Writes U x h) :
    Writes U x (fun i => max (g i) (h i)) := p.either q fun _ _ => max_choice _ _

theorem mn {g h : ι → ℝ} (p : Writes U x g) (q : Writes U x h) :
    Writes U x (fun i => min (g i) (h i)) := p.either q fun _ _ => min_choice _ _

theorem abs {g : ι → ℝ} (p : Writes U x g) : Writes U x (fun i => |g i|) :=
  p.either p.neg fun i _ => abs_choice _

theorem norm2 {g : ι → ℝ × ℝ} (p : Writes U x g) : Writes U x (fun i => ‖g i‖) := by
  simp only [Prod.norm_def,Real.norm_eq_abs]
  exact p.fst.abs.mx p.snd.abs

theorem norm3 {g : ι → ℝ × ℝ × ℝ} (p : Writes U x g) : Writes U x (fun i => ‖g i‖) := by
  simp only [Prod.norm_def,Real.norm_eq_abs]
  exact p.fst.abs.mx p.snd.norm2

end Writes

theorem Writes.select {J : Type} [Finite J] (g : J → ι → Y)
    (d : ∀ j, Writes U x (g j)) (w : ∀ i ∈ U, ∃ j, y i = g j i) : Writes U x y := by
  unfold Writes at d
  choose A a t using d
  refine ⟨⋃ j, A j,finite_iUnion a,?_⟩
  intro i h
  obtain ⟨j,e⟩ := w i h
  obtain ⟨b,m,r⟩ := t j i h
  exact ⟨b,mem_iUnion.mpr ⟨j,m⟩,e.trans r⟩

theorem Form.comp {D : Set Y} {f : Y → Z} (p : Form D f) (q : Writes U x y)
    (m : MapsTo y U D) : Writes U x (fun i => f (y i)) :=
  q.trans (p.reparam m)

end
end Tame.Poly
