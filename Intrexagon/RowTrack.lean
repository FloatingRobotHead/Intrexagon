module

public import Intrexagon.Placed
public import Intrexagon.Sight

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Placed
def ray (K : Knot) (p : ℝ) (t : ℝ) : Space := K.curve t - K.curve p

end Tame.Placed

namespace Tame.Level
open Set Filter Topology Matrix Minor Placed Sight
noncomputable section

structure Track (K : Knot) (p : ℝ) (F : ℕ → Hom) (t : ℝ) (r : Row) where
  u : ℕ → ℝ
  w : ℕ → ℝ
  time : Tendsto u atTop (𝓝 t)
  pos : ∀ i, 0 < w i
  limit : Tendsto (fun i => F i (w i,w i • Placed.ray K p (u i))) atTop (𝓝 r)

namespace Track
variable {K : Knot} {p : ℝ} {F : ℕ → Hom} {t v : ℝ} {A B : Row}

def Earlier (a : Track K p F t A) (b : Track K p F v B) : Prop :=
  ∀ᶠ i in atTop, a.u i < b.u i

theorem earlier (a : Track K p F t A) (b : Track K p F v B) (h : t < v) : a.Earlier b :=
  a.time.eventually_lt b.time h

def next (a : Track K p F t A) : Track K p F (t+1) A where
  u i := a.u i + 1
  w := a.w
  time := a.time.add_const 1
  pos := a.pos
  limit := by
    apply a.limit.congr'
    exact Eventually.of_forall fun i => by simp only [Placed.ray,K.periodic (a.u i)]

def map (a : Track K p F t A) (f : Row →ₗ[ℝ] Row) :
    Track K p (fun i => f.comp (F i)) t (f A) where
  u := a.u
  w := a.w
  time := a.time
  pos := a.pos
  limit := (f.continuous_of_finiteDimensional.tendsto A).comp a.limit

def origin (K : Knot) (p : ℝ) (view : ∀ i, F i (1,0) = eye) : Track K p F p eye where
  u _ := p
  w _ := 1
  time := tendsto_const_nhds
  pos _ := one_pos
  limit := by
    apply (tendsto_const_nhds (x := eye)).congr'
    exact Eventually.of_forall fun i => by simp only [Placed.ray,sub_self,smul_zero,view]

variable {i j k l m n : ℝ} {C D E G : Row}

theorem finish (a : Track K p F i A) (b : Track K p F j B) (c : Track K p F k C)
    (d : Track K p F l D) (e : Track K p F m E) (g : Track K p F n G)
    (ab : a.Earlier b) (bc : b.Earlier c) (cd : c.Earlier d) (de : d.Earlier e)
    (eg : e.Earlier g) (gi : n < i+1) (test : Test ![A,B,C,D,E,G]) :
    Minor.HasCertificate K := by
  let v x := ![K.curve (a.u x),K.curve (b.u x),K.curve (c.u x),K.curve (d.u x),
    K.curve (e.u x),K.curve (g.u x)]
  let w x := ![a.w x,b.w x,c.w x,d.w x,e.w x,g.w x]
  let S (x : ℕ) : Rows := fun y => F x (w x y,w x y • (v x y - K.curve p))
  have limits : ∀ y, (∀ x, 0 < w x y) ∧ Tendsto (fun x => S x y) atTop (𝓝 (![A,B,C,D,E,G] y)) := by
    simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
    exact ⟨⟨a.pos,a.limit⟩, ⟨b.pos,b.limit⟩, ⟨c.pos,c.limit⟩, ⟨d.pos,d.limit⟩,
      ⟨e.pos,e.limit⟩, ⟨g.pos,g.limit⟩⟩
  have cs : Tendsto S atTop (𝓝 ![A,B,C,D,E,G]) :=
    tendsto_pi_nhds.mpr fun y => (limits y).2
  obtain ⟨x,h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ :=
    (ab.and (bc.and (cd.and (de.and (eg.and
      ((g.time.eventually_lt (a.time.add_const 1) gi).and (cs.eventually test.stable))))))).exists
  exact Six.inscribed (K := K) (a := a.u x) (b := b.u x) (x := c.u x)
    (c := d.u x) (d := e.u x) (p := g.u x) ⟨h₁,h₂,h₃,h₄,h₅,h₆,
      h₇.projective (v := v x) (K.curve p) (F x) (w x) (fun y => (limits y).1 x) (fun _ => rfl)⟩

end Track
end
end Tame.Level

end
