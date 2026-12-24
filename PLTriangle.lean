module
public import PLFace

@[expose] public section
namespace WeakSakuma.Terminal
open Tame.Poly Set Function Topology Metric HalfSquare
noncomputable section

private theorem simplex_small (w : Simplex) : w.val ∈ slab := by
  obtain ⟨a,b,c⟩ := w.property
  simp only [slab,mem_setOf,Prod.norm_def,Real.norm_eq_abs,max_le_iff,abs_le]
  exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩

private theorem tri_small : MapsTo triCoord slab slab := by
  intro x hx
  let p : Box := ⟨x,by rw [mem_closedBall,dist_zero_right]; exact hx⟩
  exact simplex_small (tri p)

private theorem tri_form {f : Simplex → R3} (p : SimplexForm f) :
    BoxForm (f ∘ tri) := by
  obtain ⟨d,h,e⟩ := p
  have a := (Writes.ident slab id).fst
  have b := (Writes.ident slab id).snd
  have form {g : Plane → ℝ} (u : Form slab g) :
      Form slab (fun x => (2*g x + 1 - min x.1 x.2)/4) := by
    apply ((((u.mul 2).add (Writes.const slab id (1:ℝ))).sub (a.mn b)).mul (1/4)).congr
    intro x _
    exact one_div_mul_eq_div _ _
  exact ⟨d ∘ triCoord,h.comp ((form a).prod (form b)) tri_small,fun x => e (tri x)⟩

theorem Simplicial.Chart.pl_face {V X : Type} [TopologicalSpace X] [T2Space X]
    {q : X → R3} {mark : X → Set V} {a b c : V}
    (t : Simplicial.Chart mark a b c) (p : SimplexForm (q ∘ t.f)) :
    PLFace q (mark ⁻¹' Simplicial.face a b c) (mark ⁻¹' Simplicial.rimCells a b c) := by
  have e := (t.emb.continuous.comp tri_cont).isClosedEmbedding
    (t.emb.injective.comp tri_left.injective)
  refine ⟨t.f ∘ tri,e,(tri_right.surjective.range_comp t.f).trans t.image,?_,tri_form p⟩
  rw [← t.preimage Simplicial.rim_sub t.rim]
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨x,rfl⟩
    exact ⟨tri (edge x),(tri_edge _).mpr (by
      change ‖x.val‖ = 1
      simpa only [mem_sphere,dist_zero_right] using x.property),rfl⟩
  rintro _ ⟨w,hw,rfl⟩
  obtain ⟨x,rfl⟩ := tri_right.surjective w
  have m : x.val ∈ sphere (0 : Plane) 1 := by
    rw [mem_sphere,dist_zero_right]
    exact (tri_edge _).mp hw
  exact ⟨⟨x.val,m⟩,rfl⟩

theorem SimplexForm.path {f : Simplex → R3} (p : SimplexForm f) (legs : Bool) :
    SideForm (f ∘ Simplicial.path legs) := by
  obtain ⟨d,h,e⟩ := p
  let k (x : Plane) := if legs then (max x.1 0,max (-x.1) 0) else
    ((1+x.1)/2,(1-x.1)/2)
  have sub : MapsTo k slab slab := by
    intro x hx
    have r : x.1 ∈ Icc (-1:ℝ) 1 := by
      simp only [slab,mem_setOf,Prod.norm_def,Real.norm_eq_abs,max_le_iff] at hx
      exact abs_le.mp hx.1
    exact simplex_small (Simplicial.path legs ⟨x.1,r⟩)
  refine ⟨d ∘ k,h.comp ?_ sub,fun x => e (Simplicial.path legs x)⟩
  have a := (Writes.ident slab id).fst
  have b : Form slab (fun _ => (1:ℝ)) := Writes.const slab id 1
  cases legs
  · refine (((b.add a).mul (1/2)).prod ((b.sub a).mul (1/2))).congr ?_
    intro x _
    dsimp [k]
    ext <;> ring
  exact (a.mx (Writes.const _ id 0)).prod (a.neg.mx (Writes.const _ id 0))

end
end WeakSakuma.Terminal
end
