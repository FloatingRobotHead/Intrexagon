module
public import PLCone
public import AngularArc

@[expose] public section
namespace WeakSakuma.Terminal
open Tame.Poly Set Topology Function HalfSquare Metric
noncomputable section

private theorem rim_val_mem (x : Rim) : x.val ∈ range rim := by
  obtain ⟨s,rfl⟩ := square.surjective x
  exact ⟨s,rfl⟩

private theorem box_val_mem (x : Box) : x.val ∈ slab := by
  simpa only [mem_closedBall,dist_zero_right] using! x.property

theorem BoxForm.reparametrize {f : Box → R3} (h : BoxForm f) {E : Box → Box}
    {K : Plane → Plane} (rep : ∀ x : Box, K x.val = (E x).val)
    (p : Form slab K) :
    BoxForm (f ∘ E) := by
  obtain ⟨d,fd,ed⟩ := h
  have sub : MapsTo K slab slab := by
    intro x hx
    let z : Box := ⟨x,by simpa only [mem_closedBall,dist_zero_right] using! hx⟩
    change K z.val ∈ slab
    rw [rep]
    exact box_val_mem _
  refine ⟨d ∘ K,fd.comp p sub,fun x => ?_⟩
  rw [comp_apply,rep,ed,comp_apply]

theorem PLFace.align {X : Type} [TopologicalSpace X] [T2Space X] {q : X → R3} {U B : Set X}
    (h : PLFace q U B) (inj : Injective q ∨ q = 0) {a : Side → X} (ea : IsEmbedding a)
    (sub : range a ⊆ B) (pl : SideForm (q ∘ a)) :
    ∃ f : Box → X, IsClosedEmbedding f ∧ range f = U ∧ range (f ∘ edge) = B ∧
      BoxForm (q ∘ f) ∧ ∀ s, f (edge (bottom s)) = a s := by
  classical
  obtain ⟨f,ef,rf,bf,ff⟩ := h
  have pull (s : Side) : ∃ t : Rim, f (edge t) = a s := by
    change a s ∈ range (f ∘ edge)
    rw [bf]
    exact sub (mem_range_self _)
  choose u hu using pull
  have eu : IsEmbedding u := (ef.isEmbedding.comp edge_emb).of_comp_iff.mp
    (by rw [show (f ∘ edge) ∘ u = a from funext hu]; exact ea)
  obtain ⟨e,eb,outer_form⟩ := pl_arc_extension eu
  let k (x : Plane) := if hx : x ∈ sphere (0 : Plane) 1 then (e ⟨x,hx⟩).val else 0
  have ke (x : Rim) : k x.val = (e x).val := dif_pos x.property
  let S := range (fun s : Side => (bottom s).val)
  have hit (s : Side) : f (edge (e (bottom s))) = a s := by rw [eb,hu]
  obtain ⟨E,ee,form⟩ := pl_cone e ke
  refine ⟨f ∘ E,ef.comp E.isClosedEmbedding,(E.surjective.range_comp f).trans rf,?_,?_,?_⟩
  · rw [show (f ∘ E) ∘ edge = (f ∘ edge) ∘ e from
        funext (fun t => congrArg f (ee t)),e.surjective.range_comp,bf]
  case refine_3 => intro s; rw [comp_apply,ee,hit]
  rcases inj with inj|rfl
  case inr =>
    exact ⟨fun _ => 0,Writes.const _ id 0,
      fun _ => rfl⟩
  have bottom_form : Form S k := by
    obtain ⟨d,fd,ed⟩ := ff
    obtain ⟨g,fg,eg⟩ := pl
    have id' : InjOn d (range rim) := by
      rintro _ ⟨s,rfl⟩ _ ⟨t,rfl⟩ p
      have eq : q (f (edge (square s))) = q (f (edge (square t))) :=
        (ed (edge (square s))).symm.trans (p.trans (ed (edge (square t))))
      exact congrArg (fun x : Box => x.val) (ef.injective (inj eq))
    have small : S ⊆ slab := by
      rintro _ ⟨s,rfl⟩
      exact box_val_mem (edge (bottom s))
    apply rim_inverse_form_on fd id' (fg.mono small)
    · rintro _ ⟨s,rfl⟩
      rw [ke]
      exact rim_val_mem _
    rintro _ ⟨s,rfl⟩
    rw [ke]
    exact (ed (edge (e (bottom s)))).trans ((congrArg q (hit s)).trans (eg s).symm)
  have both := outer_form k ke
  have merged := bottom_form.join both
  obtain ⟨K,rep,p⟩ := form (merged.mono (by rw [union_sdiff_self]; exact subset_union_right))
  exact ff.reparametrize rep p

end
end WeakSakuma.Terminal
end
