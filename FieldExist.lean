module
public import OrientedFaces

@[expose] public section
namespace WeakSakuma.Position.Decomposition
open Set Topology Function Tower
noncomputable section
variable {V : Type} [Fintype V] {K : Tower.Complex V} {W : Set V}
    {v : V → R3} {u : Orientation V} {Z : Set (Coords V)}
    (D : Decomposition K v W Z)

private theorem endpoint_frame (inj : u.Coherent K) (x : Coords V) :
    ∃ F : Coords V, ∀ i, x = D.a i ∨ x = D.b i → Frame u v i.val.1 i.val.2 x F := by
  by_cases endp : ∃ i, x = D.a i ∨ x = D.b i
  · obtain ⟨i,hi⟩ := endp
    obtain ⟨j,ne,hj,inc⟩ := D.neighbor i x hi
    have next (k) (e : x = D.a k ∨ x = D.b k) :
        ∃ y, x = D.a k ∧ y = D.b k ∨ x = D.b k ∧ y = D.a k :=
      e.elim (fun a => ⟨_,.inl ⟨a,rfl⟩⟩) (fun b => ⟨_,.inr ⟨b,rfl⟩⟩)
    obtain ⟨y,ey⟩ := next i hi
    obtain ⟨z,ez⟩ := next j hj
    obtain ⟨F,fi,fj⟩ := (D.adjacent inj i j ne.symm x y z ey ez).1
    refine ⟨F,fun k hk => ?_⟩
    rcases inc k hk with rfl|rfl
    · exact fi
    · exact fj
  exact ⟨0,fun i hi => (endp ⟨i,hi⟩).elim⟩

theorem field_exists (inj : u.Coherent K) : ∃ G, D.Field u G := by
  choose G good using D.endpoint_frame inj
  exact ⟨G,good⟩

end
end WeakSakuma.Position.Decomposition
end
