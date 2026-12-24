module
public import VertexFrame
public import DiskOrientation

@[expose] public section
namespace WeakSakuma.Position
open Set Function Topology Tower
open scoped Classical
noncomputable section

variable {V X : Type} [Fintype V] {K : Tower.Complex V} {W : Set V}
    {v : V → R3} {B : Set (Coords V)}

namespace Decomposition
variable (D : Decomposition K v W B)

def sign (_D : Decomposition K v W B) (u : Orientation V) (i : Pieces K B) := pairSign u v i.val.1 i.val.2

theorem left (i) : D.a i ∈ facePair K v i.val.1 i.val.2 := by
  rw [D.seg]
  exact left_mem_segment ..

theorem right (i) : D.b i ∈ facePair K v i.val.1 i.val.2 := by
  rw [D.seg]
  exact right_mem_segment ..

def other (i : Pieces K B) : Pieces K B := by
  refine ⟨i.val.swap,?_⟩
  obtain ⟨x,hx,a,b⟩ := i.property
  exact ⟨x.swap,D.data.swap x hx,b,a⟩

theorem ends_swap (i) (x) (ep : x = D.a i ∨ x = D.b i) :
    x.swap = D.a (D.other i) ∨ x.swap = D.b (D.other i) := by
  have m : x ∈ facePair K v i.val.1 i.val.2 := by
    rcases ep with rfl | rfl
    · exact D.left i
    · exact D.right i
  obtain ⟨ok,s,t,_⟩ := D.data.info i
  have n := (pair_endpoints D.data.generic ok s t m (D.seg i)).mp ep
  exact (pair_endpoints D.data.generic ok.flip t s (flip_pair m) (D.seg (D.other i))).mpr n.symm

theorem pair_of_ends (i x y) (e : x = D.a i ∧ y = D.b i ∨ x = D.b i ∧ y = D.a i) :
    x ∈ facePair K v i.val.1 i.val.2 ∧ y ∈ facePair K v i.val.1 i.val.2 ∧ x ≠ y := by
  rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨D.left i,D.right i,D.ne i⟩
  · exact ⟨D.right i,D.left i,(D.ne i).symm⟩

variable {u : Orientation V}

theorem adjacent (inj : u.Coherent K) (i j) (diff : i ≠ j) (x y z)
    (e : x = D.a i ∧ y = D.b i ∨ x = D.b i ∧ y = D.a i)
    (f : x = D.a j ∧ z = D.b j ∨ x = D.b j ∧ z = D.a j) :
    (∃ F, Frame u v i.val.1 i.val.2 x F ∧ Frame u v j.val.1 j.val.2 x F) ∧
      D.sign u i x y * D.sign u j x z < 0 := by
  obtain ⟨ok,s,t,_⟩ := D.data.info i
  obtain ⟨ok',s',t',_⟩ := D.data.info j
  obtain ⟨a,b,c⟩ := D.pair_of_ends i x y e
  obtain ⟨d,g,h⟩ := D.pair_of_ends j x z f
  exact vertex_frame inj D.data.generic ok ok' s t s' t' (fun eq => diff (Subtype.ext eq))
    a b d g c h

end Decomposition

end
end WeakSakuma.Position
end
