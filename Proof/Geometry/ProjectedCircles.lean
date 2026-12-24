module
public import OrientedFaces
public import CycleRealize

@[expose] public section
namespace WeakSakuma.Position
open Set Function Topology Tower
noncomputable section

variable {V X : Type} [Fintype V] {K : Tower.Complex V} {g : StandardDisk → X}
  (e : StandardDisk ≃ₜ ↥K.points)

theorem double_off (g : StandardDisk → X) : ∀ x ∈ doubleCoords e g, x.1 ≠ x.2 := by
  rintro _ ⟨z,hz,rfl⟩ eq
  exact hz.1 (e.injective (Subtype.ext eq))

theorem projected_circles {u : Orientation V} {v : V → R3} {W : Set V}
    (F : Decomposition K v W (doubleCoords e g)) (inj : u.Coherent K)
    (nonzero : ∀ i, F.sign u i (F.a i) (F.b i) ≠ 0) :
    ∃ (L : Type) (_ : Fintype L) (γ : L → T → (V → ℝ) × (V → ℝ)),
      (∀ i, IsEmbedding (γ i)) ∧ (∀ i, Segments (range (γ i))) ∧
      (∀ i j, i ≠ j → Disjoint (range (γ i)) (range (γ j))) ∧
      (⋃ i, range (γ i)) ⊆ doubleCoords e g ∧
      (∀ x ∈ doubleCoords e g, x ∈ ⋃ i, range (γ i) ∨ x.swap ∈ ⋃ i, range (γ i)) ∧
      (∀ x ∈ ⋃ i, range (γ i), x.swap ∉ ⋃ i, range (γ i)) := by
  let J := Pieces K (doubleCoords e g)
  have orient (i : J) : ∃ x y, facePair K v i.val.1 i.val.2 = segment ℝ x y ∧
      0 < F.sign u i x y := by
    rcases lt_or_gt_of_ne (nonzero i) with h|h
    · exact ⟨F.b i,F.a i,(F.seg i).trans (segment_symm ..),by
        rw [Decomposition.sign,pairSign_neg]; exact neg_pos.mpr h⟩
    exact ⟨F.a i,F.b i,F.seg i,h⟩
  choose a b seg pos using orient
  let D : Decomposition K v W (doubleCoords e g) := ⟨F.data,a,b,seg⟩
  have ia : Injective a := by
    intro i j eq
    by_contra ne
    have lt := (D.adjacent inj i j ne (a i) (b i) (b j) (.inl ⟨rfl,rfl⟩) (.inl ⟨eq,rfl⟩)).2
    exact (mul_pos (pos i) (show 0 < F.sign u j (a i) (b j) by rw [eq]; exact pos j)).not_ge lt.le
  let r := D.other
  have ri : Involutive r := fun _ => Subtype.ext rfl
  have ra (i) : (a i).swap = b (r i) := by
    apply (D.ends_swap i (a i) (.inl rfl)).resolve_left
    intro h
    have k : (b i).swap = b (r i) := (D.ends_swap i (b i) (.inr rfl)).resolve_left
      (fun e => D.ne i (Prod.swap_injective (h.trans e.symm)))
    have lt := neg_neg_of_pos (pos i)
    have rev : F.sign u (r i) (a i).swap (b i).swap = - F.sign u i (a i) (b i) :=
      pairSign_swap u v _ _ _ _ (D.left i).2.2 (D.right i).2.2
    rw [← rev,show (a i).swap = a (r i) from h,k] at lt
    exact (pos (r i)).not_ge lt.le
  have rb (i) : (b i).swap = a (r i) := by rw [← ri i,← ra (r i),ri]; rfl
  have join (i : J) : ∃ j, (a i).swap = a j := by
    obtain ⟨k,ne,ends,_⟩ := D.neighbor i (a i) (.inl rfl)
    have e := ends.resolve_left fun h => ne (ia h.symm)
    exact ⟨r k,(congrArg Prod.swap e).trans (rb k)⟩
  choose s flip using join
  have cover : doubleCoords e g = ⋃ j, segment ℝ (a j) (b j) := D.cover
  have meet := D.meet
  have si : Involutive s := fun i => ia ((flip (s i)).symm.trans (by rw [← flip]; rfl))
  have next (i) : a (s (r i)) = b i := (flip (r i)).symm.trans (congrArg Prod.swap (rb i).symm)
  have off (i) (x) (hx : x ∈ segment ℝ (a i) (b i)) : x.1 ≠ x.2 :=
    double_off e g _ (by rw [cover]; exact mem_iUnion.mpr ⟨i,hx⟩)
  have sn (i) : s i ≠ i := by
    intro h
    exact off i _ (left_mem_segment ..) (congrArg Prod.snd ((flip i).trans (congrArg a h)))
  have rn (i) : r i ≠ i := by
    intro h
    obtain ⟨ok,s,_,_⟩ := D.data.info i
    obtain ⟨w,hw⟩ := Finset.card_pos.mp (show 0 < i.val.1.card by rw [s]; decide)
    exact Finset.disjoint_left.mp ok.2.2.2.2 hw (show w ∈ (r i).val.1 by rw [h]; exact hw)
  obtain ⟨P,L,fin,γ,pick,avoid,avoid',closed,emb,segments,dis,im⟩ := SegmentCycle.realize r s ri si rn sn
    a b next (fun _ _ h => .inl (ia h)) D.ne (fun i j n _ => meet i j n)
  have swap (i x) (h : x ∈ segment ℝ (a i) (b i)) :
      x.swap ∈ segment ℝ (a (r i)) (b (r i)) := by
    rw [← seg] at h ⊢
    exact flip_pair h
  refine ⟨L,fin,γ,emb,segments,dis,?_⟩
  rw [← im]
  refine ⟨iUnion₂_subset (fun i _ => (subset_iUnion (fun j => segment ℝ (a j) (b j)) i).trans cover.ge),?_,?_⟩
  · intro x hx
    obtain ⟨i,h⟩ := mem_iUnion.mp (cover.subset hx)
    rcases pick i with p|p
    · exact .inl (mem_iUnion₂.mpr ⟨i,p,h⟩)
    exact .inr (mem_iUnion₂.mpr ⟨_,p,swap i x h⟩)
  have start {x : Coords V} (hx : x ∈ ⋃ i ∈ P, segment ℝ (a i) (b i))
      (hy : x.swap ∈ ⋃ i ∈ P, segment ℝ (a i) (b i)) :
      ∃ i ∈ P, x = a i := by
    obtain ⟨i,p,hi⟩ := mem_iUnion₂.mp hx
    obtain ⟨j,q,hj⟩ := mem_iUnion₂.mp hy
    have diff : i ≠ r j := fun h => avoid j q (h ▸ p)
    exact (meet i (r j) diff x hi (swap j _ hj)).elim
      (fun h => ⟨i,p,h⟩) (fun h => ⟨_,closed p,h.trans (next i).symm⟩)
  intro x hx hy
  obtain ⟨i,p,rfl⟩ := start hx hy
  obtain ⟨j,q,e⟩ := start hy hx
  exact avoid' i p (ia (e.symm.trans (flip i)) ▸ q)

end
end WeakSakuma.Position
end
