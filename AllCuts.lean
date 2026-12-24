module

public import RearMany
public import VertexHalf
public import Straddling

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box
open Set Topology
noncomputable section

variable (K : Knot) {τ w : ℝ}

namespace Rear

def PhysicalSlice {W : ℕ → ℝ} (hw : ∀ a, 0 < W a) (hs : ∀ a, W a < 1/2)
    (f : ℕ → FrameBase τ → ℝ) (k : Bool) (t : ℝ) : Set Data :=
  closure {d | ∃ a x, growth K (hw a) (hs a) x k * f a x = t ∧
    key K (hw a) (hs a) x = d}

def StraddlingOn (τ : ℝ) (J : Set (Set Space)) (U : Set Data) :=
  ∀ (x : FrameBase τ) (l : LineParam), (∀ k, vertices K 0 x k ∈ through K l) →
    freeKey K (x,l) ∈ U → BoundaryStraddling K J x l

theorem StraddlingOn.hit {K : Knot} {J : Set (Set Space)}
    {W : ℕ → ℝ} {hw : ∀ a, 0 < W a} {hs : ∀ a, W a < 1/2}
    {f : ℕ → FrameBase τ → ℝ} {k : Bool} {t : ℝ}
    (s : StraddlingOn K τ J (PhysicalSlice K hw hs f k t))
    {a : ℕ} {x : FrameBase τ} (hit : growth K (hw a) (hs a) x k * f a x = t)
    (on : ∀ j, vertices K (W a) x j ∈ through K (wz K (hw a) (hs a) x)) :
    BoundaryStraddling K J (physicalFrame (hw a) (hs a) x) (wz K (hw a) (hs a) x) := by
  exact s _ _ (by rw [physical_vertices]; exact on)
    (subset_closure ⟨a,x,hit,rfl⟩)

set_option maxHeartbeats 900000 in

theorem miss_all (k : Bool) (ht : 0 < τ) (W : ℕ → ℝ)
    (hw : ∀ a, 0 < W a) (hs : ∀ a, W a < 1/2)
    {L : ℕ → ℝ} (hL : ∀ n, 0 < L n)
    {ι : ℕ → Type} [∀ a, Countable (ι a)] (S : ∀ a, ι a → Set (FrameBase τ))
    (small : ∀ a i, IsCompact (S a i) ∧ IsTotallyDisconnected (S a i) ∧
      ∀ x ∈ S a i, GoodRear K (hw a) (hs a) x)
    (J : Set (Set Space)) (cj : J.Countable) :
    ∃ C : ℕ → FrameBase τ → ℝ, (∀ a, Continuous (C a)) ∧
      (∀ a d u, C a (topEdge d,u) = C a (bottom d,u)) ∧
      (∀ a x, C a x ∈ Icc (3/4 : ℝ) (5/4)) ∧
      (∀ a n x, growth K (hw a) (hs a) x k * C a x = L n →
        ∀ i, x ∉ S a i) ∧
      (∀ a b (x y : FrameBase τ), x.1 = y.1 →
        (∀ i, gap (W a) x i = gap (W b) y i) → C a x = C b y) ∧
      ∀ n, StraddlingOn K τ J (PhysicalSlice K hw hs C k (L n)) := by
  choose E ce size safe using fun a => thin_cover (key_cont K (hw a) (hs a))
    (S a) (fun i => ⟨(small a i).1,(small a i).2.1⟩)
    (fun i b x hx _ hy e => recover K (hw a) (hs a) ht b hx.2 hy.2
      ((small a i).2.2 x hx.1) e)
  obtain ⟨D,cd,sd,cov⟩ := straddling_cover (τ := τ) K J cj
  let T := D ∪ ⋃ a, E a
  have ct : T.Countable := cd.union (countable_iUnion ce)
  have thin : ∀ V ∈ T, IsCompact V ∧ IsTotallyDisconnected V := by
    rintro V (h|h)
    · exact sd V h
    obtain ⟨a,ha⟩ := mem_iUnion.mp h
    exact size a V ha
  obtain ⟨B,cb,inside⟩ := physicalKey_compact K τ
  letI : CompactSpace B := isCompact_iff_compactSpace.mp cb
  letI : Countable T := ct.to_subtype
  let π (a : ℕ) (x : FrameBase τ) : B :=
    ⟨key K (hw a) (hs a) x,inside (W a) (hw a) (hs a) x⟩
  have cp (a) : Continuous (π a) :=
    (key_cont K (hw a) (hs a)).subtype_mk _
  let R (v : T) : Set B := Subtype.val ⁻¹' v.val
  have sr (v : T) : IsCompact (R v) ∧ IsTotallyDisconnected (R v) := by
    obtain ⟨compact,disc⟩ := thin _ v.property
    refine ⟨(compact.isClosed.preimage continuous_subtype_val).isCompact,?_⟩
    apply isTotallyDisconnected_of_image continuous_subtype_val.continuousOn Subtype.val_injective
    exact fun _ sub => disc _ (sub.trans (image_preimage_subset _ _))
  obtain ⟨f,bound,avoid⟩ := avoid_levels (fun x : B => readGap k x.val)
    ((readGap_cont k).comp continuous_subtype_val) (L := fun p : ℕ × T => L p.1)
    (fun p => hL p.1) (fun p => R p.2) (fun p => (sr p.2).1) (fun p => (sr p.2).2)
  let P (n : ℕ) := {v : B | readGap k v.val * f v = L n}
  have hit_inside (n a x) (hit : growth K (hw a) (hs a) x k * f (π a x) = L n) :
      π a x ∈ P n := by
    cases k <;> exact hit
  refine ⟨fun a => f ∘ π a,fun a => f.continuous.comp (cp a),?_,fun a x => bound (π a x),?_,?_,?_⟩
  · intro a d u
    apply congrArg f
    exact Subtype.ext (key_seam K (hw a) (hs a) d u)
  · intro a n x hit i h
    obtain ⟨V,hv,hx⟩ := mem_sUnion.mp (safe a i x h)
    exact avoid (n,⟨V,Or.inr (mem_iUnion.mpr ⟨a,hv⟩)⟩) (π a x) hx (hit_inside n a x hit)
  · intro a b x y base gaps
    apply congrArg f
    exact Subtype.ext (physicalKey_eq K (hw a) (hs a) (hw b) (hs b) base gaps)
  intro n x l on lim
  apply cov (x,l) _ on
  intro bad
  obtain ⟨U,hu,hx⟩ := mem_sUnion.mp bad
  have closed : IsClosed (P n) := isClosed_eq
    (((readGap_cont k).comp continuous_subtype_val).mul f.continuous) continuous_const
  have sub : PhysicalSlice K hw hs (fun b => f ∘ π b) k (L n) ⊆ Subtype.val '' P n := by
    apply closure_minimal _ (closed.isCompact.image continuous_subtype_val).isClosed
    rintro _ ⟨b,x,hx,rfl⟩
    exact ⟨π b x,hit_inside n b x hx,rfl⟩
  obtain ⟨v,hv,e⟩ := sub lim
  exact avoid (n,⟨U,Or.inl hu⟩) v (show v.val ∈ U from e.symm ▸ hx) hv

end Rear

end
end Tame.Ray.Box

end
