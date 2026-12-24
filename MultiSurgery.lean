module

public import WeakSakuma

@[expose] public section
namespace WeakSakuma
open Set Function Topology
noncomputable section

structure DiskFrame (H : Type) where
  body : Set StandardDisk
  closed : IsClosed body
  hole : H → StandardDisk → StandardDisk
  emb : ∀ i, IsEmbedding (hole i)
  sep : ∀ i j, i ≠ j → Disjoint (range (hole i)) (range (hole j))
  cover : ∀ z, z ∈ body ∨ ∃ i, z ∈ range (hole i)
  edge : ∀ i z, hole i z ∈ body ↔ ∃ s, diskBoundary s = z
  outside : ∀ s, diskBoundary s ∈ body

variable {X : Type*} [TopologicalSpace X] [T2Space X]

theorem no_edge {z : StandardDisk} (h : ‖z.val‖ < 1) (s : T) : diskBoundary s ≠ z := by
  intro eq
  rw [← eq,diskBoundary,diskPoint_norm] at h
  simp at h

namespace DiskFrame
variable {H : Type} [Finite H] (F : DiskFrame H)

theorem fill {f : StandardDisk → X} (cf : Continuous f) (inj : InjOn f F.body)
    (g : H → StandardDisk → X) (emb : ∀ i, IsEmbedding (g i))
    (seam : ∀ i s, g i (diskBoundary s) = f (F.hole i (diskBoundary s)))
    (clean : ∀ i z, ‖z.val‖ < 1 → g i z ∉ f '' F.body)
    (dis : ∀ i j, i ≠ j → Disjoint (range (g i)) (range (g j))) :
    ∃ d : StandardDisk → X, IsClosedEmbedding d ∧ EqOn d f F.body ∧
      range d = f '' F.body ∪ ⋃ i, range (g i) := by
  let L (x : H × StandardDisk) := F.hole x.1 x.2
  have il : Injective L := by
    rintro ⟨i,x⟩ ⟨j,y⟩ e
    by_cases eq : i = j
    · subst j
      exact Prod.ext rfl ((F.emb i).injective e)
    exact (Set.disjoint_left.mp (F.sep i j eq) (mem_range_self x) ⟨y,e.symm⟩).elim
  let d := extend L (fun x => g x.1 x.2) f
  have inside (i : H) (z : StandardDisk) : d (F.hole i z) = g i z :=
    il.extend_apply _ _ (i,z)
  have keep : EqOn d f F.body := by
    intro z hz
    by_cases h : z ∈ range L
    · obtain ⟨⟨i,t⟩,rfl⟩ := h
      obtain ⟨s,rfl⟩ := (F.edge i t).mp hz
      exact (inside i _).trans (seam i s)
    exact extend_apply' _ _ _ h
  have cd : Continuous d := by
    apply continuous_iff_isClosed.mpr
    intro S cl
    have eq : d ⁻¹' S = (F.body ∩ f ⁻¹' S) ∪ ⋃ i, F.hole i '' (g i ⁻¹' S) := by
      ext x
      constructor
      · intro hx
        change d x ∈ S at hx
        rcases F.cover x with h|⟨i,y,rfl⟩
        · exact .inl ⟨h,by rw [mem_preimage,← keep h]; exact hx⟩
        exact .inr (mem_iUnion.mpr ⟨i,y,by rw [mem_preimage,← inside]; exact hx,rfl⟩)
      rintro (⟨h,k⟩|h)
      · rw [mem_preimage,keep h]; exact k
      obtain ⟨i,y,hy,rfl⟩ := mem_iUnion.mp h
      rw [mem_preimage,inside]; exact hy
    rw [eq]
    exact (F.closed.inter (cl.preimage cf)).union (isClosed_iUnion_of_finite
      (fun i => (F.emb i).continuous.isClosedMap _ (cl.preimage (emb i).continuous)))
  have unique {x y} (a : x ∈ F.body) (e : d x = d y) : x = y := by
    rw [keep a] at e
    rcases F.cover y with b|⟨i,z,rfl⟩
    · exact inj a b (e.trans (keep b))
    rcases disk_cases z with ⟨s,rfl⟩|hz
    · exact inj a ((F.edge i _).mpr ⟨s,rfl⟩) (e.trans ((inside i _).trans (seam i s)))
    exact (clean i _ hz ⟨_,a,e.trans (inside i _)⟩).elim
  have one : Injective d := by
    intro x y e
    rcases F.cover x with a|⟨i,z,rfl⟩
    · exact unique a e
    rcases F.cover y with b|⟨j,w,rfl⟩
    · exact (unique b e.symm).symm
    rw [inside,inside] at e
    by_cases eq : i = j
    · subst j
      exact congrArg (F.hole i) ((emb i).injective e)
    exact (Set.disjoint_left.mp (dis i j eq) (mem_range_self z) ⟨w,e.symm⟩).elim
  refine ⟨d,cd.isClosedEmbedding one,keep,?_⟩
  ext y
  constructor
  · rintro ⟨x,rfl⟩
    rcases F.cover x with a|⟨i,z,rfl⟩
    · exact .inl ⟨x,a,(keep a).symm⟩
    exact .inr (mem_iUnion.mpr ⟨i,z,(inside i _).symm⟩)
  rintro (⟨x,a,rfl⟩|h)
  · exact ⟨x,keep a⟩
  obtain ⟨i,z,rfl⟩ := mem_iUnion.mp h
  exact ⟨_,inside i z⟩

end DiskFrame

structure SurgeryData (X : Type*) [TopologicalSpace X] where
  V : Type
  [finite : Fintype V]
  holes : V → Type
  [small : ∀ v, Finite (holes v)]
  frame : ∀ v, DiskFrame (holes v)
  f : V → StandardDisk → X
  cf : ∀ v, Continuous (f v)
  inj : ∀ v, InjOn (f v) (frame v).body
  pairwise : ∀ v w, v ≠ w → Disjoint (f v '' (frame v).body) (f w '' (frame w).body)
  target : (Σ v, holes v) → V
  uniq : Injective target
  strip : (Σ v, holes v) → T × I → X
  emb : ∀ a, IsEmbedding (strip a)
  apart : ∀ a b, a ≠ b → Disjoint (range (strip a)) (range (strip b))
  start : ∀ a s, strip a (s,0) = f a.1 ((frame a.1).hole a.2 (diskBoundary s))
  finish : ∀ a, range (fun s => strip a (s,1)) = range (f (target a) ∘ diskBoundary)
  contact : ∀ a v x, x ∈ range (strip a) → x ∈ f v '' (frame v).body →
    (v = a.1 ∧ ∃ s, strip a (s,0) = x) ∨
    (v = target a ∧ ∃ s, f (target a) (diskBoundary s) = x)

attribute [instance] SurgeryData.finite SurgeryData.small

namespace SurgeryData
variable (G : SurgeryData X)

def Patch (i : G.V) : Set X := G.f i '' (G.frame i).body

def support (S : Set G.V) : Set X :=
  {x | ∃ i ∈ S, x ∈ G.Patch i ∨ ∃ a, x ∈ range (G.strip ⟨i,a⟩)}

def targets (S : Set G.V) : Set G.V :=
  {v | ∃ a, a.1 ∈ S ∧ G.target a = v}

theorem fill (S : Set G.V) (cl : G.targets S ⊆ S) :
    ∃ d : G.V → StandardDisk → X,
      (∀ i ∈ S \ G.targets S, IsClosedEmbedding (d i) ∧
        (∀ s, d i (diskBoundary s) = G.f i (diskBoundary s)) ∧ range (d i) ⊆ G.support S) ∧
      ∀ i ∈ S \ G.targets S, ∀ j ∈ S \ G.targets S, i ≠ j → Disjoint (range (d i)) (range (d j)) := by
  classical
  generalize eq : S.ncard = n
  induction n using Nat.strong_induction_on generalizing S with
  | ind n ih =>
  by_cases done : S ⊆ G.targets S
  · exact ⟨G.f,fun _ h => (h.2 (done h.1)).elim,fun _ h => (h.2 (done h.1)).elim⟩
  obtain ⟨i,_,_⟩ := not_subset.mp done
  have : Nonempty (StandardDisk → X) := ⟨G.f i⟩
  let Q := G.targets S
  let R := S \ Q
  have stable : G.targets Q ⊆ Q := by
    rintro _ ⟨a,h,rfl⟩
    exact ⟨a,cl h,rfl⟩
  obtain ⟨d,cap,apart⟩ := ih _ ((ncard_lt_ncard ⟨cl,done⟩).trans_eq eq) Q stable rfl
  have child {a : Σ v, G.holes v} (ha : a.1 ∈ R) : G.target a ∈ Q \ G.targets Q := by
    refine ⟨⟨a,ha.1,rfl⟩,?_⟩
    rintro ⟨b,h,e⟩
    exact ha.2 (G.uniq e ▸ h)
  have clear {i x} (hi : i ∈ R) (p : x ∈ G.Patch i) : x ∉ G.support Q := by
    rintro ⟨j,hj,q|⟨a,h⟩⟩
    · exact disjoint_left.mp (G.pairwise i j (fun e => hi.2 (e.symm ▸ hj))) p q
    rcases G.contact ⟨j,a⟩ i x h p with ⟨e,_⟩|⟨e,_⟩
    · exact hi.2 (e.symm ▸ hj)
    exact hi.2 ⟨⟨j,a⟩,cl hj,e.symm⟩
  have tip {a : Σ v, G.holes v} {x} (ha : a.1 ∈ R) (h : x ∈ range (G.strip a))
      (m : x ∈ G.support Q) : ∃ s, d (G.target a) (diskBoundary s) = x := by
    obtain ⟨j,hj,p|⟨b,k⟩⟩ := m
    · rcases G.contact a j _ h p with ⟨e,_⟩|⟨_,s,e⟩
      · exact (ha.2 (e ▸ hj)).elim
      exact ⟨s,((cap _ (child ha)).2.1 s).trans e⟩
    have ne : a ≠ ⟨j,b⟩ := fun e => ha.2 (by rw [e]; exact hj)
    exact (disjoint_left.mp (G.apart _ _ ne) h k).elim
  let B a := range (G.strip a) ∪ range (d (G.target a))
  have separate {a b : Σ v, G.holes v} (ha : a.1 ∈ R) (hb : b.1 ∈ R) (ne : a ≠ b) :
      Disjoint (B a) (B b) := by
    have cross {k l : Σ v, G.holes v} (hk : k.1 ∈ R) (hl : l.1 ∈ R) (n : k ≠ l) :
        Disjoint (range (G.strip k)) (range (d (G.target l))) := by
      apply disjoint_left.mpr
      intro x u v
      obtain ⟨s,e⟩ := tip hk u ((cap _ (child hl)).2.2 v)
      exact disjoint_left.mp (apart _ (child hk) _ (child hl) (G.uniq.ne n)) ⟨_,e⟩ v
    exact disjoint_union_left.mpr
      ⟨disjoint_union_right.mpr ⟨G.apart _ _ ne,cross ha hb ne⟩,
       disjoint_union_right.mpr ⟨(cross hb ha ne.symm).symm,apart _ (child ha) _ (child hb) (G.uniq.ne ne)⟩⟩
  have rim {i} {a : Σ v, G.holes v} {x} (hi : i ∈ R) (ha : a.1 ∈ R) (p : x ∈ G.Patch i) (h : x ∈ B a) :
      i = a.1 ∧ ∃ s, G.strip a (s,0) = x := by
    rcases h with u|u
    · exact (G.contact a i x u p).resolve_right (fun e => hi.2 (e.1.symm ▸ (child ha).1))
    exact (clear hi p ((cap _ (child ha)).2.2 u)).elim
  let A i := G.Patch i ∪ ⋃ a, B ⟨i,a⟩
  have build (i) (hi : i ∈ R) : ∃ g, IsClosedEmbedding g ∧
      (∀ s, g (diskBoundary s) = G.f i (diskBoundary s)) ∧ range g = A i := by
    have plug (a : G.holes i) : ∃ g : StandardDisk → X, IsEmbedding g ∧
        (∀ s, g (diskBoundary s) = G.f i ((G.frame i).hole a (diskBoundary s))) ∧
        (∀ z : StandardDisk, ‖z.val‖ < 1 → g z ∉ G.Patch i) ∧ range g = B ⟨i,a⟩ := by
      let k := (⟨i,a⟩ : Σ v, G.holes v)
      obtain ⟨em,bd,sub⟩ := cap _ (child (a := k) hi)
      have last : range (fun s => G.strip k (s,1)) = range (d (G.target k) ∘ diskBoundary) :=
        (G.finish k).trans (congrArg range (funext fun s => (bd s).symm))
      have out (z : StandardDisk) (hz : ‖z.val‖ < 1) : d (G.target k) z ∉ range (G.strip k) := by
        intro h
        obtain ⟨s,e⟩ := tip hi h (sub (mem_range_self z))
        exact no_edge hz s (em.injective e)
      obtain ⟨g,eg,bg,im⟩ := splice_cap (G.emb k) em.isEmbedding last out
      refine ⟨g,eg.isEmbedding,fun s => (bg s).trans (G.start k s),?_,im⟩
      intro z hz p
      obtain ⟨s,e⟩ := (rim (a := k) hi hi p (im.subset (mem_range_self z))).2
      exact no_edge hz s (eg.injective ((bg s).trans e))
    choose g emb seam clean im using plug
    have sep (a b : G.holes i) (ne : a ≠ b) : Disjoint (range (g a)) (range (g b)) := by
      rw [im,im]
      exact separate hi hi (fun e => ne (eq_of_heq (Sigma.mk.inj e).2))
    obtain ⟨f,ef,keep,range_eq⟩ := (G.frame i).fill (G.cf i) (G.inj i) g emb seam clean sep
    exact ⟨f,ef,fun s => keep ((G.frame i).outside s),by simp only [range_eq,im,A,Patch]⟩
  choose! g em bd im using build
  refine ⟨g,fun i h => ⟨em i h,bd i h,?_⟩,?_⟩
  · rw [im i h]
    rintro x (p|p)
    · exact ⟨i,h.1,.inl p⟩
    obtain ⟨a,q|q⟩ := mem_iUnion.mp p
    · exact ⟨i,h.1,.inr ⟨a,q⟩⟩
    obtain ⟨j,hj,m⟩ := (cap _ (child (a := ⟨i,a⟩) h)).2.2 q
    exact ⟨j,cl hj,m⟩
  intro i hi j hj ne
  rw [im i hi,im j hj]
  apply disjoint_left.mpr
  rintro x (p|p) (q|q)
  · exact disjoint_left.mp (G.pairwise _ _ ne) p q
  · obtain ⟨a,h⟩ := mem_iUnion.mp q
    exact ne (rim hi hj p h).1
  · obtain ⟨a,h⟩ := mem_iUnion.mp p
    exact ne.symm (rim hj hi q h).1
  obtain ⟨a,u⟩ := mem_iUnion.mp p
  obtain ⟨b,v⟩ := mem_iUnion.mp q
  exact disjoint_left.mp (separate (a := ⟨i,a⟩) (b := ⟨j,b⟩) hi hj
    (fun e => ne (congrArg Sigma.fst e))) u v

end SurgeryData
end
end WeakSakuma
end
