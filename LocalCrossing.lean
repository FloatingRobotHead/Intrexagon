module

public import Laminar
public import Collisions

@[expose] public section
namespace WeakSakuma
open Set Topology Function Tower
noncomputable section

structure OneBand (γ : T → StandardDisk) where
  band : T × I → StandardDisk
  emb : IsEmbedding band
  center : range (fun s => band (s,halfLevel)) = range γ
  cap : StandardDisk → StandardDisk
  disk : IsEmbedding cap
  seam : range (fun s => band (s,1)) = range (cap ∘ diskBoundary)
  clean : ∀ z, ‖z.val‖ < 1 → cap z ∉ range band
  open_inside : IsOpen ((range band ∪ range cap) \ range (fun s => band (s,0)))
  inner : ∀ s, diskBoundary s ∉ range band ∪ range cap

variable {X : Type*} [TopologicalSpace X] [T2Space X]

theorem finite_disjoint_neighborhoods {K : Type} [Finite K] (S : K → Set X)
    (co : ∀ k, IsCompact (S k)) (dis : ∀ i j, i ≠ j → Disjoint (S i) (S j)) :
    ∃ W : K → Set X, (∀ k, IsOpen (W k)) ∧ (∀ k, S k ⊆ W k) ∧
      ∀ i j, i ≠ j → Disjoint (W i) (W j) := by
  have aux (i j) : ∃ u v : Set X, IsOpen u ∧ IsOpen v ∧ S i ⊆ u ∧ S j ⊆ v ∧
      (i ≠ j → Disjoint u v) := by
    by_cases e : i = j
    · exact ⟨univ,univ,isOpen_univ,isOpen_univ,subset_univ _,subset_univ _,
        fun h => (h e).elim⟩
    obtain ⟨u,v,a,b,c,d,h⟩ := SeparatedNhds.of_isCompact_isCompact (co i) (co j) (dis i j e)
    exact ⟨u,v,a,b,c,d,fun _ => h⟩
  choose u v h using aux
  refine ⟨fun k => ⋂ j, u k j ∩ v j k,?_,?_,?_⟩
  · exact fun k => isOpen_iInter_of_finite fun j => (h k j).1.inter (h j k).2.1
  · exact fun k _ m => mem_iInter.mpr fun j => ⟨(h k j).2.2.1 m,(h j k).2.2.2.1 m⟩
  exact fun i j e => disjoint_left.mpr fun _ a b => disjoint_left.mp ((h i j).2.2.2.2 e)
    (mem_iInter.mp a j).1 (mem_iInter.mp b i).2

structure LocalCrossing (f : StandardDisk → X) (U : Set X) (γ η : T → StandardDisk) where
  left : OneBand γ
  right : OneBand η
  chart : T × I × I → X
  emb : IsEmbedding chart
  horizontal : ∀ s u, chart (s,u,halfLevel) = f (left.band (s,u))
  vertical : ∀ s v, chart (s,halfLevel,v) = f (right.band (s,v))
  axes : ∀ s u v, 0 < u → u < 1 → 0 < v → v < 1 →
    chart (s,u,v) ∈ range f → u = halfLevel ∨ v = halfLevel
  safe : range chart ⊆ U

namespace LocalCrossing
variable {f : StandardDisk → X} {U : Set X} {γ η : T → StandardDisk}
    (G : LocalCrossing f U γ η)

section
omit [T2Space X]

theorem disjoint (h : Disjoint (range γ) (range η)) :
    Disjoint (range G.left.band) (range G.right.band) := by
  apply disjoint_left.mpr
  rintro _ ⟨⟨s,u⟩,rfl⟩ ⟨⟨t,v⟩,e⟩
  have eq := G.emb.injective ((G.vertical t v).trans
    ((congrArg f e).trans (G.horizontal s u).symm))
  have a : u = halfLevel := congrArg Prod.fst (congrArg Prod.snd eq.symm)
  have b : v = halfLevel := congrArg Prod.snd (congrArg Prod.snd eq)
  subst u v
  rw [← G.left.center,← G.right.center] at h
  exact disjoint_left.mp h (mem_range_self s) ⟨t,e⟩

def side : Bool → T → StandardDisk
  | false => γ
  | true => η

def ann : (b : Bool) → OneBand (side (γ := γ) (η := η) b)
  | false => G.left
  | true => G.right

def box : Bool → T × I × I → X
  | false => G.chart
  | true => G.chart ∘ (Homeomorph.refl T).prodCongr (Homeomorph.prodComm I I)

theorem box_emb (b : Bool) : IsEmbedding (G.box b) := by
  cases b
  · exact G.emb
  exact G.emb.comp ((Homeomorph.refl T).prodCongr (Homeomorph.prodComm I I)).isEmbedding

theorem sub (b : Bool) : range (G.box b) ⊆ range G.chart := by
  rintro _ ⟨x,rfl⟩
  cases b <;> exact ⟨_,rfl⟩

theorem axis (b : Bool) (s : T) (t : I) :
    G.box b (s,t,halfLevel) = f ((G.ann b).band (s,t)) := by
  cases b
  · exact G.horizontal _ _
  exact G.vertical _ _

theorem band_sub (b : Bool) {x : StandardDisk} (h : x ∈ range (G.ann b).band) :
    f x ∈ range G.chart := by
  obtain ⟨⟨s,t⟩,rfl⟩ := h
  exact G.sub b ⟨_,G.axis b s t⟩

theorem axis_test (b : Bool) (s : T) (u v : I) (lo : 0 < u) (hi : u < 1)
    (p : 0 < v) (q : v < 1) (m : G.box b (s,u,v) ∈ range f) :
    u = halfLevel ∨ v = halfLevel := by
  cases b
  · exact G.axes s u v lo hi p q m
  exact (G.axes s v u p q lo hi m).symm

theorem flip (b : Bool) (s : T) (u v : I) :
    G.box b (s,u,v) = G.box (!b) (s,v,u) := by cases b <;> rfl

end

section
variable {K : Type} [Fintype K] {a b : K → T → StandardDisk}
    (g : ∀ i, LocalCrossing f U (a i) (b i))
    (dis : ∀ i, Disjoint (range (a i)) (range (b i)))
    (apart : ∀ i j, i ≠ j → Disjoint (range (g i).chart) (range (g j).chart))

def annuli : Annuli (K × Bool) where
  band k := ((g k.1).ann k.2).band
  emb k := ((g k.1).ann k.2).emb
  separate := by
    rintro ⟨i,r⟩ ⟨j,s⟩ ne
    by_cases e : i = j
    · subst j
      cases r <;> cases s
      · exact (ne rfl).elim
      · exact (g i).disjoint (dis i)
      · exact ((g i).disjoint (dis i)).symm
      exact (ne rfl).elim
    exact disjoint_left.mpr fun _ x y => disjoint_left.mp (apart _ _ e)
      ((g i).band_sub r x) ((g j).band_sub s y)
  cap k := ((g k.1).ann k.2).cap
  disk k := ((g k.1).ann k.2).disk
  seam k := ((g k.1).ann k.2).seam
  clean k := ((g k.1).ann k.2).clean
  open_inside k := ((g k.1).ann k.2).open_inside
  inner k := ((g k.1).ann k.2).inner

end
end LocalCrossing

end
end WeakSakuma
end
