module

public import JointData

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box
open Set Topology Split Lift Model
noncomputable section
variable {K : Knot}

theorem Marked.covered {R : ConeTest K} (h : Marked R) : R.B ⊆ Covered K := by
  rintro _ ⟨_,⟨z,hz,rfl⟩,rfl⟩
  obtain ⟨P,hp,on,_⟩ := h.reg.sparse z hz
  exact covered_iff.mpr ⟨P,hp,carries_of_six (z := z) on⟩

theorem strong_grid (D : ConeTest K) (f : Schedule D.τ) {lo hi : ℝ} {T : ℕ → PairLevel}
    (cases : ∀ l ∈ levelsIn lo hi, ∀ z ∈ (D.vary f l).S, GridCases K D.hw D.hs z.1)
    {s : Finset ℕ} (m : s) (hT : ∀ n : s, T n ∈ levelsIn lo hi)
    (ctrl : GridControl K D.hw D.hs T D.C) :
    ∃ (G : Time → PairLevel) (t : s → Time),
      Continuous G ∧ (∀ u i, G u i ∈ Icc lo hi) ∧
      (∀ n, (t n).val ∈ Ioo (0:ℝ) 1) ∧ (∀ n, G (t n) = T n) ∧
      ∀ C ⊆ D.sweep f G, IsCompact C → IsConnected C →
        (∃ q ∈ C, q.2 ∈ Covered K) →
        ∃ P ∈ Support.planes K, Prod.snd '' C ⊆ InSection K P := by
  obtain ⟨G,cg,lg,visit,grid⟩ := grid_path (fun n : s => T n) hT m
  choose t ht hit using visit
  refine ⟨G,t,cg,lg,ht,hit,?_⟩
  rintro C sub compact connected ⟨q,hq,covered⟩
  let V := Prod.snd '' C
  have cv : IsCompact V := compact.image continuous_snd
  have con : IsConnected V := connected.image _ continuous_snd.continuousOn
  have anchor : ∃ v ∈ V, v ∈ Covered K := ⟨q.2,mem_image_of_mem _ hq,covered⟩
  have lifts (v) (hv : v ∈ V) :
      ∃ a, ∃ z ∈ (D.vary f (G a)).S, vertices K D.w z.1 = v := by
    obtain ⟨y,hy,rfl⟩ := hv
    obtain ⟨_,⟨z,hz,rfl⟩,e⟩ := sub hy
    exact ⟨y.1,z,hz,e⟩
  have casesV : ∀ v ∈ V, ∃ x : FrameBase D.τ, vertices K D.w x = v ∧ GoodRear K D.hw D.hs x ∧
      (¬ CollinearFrame K D.hw D.hs x → v ∈ Covered K) ∧
      (CollinearFrame K D.hw D.hs x → CompletedForward K D.hw D.hs x ∧ AtMostOne K v) := by
    intro v hv
    obtain ⟨a,z,hz,e⟩ := lifts v hv
    obtain ⟨away,line⟩ := cases _ (lg a) z hz
    obtain ⟨n,i,hi⟩ := grid a
    obtain ⟨g,one⟩ := ctrl n i z.1 ((hz.1 i).trans hi)
    refine ⟨z.1,e,g,fun off => e ▸ away off,?_⟩
    intro cf
    have co := line cf
    exact ⟨co,e ▸ one co⟩
  obtain ⟨P,p,inc⟩ := across_grid_frames cv con anchor casesV
  refine ⟨P,p,?_⟩
  intro v hv j
  obtain ⟨a,z,_,rfl⟩ := lifts v hv
  exact ⟨vertices_mem K D.w z.1 j,inc _ hv j⟩

end
end Tame.Ray.Box

end
