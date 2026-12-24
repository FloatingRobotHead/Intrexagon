module

public import Intrexagon.SightPlane

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Graph
open Set Filter Topology Placed Chord Support Level
noncomputable section

variable {J : Camera} {K : Knot} {p h e x q : ℝ} {H : Set Pt} {A B t y : Pt}
  {φ : Pt →L[ℝ] ℝ} {Y : Type} [MetricSpace Y] {ξ : Y → ℝ} {r : Y}

def ThreeOn (J : Camera) (K : Knot) (p : ℝ) (I : Set ℝ) :=
  ∀ {h e x : ℝ}, x ∈ I → Bond J K p e h → Bond J K p x e → ordinate J K p e ≠ 0 →
    ∀ {H : Set Pt}, Convex ℝ H → (interior H).Nonempty →
    (∀ᶠ i in 𝓝 h, proj J K p i ∈ H) →
    (∀ᶠ i in 𝓝[I] x, proj J K p i ∈ H) →
    (∀ᶠ i in 𝓝[>] e, proj J K p i ∉ interior H) → False

theorem same_viewer_empty (l : EscapesLines (K.curve ∘ ξ)) (p : ℝ)
    (m : K.curve (ξ r) = K.curve p) : {i | K.curve (ξ i) = K.curve p} ∉ 𝓝 r := by
  intro sub
  apply l.not_axis r 0
  filter_upwards [sub] with q h
  change K.curve (ξ q) = K.curve p at h
  simp [Ray.axisLine,h,m]

structure FrameHit (J : Camera) (K : Knot) (p : ℝ) (H : Set Pt) (w : ThreeTimes) : Prop where
  first : front J K p w.1
  mid : front J K p w.2.1
  last : front J K p w.2.2
  in₁ : proj J K p w.1 ∈ H
  in₂ : proj J K p w.2.2 ∈ H
  ord : (proj J K p w.1).2 ≠ 0
  ord' : (proj J K p w.2.1).2 ≠ 0

def Beam (K : Knot) (ξ : Y → ℝ) (X : Set ℝ) (i : Y) (w : ThreeTimes) :=
  OnBeam K (ξ i) w ∧ w.2.2 ∈ X

def Repeated (K : Knot) (ξ : Y → ℝ) (X : Set ℝ) (i : Y) (w : ThreeTimes) :=
  Beam K ξ X i w ∧ Generic.Retest (Beam K ξ X) i

theorem collapses {X : Set ℝ} {w₀ : ThreeTimes} (c : Continuous ξ)
    (avoid : Constrained J (K.curve ∘ ξ))
    (cv : Convex ℝ H) (n : (interior H).Nonempty) (yes : Repeated K ξ X r w₀)
    (zone : ∀ᶠ z in 𝓝 w₀, z.2.2 ∈ X → FrameHit J K p H z ∧
      proj J K p z.2.1 ∉ interior H) :
    proj J K p w₀.1 = proj J K p w₀.2.2 := by
  by_contra diff
  obtain ⟨b,out⟩ := zone.self_of_nhds yes.1.2
  obtain ⟨φ,s⟩ := supports_at cv n out
  have lock := s.lock cv n b.in₁ b.in₂ (yes.1.1.between b.first b.last b.mid) diff
  have lift := ((b.first.near tendsto_const_nhds (continuous_fst.tendsto w₀)).2.2.prodMk_nhds
    (b.last.near tendsto_const_nhds ((continuous_snd.comp continuous_snd).tendsto w₀)).2.2).eventually lock
  refine fixed_beams (p := p) c avoid yes.2 yes.1 (inter_mem zone lift) s n b.ord' ?_
  intro j x m a
  obtain ⟨h,o⟩ := m.1 a.2
  exact ⟨a.1,h.first,h.last,m.2 h.in₁ h.in₂ _ (a.1.between h.first h.last h.mid) o⟩

def Obstructed (J : Camera) (K : Knot) (p : ℝ) (H : Set Pt) (w : ThreeTimes) :=
  FrameHit J K p H w ∧ alt J K p w.2.1 < alt J K p w.1 ∧
    proj J K p w.2.1 ∉ interior H

theorem three_on_of (X : Set ℝ) (c : Continuous ξ) (f : Faithful J)
    (l : EscapesLines (K.curve ∘ ξ)) (avoid : Constrained J (K.curve ∘ ξ))
    (moving : ∀ᶠ r in residual Y, ∀ {H : Set Pt} {i : Y} {w : ThreeTimes},
      Convex ℝ H → (interior H).Nonempty → Generic.Retest (Repeated K ξ X) i →
      Repeated K ξ X i w → K.curve (ξ i) ≠ K.curve (ξ r) →
      (∀ᶠ z in 𝓝 w, z.2.2 ∈ X → Obstructed J K (ξ r) H z) → False) :
    ∀ᶠ r in residual Y, ThreeOn J K (ξ r) X := by
  let R := Repeated K ξ X
  let θ (u : ThreeTimes) := u.2.1
  filter_upwards [moving,Generic.retest (Beam K ξ X),
    Generic.raise R (v := θ) (continuous_fst.comp continuous_snd)]
    with r outside reg ret h e x mx a b ord H cv n high low right
  let w : ThreeTimes := (h,e,x)
  let P := proj J K (ξ r)
  have yes : R r w := ⟨⟨build_beam f a b,mx⟩,reg⟩
  have ch := a.high.near tendsto_const_nhds (continuous_fst.tendsto w)
  have ce := a.low.near tendsto_const_nhds ((continuous_fst.comp continuous_snd).tendsto w)
  have cx := b.low.near tendsto_const_nhds ((continuous_snd.comp continuous_snd).tendsto w)
  have oh : (P h).2 ≠ 0 := by unfold P; rw [← a.same]; exact ord
  have zone : ∀ᶠ u in 𝓝 w, u.2.2 ∈ X → FrameHit J K (ξ r) H u ∧ alt J K (ξ r) u.2.1 < alt J K (ξ r) u.1 ∧
      (e < θ u → P u.2.1 ∉ interior H) := by
    have ry : ∀ᶠ k in 𝓝 e, k ∈ Ioi e → P k ∉ interior H :=
      eventually_nhdsWithin_iff.mp right
    filter_upwards [ch.1,ce.1,cx.1,(continuous_fst.tendsto w).eventually high,
        ((continuous_snd.comp continuous_snd).tendsto w).eventually (eventually_nhdsWithin_iff.mp low),
        ch.2.2.snd_nhds.eventually_ne oh,ce.2.2.snd_nhds.eventually_ne ord,
        ce.2.1.eventually_lt ch.2.1 a.lt,
        ((continuous_fst.comp continuous_snd).tendsto w).eventually ry]
      with u p₁ p₂ p₃ m₁ m₂ u₁ u₂ az o using fun z => ⟨⟨p₁,p₂,p₃,m₁,m₂ z,u₁,u₂⟩,az,o⟩
  obtain ⟨V,sub,op,hit⟩ := mem_nhds_iff.mp zone
  rcases ret w yes V (op.mem_nhds hit) with rt|mv
  · have out : P e ∉ interior H := by
      intro bad
      have good := (a.low.near tendsto_const_nhds tendsto_id).2.2.eventually
        (isOpen_interior.mem_nhds bad)
      obtain ⟨k,m,hk⟩ := (right.and (good.filter_mono nhdsWithin_le_nhds)).exists
      exact m hk
    obtain ⟨φ,s⟩ := supports_at cv n out
    refine fixed_beams (p := ξ r) c avoid rt ⟨yes,rfl⟩ (op.mem_nhds hit) s n ord ?_
    rintro i u hu ⟨k,eq⟩
    have z := (sub hu k.1.2).1
    refine ⟨k.1.1,z.first,z.last,s.both z.in₁ z.in₂ (k.1.1.between z.first z.last z.mid) ?_⟩
    change u.2.1 = e at eq
    rw [eq]
  have cp := K.continuous.comp c
  obtain ⟨i,ne,rt,u',mu,on,lt⟩ := mv {i | K.curve (ξ i) = K.curve (ξ r)}
    (isClosed_eq cp continuous_const) (same_viewer_empty l _ rfl)
    (fun _ m => same_viewer_empty l _ m)
  apply outside cv n rt on ne
  have gt := ((continuous_fst.comp continuous_snd).tendsto u').eventually (lt_mem_nhds lt)
  filter_upwards [op.mem_nhds mu,gt] with z m h using fun z' =>
    ⟨(sub m z').1,(sub m z').2.1,(sub m z').2.2 h⟩

theorem three_on (X : Set ℝ) (c : Continuous ξ) (f : Faithful J) (l : EscapesLines (K.curve ∘ ξ))
    (flat : ∀ i j, J.Y (K.curve (ξ i) - K.curve (ξ j)) = 0) :
    ∀ᶠ r in residual Y, ThreeOn J K (ξ r) X := by
  have avoid := constrained_flat f l flat
  apply three_on_of X c f l avoid
  refine Eventually.of_forall fun r H i w cv n _ yes ne zone => ?_
  have b := (zone.self_of_nhds yes.1.2).1
  apply yes.1.1.distinct f b.first b.last b.ord (flat i r) ne
  apply collapses (p := ξ r) c avoid cv n yes
  filter_upwards [zone] with z h m using ⟨(h m).1,(h m).2.2⟩

def ThreeHeights (J : Camera) (K : Knot) (p : ℝ) :=
  ∀ L R : ℚ, ThreeOn J K p (Icc L R)

theorem three_heights (c : Continuous ξ) (f : Faithful J) (l : EscapesLines (K.curve ∘ ξ))
    (flat : ∀ i j, J.Y (K.curve (ξ i) - K.curve (ξ j)) = 0) :
    ∀ᶠ r in residual Y, ThreeHeights J K (ξ r) :=
  eventually_countable_forall.mpr fun _ => eventually_countable_forall.mpr fun _ =>
    three_on _ c f l flat

end
end Tame.Graph

end
