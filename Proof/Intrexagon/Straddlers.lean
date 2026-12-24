module

public import Intrexagon.ViewingMode

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Filter Topology Set Placed Support Chord
noncomputable section

def AwayB (J : Camera) (K : Knot) (p : ℝ) (m : Mode) (b d : ℝ) :=
  OffPair J K p b d ∧ match m with
    | .straight => Active (level J K p (proj J K p b).2) b d
    | .plane => OrdinaryFull J K p d b

def StraddleB (J : Camera) (K : Knot) (p : ℝ) (m : Mode) (b d : ℝ) :=
  Backward J K p b d ∨ AwayB J K p m b d

def StraddleF (J : Camera) (K : Knot) (p : ℝ) (m : Mode) (b d : ℝ) :=
  StraddleB J K.back (-p) m (backwards d) (backwards b)

def Forms (J : Camera) (K : Knot) (p t : ℝ) (m : Mode) :=
  CutAlternative J K p t (Across t (StraddleF J K p m)) (Across t (StraddleB J K p m))

variable {J : Camera} {K : Knot} {p a b t : ℝ} {C : Set ℝ} {m : Mode}

theorem Across.mono {R S : ℝ → ℝ → Prop} (h : Across t R) (e : ∀ i j, R i j → S i j) :
    Across t S := by
  intro a k b l
  obtain ⟨i,mi,j,mj,r⟩ := h a k b l
  exact ⟨i,mi,j,mj,e i j r⟩

theorem AwayB.half (o : AwayB J K p m a b) (u : UseLevel J K p m) : HalfB J K p a b := by
  cases m with
  | straight =>
    obtain ⟨l,f⟩ := u rfl
    exact o.1.half l f rfl o.2
  | plane => exact ordinary_half o

theorem Regular.no_B (r : Regular J K p t m) (absent : ¬ Minor.HasCertificate K)
    (low : LowerFrom J K p t (𝓝[<] t)) : ¬ Across t (StraddleB J K p m) := by
  intro hit
  rcases Across.split hit with middle|other
  · exact r.v.no_backward absent low middle
  exact r.v.no_half_backward r.avoid_self absent low (other.mono fun _ _ h => h.half r.multi)

theorem Regular.no_F (r : Regular J K p t m) (absent : ¬ Minor.HasCertificate K)
    (low : LowerFrom J K p t (𝓝[>] t)) : ¬ Across t (StraddleF J K p m) :=
  fun hit => r.back.no_B (fun h => absent h.back) (low.back r.v) hit.reverse

theorem Regular.alternatives (r : Regular J K p t m) (absent : ¬ Minor.HasCertificate K) :
    Configured J K p t ∨ Forms J K p t m :=
  r.v.alternatives absent (r.no_B absent) (r.no_F absent)

def CutCases : Prop :=
  ∀ (J : Camera) (K : Knot) (t : ℝ) (C : Set ℝ) (m : Mode),
    Setting J K t C m → ¬ Minor.HasCertificate K →
    ∀ᶠ q : C in residual C, Regular J K q t m → Forms J K q t m → View.BoxAt K t

theorem CutCases.derive (u : CutCases) (s : Setting J K t C m)
    (absent : ¬ Minor.HasCertificate K) (no : ¬ View.BoxAt K t) :
    (∃ L : View.Form, View.Separates K t L) ∧ ∃ p ∈ C, View.Returns K t p := by
  have all : ∀ᶠ q : C in residual C, Chosen J K q t → Configured J K q t := by
    filter_upwards [s.select,u _ _ _ _ _ s absent] with q sel force v
    exact ((sel v).alternatives absent).resolve_right (fun f => no (force (sel v) f))
  obtain ⟨q,qc,v,h⟩ := s.1.obtain_generic (P := fun p => Configured J K p t) all
  obtain ⟨sep,ret⟩ := h.finish v absent
  exact ⟨sep,q,qc,ret⟩

theorem CutCases.signed_line (u : CutCases) : View.SignedLineReturns := by
  intro K t absent fail I w l
  obtain ⟨J,C,inc,v,h⟩ := interval_family w l
  obtain ⟨s,p,pc,g⟩ := u.derive (J := J) (C := C) (m := .straight) ⟨v,h⟩ absent fail
  exact ⟨s,p,inc pc,g⟩

theorem CutCases.signed_plane (u : CutCases) : View.SignedPlaneReturns := by
  intro K t absent fail I w pl C views
  obtain ⟨J,v⟩ := planar_family w pl views
  have vs : View.ViewSet K (Ioo t (t+1)) C :=
    ⟨views.cp,views.filled,v.time,views.off⟩
  exact u.derive (J := J) (m := .plane) ⟨v,vs⟩ absent fail

theorem CutCases.line (u : CutCases) : View.LineReturns :=
  fun K t no => u.signed_line K t (fun h => no h.inscribed)

theorem CutCases.plane (u : CutCases) : View.PlaneReturns :=
  fun K t no => u.signed_plane K t (fun h => no h.inscribed)

end
end Tame.Level

end
