module

public import Intrexagon.RemotePartner

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level.Pan
open Support Filter Topology Set Placed Horizontal
noncomputable section

def cam (J : Camera) (z s : ℝ) : Camera := ⟨J.L,J.X + (s*z) • J.L,J.Y⟩
def den (r y : ℝ) := 1 - r*y
def alt (r y : ℝ) := y / den r y
def project (z s r y X : ℝ) := (X+s*(z-y))/den r y

variable {J : Camera} {K : Knot} {p v i z s r y X : ℝ}

theorem unchanged (g : signal J K p v = 0) (z s : ℝ) :
    signal (cam J z s) K v = signal J K p := by
  funext u
  change J.Y (ray K v u) = J.Y (ray K p u)
  rw [change_origin K p,map_sub,show J.Y (ray K p v) = 0 from g,sub_zero]

theorem adjust (g : signal J K p v = 0) (hs : J.X (ray K p v) = s*(1-z*r))
    (hr : J.L (ray K p v) = r) (m : AtPlane J K p i X y) (live : 0 < den r y) :
    AtPlane (cam J z s) K v i (project z s r y X) (alt r y) := by
  refine ⟨div_pos m.height live,?_,?_,by rw [unchanged g]; exact m.level⟩
  · change y / den r y * J.L (ray K v i) = 1
    rw [change_origin K p,map_sub,hr,div_mul_eq_mul_div,div_eq_iff live.ne']
    unfold den
    linarith only [m.denom]
  · simp only [alt,project,cam,add_apply,
      smul_apply,smul_eq_mul]
    rw [change_origin K p,map_sub,map_sub,hs,hr,div_mul_eq_mul_div]
    congr 1
    linear_combination m.horiz + s*z*m.denom

theorem centered (g : signal J K p v = 0) (hs : J.X (ray K p v) = s*(1-z*r))
    (hr : J.L (ray K p v) = r) (m : AtPlane J K p i 0 z) (live : 0 < den r z) :
    AtPlane (cam J z s) K v i 0 (alt r z) := by
  simpa only [project,sub_self,mul_zero,add_zero,zero_div] using adjust g hs hr m live

theorem higher (g : signal J K p v = 0) (hs : J.X (ray K p v) = s*(1-z*r))
    (hr : J.L (ray K p v) = r) (m : AtPlane J K p i X y) (live : 0 < den r y)
    (eq : X = s*(y-z)) : AtPlane (cam J z s) K v i 0 (alt r y) := by
  have e : project z s r y X = 0 := by unfold project; rw [eq]; ring
  rw [← e]
  exact adjust g hs hr m live

variable {w a b : ℕ → ℝ}

theorem limits (cr : Tendsto a atTop (𝓝 0)) (cy : Tendsto b atTop (𝓝 y)) :
    (∀ᶠ n in atTop, 0 < den (a n) (b n)) ∧
    Tendsto (fun n => alt (a n) (b n)) atTop (𝓝 y) := by
  have h : Tendsto (fun n => den (a n) (b n)) atTop (𝓝 1) := by
    simpa only [den,zero_mul,sub_zero] using (cr.mul cy).const_sub 1
  exact ⟨h.eventually (lt_mem_nhds one_pos),
    by simpa only [div_one,alt,Pi.div_def] using cy.div h one_ne_zero⟩

theorem lim_project (z y X : ℝ) (cs : Tendsto w atTop (𝓝 0))
    (cr : Tendsto a atTop (𝓝 0)) :
    Tendsto (fun n => project z (w n) (a n) y X) atTop (𝓝 X) := by
  have h : Tendsto (fun n => den (a n) y) atTop (𝓝 1) := by
    simpa only [den,zero_mul,sub_zero] using (cr.mul_const y).const_sub 1
  simpa only [zero_mul,add_zero,div_one,project,Pi.div_def] using
    ((cs.mul_const (z-y)).const_add X).div h one_ne_zero

theorem slopes (m : Small w) (cy : Tendsto b atTop (𝓝 y)) (h : z < y) :
    ∃ u : ℕ → ℝ, Small u ∧ ∀ᶠ n in atTop, w n = u n*(b n-z) := by
  have pos : 0 < (y-z)/2 := half_pos (sub_pos.mpr h)
  have lt : (y-z)/2 < y-z := half_lt_self (sub_pos.mpr h)
  let d n := max ((y-z)/2) (b n-z)
  have pd n : 0 < d n := pos.trans_le (le_max_left _ _)
  have cd : Tendsto d atTop (𝓝 (y-z)) := by
    simpa only [max_eq_right lt.le] using
      (tendsto_const_nhds (x := (y-z)/2)).max (cy.sub_const z)
  refine ⟨fun n => w n / d n,⟨?_,fun n => div_pos (m.2 n) (pd n)⟩,?_⟩
  · simpa only [zero_div,Pi.div_def] using m.1.div cd (sub_pos.mpr h).ne'
  filter_upwards [(cy.sub_const z).eventually (lt_mem_nhds lt)] with n hn
  dsimp only [d]
  rw [max_eq_right (le_of_lt hn),div_mul_cancel₀ _ (pos.trans hn).ne']

theorem viewers (plus : Plus (J.X ∘ ray K p) p)
    (flat : ∀ᶠ i in 𝓝 p, signal J K p i = 0) (z : ℝ) (m : Small w) :
    ∃ u : ℕ → ℝ, Tendsto u atTop (𝓝 p) ∧
      Tendsto (fun n => J.L (ray K p (u n))) atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, signal J K p (u n) = 0 ∧
        J.X (ray K p (u n)) = w n * (1-z*J.L (ray K p (u n))) := by
  let d i := 1-z*J.L (ray K p i)
  let slope i := J.X (ray K p i) / max (1/2) (d i)
  have cp : Continuous (ray K p) := K.continuous.sub continuous_const
  have cd : Continuous d := continuous_const.sub (continuous_const.mul (J.L.continuous.comp cp))
  have pos (i) : 0 < max (1/2) (d i) := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have cs : Continuous slope :=
    (J.X.continuous.comp cp).div (continuous_const.max cd) (fun i => (pos i).ne')
  have pp : Plus slope p := plus.mono fun i h => div_pos h (pos i)
  have zero : slope p = 0 := by simp [slope,ray]
  obtain ⟨u,cu,e⟩ := (pp.can one_pos).approach zero cs m.1 m.2
  have cl : Tendsto (fun n => J.L (ray K p (u n))) atTop (𝓝 0) := by
    have c := ((J.L.continuous.comp cp).tendsto p).comp cu
    simpa only [Function.comp_def,ray,sub_self,map_zero] using c
  have wide : 1/2 < d p := by norm_num [d,ray]
  refine ⟨u,cu,cl,?_⟩
  filter_upwards [e,cu.eventually flat,cu.eventually ((cd.tendsto p).eventually (lt_mem_nhds wide))]
    with n hn hn' hd
  refine ⟨hn',?_⟩
  unfold slope at hn
  have pd := pos (u n)
  rw [max_eq_right hd.le] at hn pd
  rw [mul_one] at hn
  exact (div_eq_iff pd.ne').mp hn

end
end Tame.Level.Pan

end
