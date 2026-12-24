module

public import Intrexagon.GapModel

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Gap
open Minor Placed Set Topology Filter
noncomputable section

theorem limit {a c U V H D R W : ℝ} {ι : Type} {l : Filter ι}
    {x y u v h d t : ι → ℝ}
    (pa : 0 < a) (ph : 0 < H) (pd : 0 < D) (hr : 0 ≤ R)
    (sum : R+W = 1) (side : 0 < (-c)*(W-R))
    (ca : Tendsto x l (𝓝 a)) (cc : Tendsto y l (𝓝 c))
    (cu : Tendsto u l (𝓝 U)) (cv : Tendsto v l (𝓝 V))
    (ch : Tendsto h l (𝓝 H)) (cd : Tendsto d l (𝓝 D))
    (ct : Tendsto t l (𝓝 0)) (ps : ∀ᶠ i in l, 0 < t i) :
    ∃ M k : ℝ, 0 < M ∧ 0 < k ∧ ∀ᶠ i in l, Test
      (model (x i) (y i) (u i) (v i) (h i) (d i) M (k*t i) R W (t i)) := by
  let M := 2*a*(D+H)
  let k := D+2*H*R
  have pk : 0 < k := by unfold k; positivity
  have pm : 0 < M := by unfold M; positivity
  have first : k*a-M*R = a*D*(W-R) := by unfold M k; rw [eq_sub_of_add_eq' sum]; ring
  have last : M*(D*W+H*R)-k*(a*(D+H)) = a*D*(D+H)*(W-R) := by
    unfold M k
    rw [eq_sub_of_add_eq' sum]
    ring
  have sq := mul_self_pos.mpr (left_ne_zero_of_mul side.ne')
  have more {x y : ℝ} (hx : 0 < x) (hy : 0 < (-c)*y) : 0 < (-c)*(x*y) :=
    by rw [mul_left_comm]; exact mul_pos hx hy
  have right {x : ℝ} (p : 0 < x) : 0 < (-c)*((-c)*x) :=
    by rw [← mul_assoc]; exact mul_pos sq p
  let checks (x y u v h d t : ℝ) :=
    0 < (-c)*(-y) ∧ 0 < (-c)*(k*x-M*R-k*R*t) ∧
    0 < (-c)*(M*(-y+t*R)+k*t*(-x+t*R)) ∧
    0 < (-c)*((-y)*(d+h)+t*(W-R)*v) ∧
    0 < (-c)*((M+k*t)*(d*W+h*R)-k*(x*(d+h)-t*(W-R)*u)) ∧
    0 < (-c)*((M+k*t)*((-y)*h+t*W*v)-k*t*(x*v-y*u))
  have good : ∀ᶠ z : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) × ℝ in 𝓝 ((a,c),(U,V),(H,D),0),
      checks z.1.1 z.1.2 z.2.1.1 z.2.1.2 z.2.2.1.1 z.2.2.1.2 z.2.2.2 := by
    unfold checks
    repeat' apply Eventually.and
    all_goals
      refine continuousAt_const.eventually_lt (by fun_prop) ?_
      simp only [mul_zero,zero_mul,sub_zero,add_zero,first,last]
    · exact sq
    · exact more (mul_pos pa pd) side
    · exact more pm sq
    · exact right (add_pos pd ph)
    · exact more (by positivity) side
    exact more pm (right ph)
  refine ⟨M,k,pm,pk,?_⟩
  have lim := (ca.prodMk_nhds cc).prodMk_nhds
    ((cu.prodMk_nhds cv).prodMk_nhds ((ch.prodMk_nhds cd).prodMk_nhds ct))
  filter_upwards [ps,lim.eventually good] with i p ⟨cy,e,g,j,b,l⟩
  have m := mul_pos pk p
  have n := more (mul_pos pk (pow_pos p 2)) side
  exact test_expansion (-c) (expansion _ _ _ _ _ _ _ _ _ _ _)
    (more m cy) (more p e) g n (more m j) (more m cy) n (more p b) l

end
end Tame.Gap

end
