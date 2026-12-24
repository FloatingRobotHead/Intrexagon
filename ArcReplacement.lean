module

public import ArcContacts
public import ArcLift
public import ArcRealize

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Arc
open Set Filter Topology
noncomputable section

def Across (w r s t u v : ℝ) : Prop :=
  (w < r ∧ r < s ∧ s < t ∧ t < u ∧ u < v ∧ v < w+1) ∨
  (v < u ∧ u < t ∧ t < s ∧ s < r ∧ r < w ∧ w < v+1)

theorem Across.between {w r s t u v : ℝ} (h : Across w r s t u v) :
    t ∈ uIcc w u ∧ s ∈ uIcc w u ∧ uIoo r s ⊆ uIcc w u ∧
    ∀ z ∈ uIoo r s, Across w z s t u v := by
  rcases h with ⟨wr,rs,st,tu,uv,vw⟩ | ⟨vu,ut,ts,sr,rw,wv⟩
  · have ws := wr.trans rs
    have su := st.trans tu
    rw [uIoo_of_lt rs,uIcc_of_le (ws.trans su).le]
    exact ⟨⟨(ws.trans st).le,tu.le⟩,⟨ws.le,su.le⟩,
      fun i hi => ⟨(wr.trans hi.1).le,(hi.2.trans (st.trans tu)).le⟩,
      fun z hz => Or.inl ⟨wr.trans hz.1,hz.2,st,tu,uv,vw⟩⟩
  · have us := ut.trans ts
    have sw := sr.trans rw
    rw [uIoo_comm r s,uIoo_of_lt sr,uIcc_of_ge (us.trans sw).le]
    exact ⟨⟨ut.le,(ts.trans sw).le⟩,⟨us.le,sw.le⟩,
      fun i hi => ⟨((ut.trans ts).trans hi.1).le,(hi.2.trans rw).le⟩,
      fun z hz => Or.inr ⟨vu,ut,ts,hz.1,hz.2.trans rw,wv⟩⟩

def coord (K : Knot) (L : Space →ₗ[ℝ] ℝ) (u t : ℝ) : ℝ :=
  L (K.curve t - K.curve u)

theorem coord_continuous (K : Knot) (L : Space →ₗ[ℝ] ℝ) (u : ℝ) :
    Continuous (coord K L u) :=
  L.continuous_of_finiteDimensional.comp (K.continuous.sub continuous_const)

structure Ends (K : Knot) (H : Space →ₗ[ℝ] ℝ) (d w u v : ℝ) : Prop where
  planar : ∀ i ∈ uIcc w u, H (K.curve i) = d
  planeV : H (K.curve v) = d
  posW : ∃ᶠ i in 𝓝 w, d < H (K.curve i)
  posU : ∃ᶠ i in 𝓝 u, d < H (K.curve i)
  negV : ∃ᶠ i in 𝓝 v, H (K.curve i) < d

theorem replacement {K : Knot} {H X F : Space →ₗ[ℝ] ℝ} {d w u v r s t m : ℝ}
    (ends : Ends K H d w u v) (ord : Across w r s t u v)
    (fv : coord K F u v = 1) (xv : coord K X u v = 0)
    (pr : 0 < coord K X u r) (ns : coord K X u s < 0)
    (pt : 0 < coord K X u t) (hm : m < 1)
    (ct : coord K F u t = m) (cs : coord K F u s = m)
    (contact : ∀ z ∈ uIcc r s, coord K X u z = 0 → 0 < coord K F u z ∧ coord K F u z < m) :
    Minor.HasCertificate K := by
  let x := coord K X u
  let f := coord K F u
  obtain ⟨ht,hs,sub,order⟩ := ord.between
  obtain ⟨z,hz,β,pb,b1,cx,hy,ym,sz,ap⟩ := contacts_unordered x f
    (coord_continuous K X u) (coord_continuous K F u) pr ns contact (f w) (x w)
  have hu := ends.planar u right_mem_uIcc
  have hw := ends.planar w left_mem_uIcc
  have hn : H ≠ 0 := by
    intro zero
    obtain ⟨i,hi⟩ := ends.posU.exists
    rw [zero,LinearMap.zero_apply] at hu hi
    exact hi.ne hu.symm
  have hv : H (K.curve v - K.curve u) = 0 := by rw [map_sub,ends.planeV,hu,sub_self]
  have ht' : H (K.curve t - K.curve u) = 0 := by rw [map_sub,ends.planar t ht,hu,sub_self]
  obtain ⟨n,hn',xn,fn,sep⟩ := axes (X := X) (F := F) hn hv ht' xv pt fv
  obtain ⟨a,b,pa,nb,z',hz',hex⟩ := lifted (f := K.curve) (J := uIoo r s)
    K.continuous hz sep hu (ends.planar t ht) (ends.planar s hs)
    (ends.planar z (sub hz)) hw ends.planeV hn' fn xn fv xv pt ns ct cs sz
    hy ym hm pb b1 rfl cx ap
  exact realize (w := w) (z := z') (s := s) (t := t) (u := u) (v := v)
    (order z' hz') H d n hn' hw (ends.planar z' (sub hz')) (ends.planar s hs)
    (ends.planar t ht) hu ends.planeV ends.posW ends.posU ends.negV pa nb hex

end
end Tame.Arc

end
