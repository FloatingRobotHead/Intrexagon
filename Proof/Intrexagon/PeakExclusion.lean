module

public import Intrexagon.LevelGeneric
public import Intrexagon.LevelSelection

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Support Placed Set Topology Filter
noncomputable section

variable {J : Camera} {K : Knot} {p b i q x z X u h d y e t : ℝ} {g : ℝ → ℝ}

theorem NoTies.away (r : NoTies J K p t) (f : Faithful J)
    (m : AtPlane J K p b x z) (n : AtPlane J K p q X u)
    (bp : b ∈ pins (signal J K p) t) (qp : q ∈ pins (signal J K p) t)
    (bq : b < q) (qb : q < b+1) : X ≠ x := by
  rintro rfl
  exact r.distinct m n (f.distinct m n bq qb) bp qp

theorem osc_neg (o : Oscillates g t) : Oscillates (-g) t := by
  have neg (S : Set ℝ) (b : Brackets g S) : Brackets (-g) S := by
    simpa [Brackets] using And.intro b.2 b.1
  rcases o with h|h
  · exact Or.inl fun _ k => neg _ (h _ k)
  exact Or.inr fun _ k => neg _ (h _ k)

theorem NoTies.peak_pos (r : NoTies J K p t) (f : Faithful J)
    (db : d < b) (bi : b < i) (ih : i < h) (hp : h < p) (pd : p < d+1)
    (mb : AtPlane J K p b x z) (mh : AtPlane J K p h x y) (md : AtPlane J K p d x e)
    (pb : b ∈ pins (signal J K p) t) (pos : 0 < signal J K p i)
    (osc : Oscillates (signal J K p) b)
    (front : ∀ v ∈ Ioo b h, 0 < J.L (ray K p v)) (ey : e < y) (yz : y < z) :
    Minor.HasCertificate K := by
  obtain ⟨q,⟨iq,qh⟩,zero,pq,plus⟩ :=
    edge_right (t := t) (continuous_signal J K p) ih pos mh.level
  have lt := qh.lt_of_ne fun eq => r.distinct mb mh yz.ne' pb (eq ▸ pq)
  have bq := bi.trans iq
  obtain ⟨X,u,mq⟩ : ∃ X u, AtPlane J K p q X u :=
    ⟨_,_,site zero (front q ⟨bq,lt⟩)⟩
  have ne := r.away f mb mq pb pq bq (by linarith)
  obtain ⟨B,Q,_,_,th,td⟩ := r.unit_frame mb mq mh md pb ne yz.ne' (ey.trans yz).ne'
  exact Peak.inscribed db bq lt hp pd B (Or.inl osc) Q plus th.both.1 td.both.2 yz ey

theorem NoTies.peak (r : NoTies J K p t) (f : Faithful J)
    (db : d < b) (hp : h < p) (pd : p < d+1)
    (mb : AtPlane J K p b x z) (mh : AtPlane J K p h x y) (md : AtPlane J K p d x e)
    (pb : b ∈ pins (signal J K p) t)
    (off : ∃ i ∈ Ioo b h, signal J K p i ≠ 0)
    (front : ∀ v ∈ Ioo b h, 0 < J.L (ray K p v)) (ey : e < y) (yz : y < z)
    (absent : ¬ Minor.HasCertificate K) : ¬ Oscillates (signal J K p) b := by
  intro osc
  obtain ⟨i,⟨bi,ih⟩,nz⟩ := off
  rcases nz.lt_or_gt with n|a
  · have pin : b ∈ pins (signal (opposite J) K p) t := by rwa [opposite_signal,pins_neg]
    apply absent
    exact r.flip.peak_pos f.opposite db bi ih hp pd (flip_mark mb) (flip_mark mh)
      (flip_mark md) pin (by simpa [opposite_signal] using n)
      (by rw [opposite_signal]; exact osc_neg osc) front ey yz
  exact absent (r.peak_pos f db bi ih hp pd mb mh md pb a osc front ey yz)

end
end Tame.Level

end
