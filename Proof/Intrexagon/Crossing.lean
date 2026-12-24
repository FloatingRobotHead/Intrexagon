module

public import Intrexagon.Keep

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Support
open Placed Horizontal Filter Topology Set
noncomputable section

variable {K : Knot} {J : Camera} {I : Set ℝ} {i j k l p x : ℝ}

theorem Ordered.windows (o : Ordered i j k l p) (hp : I ∈ 𝓝 p) :
    ∃ A ∈ 𝓝 i, ∃ B ∈ 𝓝 j, ∃ E ∈ 𝓝 k, ∃ D ∈ 𝓝 l, ∃ U ∈ 𝓝 p, U ⊆ I ∧ Cyclic A B E D U := by
  obtain ⟨a,ia,aj⟩ := exists_between o.ij
  obtain ⟨b,jb,bk⟩ := exists_between o.jk
  obtain ⟨c,kc,cl⟩ := exists_between o.kl
  obtain ⟨d,ld,dp⟩ := exists_between o.lp
  obtain ⟨m,pm,mi⟩ := exists_between o.pi
  refine ⟨Ioo (m-1) a,Ioo_mem_nhds (by linarith only [mi]) ia,
    Ioo a b,Ioo_mem_nhds aj jb,Ioo b c,Ioo_mem_nhds bk kc,Ioo c d,Ioo_mem_nhds cl ld,
    Ioo d m ∩ I,inter_mem (Ioo_mem_nhds dp pm) hp,inter_subset_right,?_⟩
  rintro u ⟨mu,ua⟩ v ⟨av,vb⟩ w ⟨bw,wc⟩ z ⟨cz,zd⟩ q ⟨⟨dq,qm⟩,_⟩
  exact ⟨ua.trans av,vb.trans bw,wc.trans cz,zd.trans dq,
    qm.trans (by linarith only [mu])⟩

theorem Ready.first (h : Ready J K I p) (z : Linked J K i j k l p)
    (jx : j < x) (xk : x < k) (pos : 0 < signal J K p x)
    (av : Available₁ (signal J K p) i j k l) : Minor.HasCertificate K := by
  obtain ⟨A,a,B,b,E,c,D,d,U,u,sub,ord⟩ := z.toOrdered.windows
    h.room
  obtain ⟨J',eq,ok⟩ := h.arrange z a (inter_mem b (Iio_mem_nhds jx))
    (inter_mem c (Ioi_mem_nhds xk)) d u sub
  refine ok.first ?_ ?_ (by rwa [eq]) ?_
  · exact fun w aw y by' r er s ds q uq => ord w aw.2 y by'.2.1 r er.2.1 s ds.2 q uq
  · exact fun _ by' _ er => ⟨by'.2.2,er.2.2⟩
  · intro w aw y by' r er s ds
    rw [eq]
    exact ⟨av.1.imp ds.1.2.1 by'.1.2.2,av.2.imp aw.1.2.1 er.1.2.2⟩

theorem Ready.second (h : Ready J K I p) (z : Linked J K i j k l p)
    (ix : i < x) (xj : x < j) (pos : 0 < signal J K p x)
    (av : Available₂ (signal J K p) i j k l) : Minor.HasCertificate K := by
  obtain ⟨A,a,B,b,E,c,D,d,U,u,sub,ord⟩ := z.toOrdered.windows
    h.room
  obtain ⟨J',eq,ok⟩ := h.arrange z (inter_mem a (Iio_mem_nhds ix))
    (inter_mem b (Ioi_mem_nhds xj)) c d u sub
  refine ok.second ?_ ?_ (by rwa [eq]) ?_
  · exact fun w aw y by' r er s ds q uq => ord w aw.2.1 y by'.2.1 r er.2 s ds.2 q uq
  · exact fun _ aw _ by' => ⟨aw.2.2,by'.2.2⟩
  · intro w aw y by' r er s ds
    rw [eq]
    exact av.imp (fun q => ⟨ds.1.2.1 q.1,q.2.imp aw.1.2.1 er.1.2.2⟩)
      (fun q => ⟨by'.1.2.2 q.1,q.2.imp aw.1.2.2 er.1.2.1⟩)

def Tests (J : Camera) (K : Knot) (p : ℝ) :=
  ∀ i j k l x : ℝ, Linked J K i j k l p → 0 < signal J K p x →
    ((j < x ∧ x < k ∧ Available₁ (signal J K p) i j k l) ∨
     (i < x ∧ x < j ∧ Available₂ (signal J K p) i j k l)) → Minor.HasCertificate K

end
end Tame.Support

end
