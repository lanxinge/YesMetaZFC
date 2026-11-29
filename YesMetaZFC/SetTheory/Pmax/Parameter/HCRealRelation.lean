import YesMetaZFC.SetTheory.Pmax.Parameter.HCRealIndex

/-! # 由实际实数读取任意内部可数关系 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Descriptive
universe u
variable {M : Structure.{u}}

set_predicate Kc_bit_d / kc_bit_m (f g b i j) in M :=
  ⟪∃ p ∈ f, ∃ t ∈ p, ∃ k ∈ t, rd_entry0_sat_l(k,i,f) ∧ rd_entry0_sat_l(k,j,g) ∧
    ∃ q ∈ b, ∃ s ∈ q, ∃ v ∈ s, kpair0_sat_l(q,k,v) ∧ KP.succ0_sat_l(v,k)⟫

theorem kc_bit_delta_l {n} (f g b i j : Term n) : (kc_bit_m f g b i j).IsDelta0 :=
  .existsMem _ (.existsMem _ (.existsMem _ (.conj (rd_entry0_delta_l ..)
    (.conj (rd_entry0_delta_l ..) (.existsMem _ (.existsMem _ (.existsMem _
      (.conj (kpair0_delta_l ..) (KP.succ0_delta_l ..)))))))))

theorem kc_bit_rows_l {f g b i j : M.Domain} :
    Kc_bit_d f g b i j ↔ ∃ k, Rd_entry_d k i f ∧ Rd_entry_d k j g ∧
      ∃ v, M.SuccessorOf v k ∧ Rd_entry_d k v b := by
  constructor
  · rintro ⟨_,_,_,_,k,_,ki,kj,q,qb,s,sq,v,vs,pair,succ⟩
    exact ⟨k,ki,kj,v,succ,q,pair,qb⟩
  · rintro ⟨k,ki,kj,v,succ,q,pair,qb⟩
    obtain ⟨p,pair',pf⟩ := ki
    obtain ⟨t,tp,kt⟩ := (kpair_union_l M pair' k).mpr (.inl rfl)
    obtain ⟨s,sq,vs⟩ := (kpair_union_l M pair v).mpr (.inr rfl)
    exact ⟨p,pf,t,tp,k,kt,⟨p,pair',pf⟩,kj,q,qb,s,sq,v,vs,pair,succ⟩

theorem kc_bit_read_l {I : kpair_convention_l.Interpretation M} {ω f g b U : M.Domain}
    (index : Kc_index_d I ω f g) (real : Fn0_d ω ω b) (read : Bc_edges_d I ω b U) (i j : M.Domain) :
    Kc_bit_d f g b i j ↔ Rd_entry_d i j U := by
  rw [kc_bit_rows_l,read i j]
  constructor
  · rintro ⟨k,ki,kj,v,sv,kv⟩
    obtain ⟨iw,jw,code⟩ := (index.read k i j).mp ⟨ki,kj⟩
    exact ⟨iw,jw,k,(real.bound_l kv).1,v,(real.bound_l kv).2,code,sv,kv⟩
  · rintro ⟨iw,jw,k,_,v,_,code,sv,kv⟩
    obtain ⟨ki,kj⟩ := (index.read k i j).mpr ⟨iw,jw,code⟩
    exact ⟨k,ki,kj,v,sv,kv⟩

/-- 对角线给出载体，非对角线给出带端点检查的实际边。 -/
set_predicate Kc_edge_d / kc_edge_m (f g b i j) in M :=
  ⟪Kc_bit_d(f,g,b,i,i) ∧ Kc_bit_d(f,g,b,j,j) ∧
    ¬ Formula.satisfies_extensionalEq_iff_eq(i,j) ∧ Kc_bit_d(f,g,b,i,j)⟫

theorem kc_edge_delta_l {n} (f g b i j : Term n) : (kc_edge_m f g b i j).IsDelta0 :=
  .conj (kc_bit_delta_l ..) (.conj (kc_bit_delta_l ..)
    (.conj (.neg (.atom _ _ _)) (kc_bit_delta_l ..)))

theorem kc_bit_closed_l {n} (f g b i j : Term n) (hf : f.freeSupport = [])
    (hg : g.freeSupport = []) (hb : b.freeSupport = []) (hi : i.freeSupport = []) (hj : j.freeSupport = []) :
    (kc_bit_m f g b i j).FreeClosed := by
  simp -implicitDefEqProofs [kc_bit_m,rd_entry0_m,kpair0_m,pair0_m,KP.succ0_m,Definitional.Formula.FreeClosed,
    hf,hg,hb,hi,hj]

theorem kc_edge_closed_l {n} (f g b i j : Term n) (hf : f.freeSupport = [])
    (hg : g.freeSupport = []) (hb : b.freeSupport = []) (hi : i.freeSupport = []) (hj : j.freeSupport = []) :
    (kc_edge_m f g b i j).FreeClosed :=
  ⟨kc_bit_closed_l _ _ _ _ _ hf hg hb hi hi,kc_bit_closed_l _ _ _ _ _ hf hg hb hj hj,
    Fin.cases hi (Fin.cases hj (fun i => Fin.elim0 i)),kc_bit_closed_l _ _ _ _ _ hf hg hb hi hj⟩

structure Kc_rel_d (f g b D R : M.Domain) : Prop where
  carrier : ∀ i, M.mem i D ↔ Kc_bit_d f g b i i
  edges : ∀ i j, Rd_entry_d i j R ↔ Kc_edge_d f g b i j

theorem Kc_rel_d.of_wo_l {kp : M.Models KP} {ω f g b D R : M.Domain}
    (index : Kc_index_d (kp_pair_l kp) ω f g) (real : Fn0_d ω ω b)
    (h : Wo_read_d (kp_pair_l kp) ω b D R) :
    M.IsSetRelationOn (kp_pair_l kp) R D ∧ M.MemberSubset D ω ∧ Kc_rel_d f g b D R := by
  obtain ⟨U,_,read,diag,rel,edges⟩ := h
  have bit := kc_bit_read_l index real read
  have carrier i := (diag i).trans (bit i i).symm
  refine ⟨⟨rel,fun i j ij => ⟨((edges i j).mp ij).1,((edges i j).mp ij).2.1⟩⟩,
    fun i hi => ((read i i).mp ((diag i).mp hi)).1,carrier,fun i j => ?_⟩
  exact (edges i j).trans (and_congr (carrier i) (and_congr (carrier j) (and_congr Iff.rfl (bit i j).symm)))

variable (Z : M.Models ZF)
local notation "I" => kp_pair_l (ZF.modelsKP Z)

/-- 任意实数先解为实际关系；良基、外延与根的检查独立于解码。 -/
theorem kc_relation_decode_l {ω f g b : M.Domain} (hw : M.IsOmega ω)
    (index : Kc_index_d I ω f g) (real : Fn0_d ω ω b) :
    ∃ D R, M.IsSetRelationOn I R D ∧ M.MemberSubset D ω ∧ Kc_rel_d f g b D R := by
  obtain ⟨D,R,h⟩ := wo_decode_l Z hw b
  exact ⟨D,R,Kc_rel_d.of_wo_l index real h⟩

/-- 任意实际可数无自环关系由同一语法读回，重用原规范二值编码。 -/
theorem kc_relation_encode_l {ω f g D R : M.Domain} (hw : M.IsOmega ω)
    (index : Kc_index_d I ω f g) (sub : M.MemberSubset D ω) (rel : M.IsSetRelationOn I R D)
    (irrefl : ∀ i, M.mem i D → ¬ Rd_entry_d i i R) :
    ∃ b, Bc_binary_d ω b ∧ Kc_rel_d f g b D R := by
  obtain ⟨b,binary,h⟩ := wo_encode_l Z hw sub rel irrefl
  exact ⟨b,binary,(Kc_rel_d.of_wo_l index binary.1 h).2.2⟩

end YesMetaZFC.SetTheory.Pmax
