import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFirstNameAtoms
import YesMetaZFC.Model.SetTheory.Internal.BoundedUpdate
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicatePureQuery

/-! # 极限理论的固定查询列 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X c e R j d f i a b t h p u B T N ρ K : M.Domain}
variable {z v q n : M.Domain}

variable (e : Extensional M) in
private set_predicate Rth_union_key_d / rth_union_key_m (i u v:5) in M using e :=
  ⟪Se_quad_d(u,v[0],v[1],v[2],v[3]) ∧ kpair0_sat_l(v[0],v[2],v[4]) ∧
    ∃ z ∈ v[3], rd_entry0_sat_l(z,i,v[4])⟫

private theoremₛ rth_union_key_delta_l {d} (i u : Term d) (v : Fin 5 → Term d) :
    (rth_union_key_m i u v).IsDelta0 :=
  .conj (se_quad_delta_l ..) (.conj (kpair0_delta_l ..) (.existsMem _ (rd_entry0_delta_l ..)))

def Rth_union_query_d (X i u : M.Domain) : Prop :=
  ∃ v : Fin 5 → M.Domain, (∀ j, M.mem (v j) X) ∧ Rth_union_key_d i u v

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

/-- 固定程序只看默认参数 u 和输入 i，询问已知整表中是否有编号为 i 的条目。
程序本身不读取解释谓词。 -/
theoremₛ rth_union_query_l (hw : M.IsOmega ω) (tr : M.TransitiveSet X) (cl : Rd_closed_d X)
    (wx : M.MemberSubset ω X) (hs : Spred_d I c X B R) :
    ∃ t, M.mem t X ∧ Rth_query_d k ω c X t (Rth_union_query_d X) := by
  let N := smdl_structure_l I (R := R) hs.1.2.1
  let slot (i : Fin 5) : Term 7 := .bound ⟨i.val,by omega⟩
  let φ := rth_union_key_m (.bound 5) (.bound 6) slot
  have hd : φ.IsDelta0 := rth_union_key_delta_l ..
  have hc : φ.FreeClosed := by balance [rth_union_key_m_freeClosed, Eq.refl]
  refine rth_query_l Z hw tr cl wx hs (φ := rt_exists_m 5 (pr_base_m φ))
    ((Pr_sigma1_d.bounded (.pure hd)).rt_exists_l (n := 5))
    ((rt_exists_closed_l _).mpr (pr_base_closed_l _ hc)) ?_
  intro ρ
  have read (v : Fin 5 → N.Domain) :
      Formula.satisfies (rt_push_d ρ 5 v) (pr_base_m φ) ↔
      Rth_union_key_d (ρ.bound 0).val (ρ.bound 1).val (fun i => (v i).val) := by
    have eq i : (slot i).eval (rt_push_d ρ 5 v) = v i := rt_push_new_l ρ v i
    rw [pr_base_sat_l I k hs tr _ _ hd]
    exact readₛ rth_union_key_sat_l Z.1 ..
  rw [rt_exists_sat_l]
  exact ⟨fun ⟨v,h⟩ => ⟨_,fun j => (v j).property,(read v).mp h⟩,
    fun ⟨v,h,p⟩ => ⟨fun j => ⟨v j,h j⟩,(read _).mpr p⟩⟩

theoremₛ rth_union_key_l (tr : M.TransitiveSet X) (ax : M.mem a X)
    (bx : M.mem b X) (qx : M.mem q X) (tx : M.mem T X)
    (tag : Rd_quad_d u a b q T) (pair : KPair_d M a p f) :
    Rth_union_query_d X i u ↔ q = p ∧ ∃ z, M.mem z T ∧ Rd_entry_d z i f := by
  constructor
  · rintro ⟨v,_,code,key,hit⟩
    obtain ⟨rfl,rfl,rfl,rfl⟩ := (se_quad_l.mp code).unique_l tag
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M key pair
    exact ⟨rfl,hit⟩
  rintro ⟨rfl,hit⟩
  let v : Fin 5 → {i // M.mem i X} := fun j =>
    [⟨a,ax⟩,⟨b,bx⟩,⟨q,qx⟩,⟨T,tx⟩,⟨f,(pair.mem_l M tr ax).2⟩].get j
  exact ⟨_,fun j => (v j).property,se_quad_l.mpr tag,pair,hit⟩

end YesMetaZFC.SetTheory.InnerModel
