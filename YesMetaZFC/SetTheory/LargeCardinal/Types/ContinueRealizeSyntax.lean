import YesMetaZFC.Model.SetTheory.Types.SubtypeUp
import YesMetaZFC.Model.SetTheory.Types.ExceedsSyntax
import YesMetaZFC.SetTheory.CumulativeCertificate

/-! # 原子类型查询的低层实现句子

仅使用读取方向：原完整类型、同一编译程序和候选常量域足以产生实现。
不要求旧类型的整个常量域已有背景 Vκ 证书，也不预设候选的实现或排列。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}

-- ω,n,b,z,η,Y,c,R,r,δ,U,D,t,κ,τ,m,A,V,W,u；最后七项是原程序槽位。
section
variable (hZF₀ : M.Models ZF)
local_alias "Ik" => kp_pair_l (ZF.modelsKP hZF₀)

set_predicate Tc_realize_seed_fields_d / tc_realize_seed_fields_m (p:27) in M using hZF₀, hZF₀.1, (ZF.modelsKP hZF₀), Ik :=
  ⟪Formula.satisfies_isOmega_iff(p[0]) ∧ ts_numeric_sat_l(p[0],p[1],p[2],p[3],selectₛ(p, Fin.natAdd 20)) ∧
    v_sigma_sat_l(p[4],p[5]) ∧ Smem_d(p[6],p[5],p[7]) ∧
    tt_realized_sat_l(p[0],p[6],p[5],p[7],p[1],p[8],p[9],p[10],p[11],p[12]) ∧
    Formula.satisfies_isLimitOrdinal_iff(p[13]) ∧ Formula.satisfies_isLimitOrdinal_iff(p[14]) ∧ p[15] ∈ p[0] ∧
    v_sigma_sat_l(p[14],p[16]) ∧ tt_constants0_sat_l(p[14],p[16],p[17]) ∧
    tt_pool_sat_l(p[0],p[15],p[17],p[18]) ∧
    ts_subtype_sat_l(p[0],p[1],p[13],p[14],p[15],p[10],p[19],p[2],p[3],p[12],selectₛ(p, Fin.natAdd 20))⟫

end

noncomputable def tc_realize_seed0_m : Formula 1 27 := tc_realize_seed_fields_m Term.bound

section
variable (hZF₀ : M.Models ZF)
local_alias "Ik" => kp_pair_l (ZF.modelsKP hZF₀)

set_predicate Tc_realize_result_fields_d / tc_realize_result_fields_m (p:27) in M using hZF₀, hZF₀.1, (ZF.modelsKP hZF₀), Ik :=
  ⟪∃ ν, ν ∈ p[4] ∧ ts_at_sat_l(p[0],p[9],p[1],p[8],p[15],p[17],p[18],p[19],ν)⟫

end

noncomputable def tc_realize_result0_m : Formula 1 27 := tc_realize_result_fields_m Term.bound

theoremₛ tc_realize_seed0_closed_l : tc_realize_seed0_m.FreeClosed :=
  tc_realize_seed_fields_m_freeClosed _ (fun _ => rfl)

theoremₛ tc_realize_result0_closed_l : tc_realize_result0_m.FreeClosed :=
  tc_realize_result_fields_m_freeClosed _ (fun _ => rfl)

noncomputable def tc_realize_m : Formula 1 0 := Formula.forallClosure 27 (.imp tc_realize_seed0_m tc_realize_result0_m)

theoremₛ tc_realize_closed_l : tc_realize_m.FreeClosed :=
  (Definitional.Formula.freeClosed_forallClosure _).mpr ⟨tc_realize_seed0_closed_l, tc_realize_result0_closed_l⟩

theoremₛ tc_realize_true_l (hZF : M.Models ZF) (ε : FreeVarId → M.Domain) :
    Formula.satisfies (⟨Fin.elim0, ε⟩ : Env M 0) tc_realize_m := by
  let I := kp_pair_l (ZF.modelsKP hZF)
  apply (Formula.satisfies_forallClosure_iff ε _).mpr
  intro p
  simp only [tc_realize_seed0_m, tc_realize_seed_fields_m, tc_realize_result0_m, tc_realize_result_fields_m, Formula.satisfies_imp_iff, Formula.satisfies_conj_iff,
    Formula.satisfies_isOmega_iff, ts_numeric_sat_l hZF, v_sigma_sat_l (ZF.modelsKP hZF), smem_sat_l I,
    tt_realized_sat_l I (ZF.modelsKP hZF), Formula.satisfies_isLimitOrdinal_iff, Formula.satisfies_mem_iff,
    tt_constants0_sat_l hZF.1, tt_pool_sat_l I (ZF.modelsKP hZF), ts_subtype_sat_l (ZF.modelsKP hZF),
    Formula.satisfies_exists_iff, ts_at_sat_l hZF, Definitional.Term.eval_weaken]
  rintro ⟨hw, ⟨a, program⟩, rank, model, type, hk, ht, hm, base, constants, pool, bound, _, q, query, hq⟩
  exact ((query.read_l hZF hw program rank model type hk ht bound hm base constants pool).mp hq).2

end YesMetaZFC.SetTheory.LargeCardinal
