import YesMetaZFC.Model.Forcing.Collapse.ProductTopTruth
import YesMetaZFC.Model.Forcing.Names.BairePredicate
import YesMetaZFC.SetTheory.InnerModel.Relative.LarSeed
open scoped YesMetaZFC.Tactic.Slim

/-! # 有限支撑乘积上的谓词与实数族配对名

同一个名字为顶条件判定、前缀齐性和有符号查询保留两项参数。
只要求地面谓词的地方显式保留 U。读出真实数族时可存在量化 U。
-/
namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project SetTheory.InnerModel SetTheory.InnerModel.Relative
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)

set_predicate Rp_lar_d / rp_lar_m (ω A P R U σ) in M using hZF,hZF.1 :=
  ⟪∃ r α, rp_name_sat_l(ω, A, P, r) ∧ Ap_name_d(ω, U, P, R, r, α) ∧ nkpair_sat_l(P, α, r, σ)⟫

set_predicate Rp_lar_pair_d / rp_lar_pair_m (ω A P R σ) in M using hZF :=
  ⟪∃ U, Rp_lar_d(ω, A, P, R, U, σ)⟫

variable {ω A P R U σ : M.Domain}

theoremₛ rp_lar_exists_l {W} (hw : M.IsOmega ω) (fa : M.IsSetFunctionFromTo I A ω W)
    (product : Fp_product_d hZF ω A P R) (U : M.Domain) : ∃ σ, Rp_lar_d hZF ω A P R U σ := by
  obtain ⟨r,nr⟩ := rp_name_exists_l hZF hw fa product
  obtain ⟨α,na⟩ := ap_name_exists_l hZF nr.name ω U R
  obtain ⟨s,pair⟩ := nkpair_l M hZF P α r
  exact ⟨s,r,α,nr,na,pair⟩

theoremₛ Rp_lar_d.unique_l (name : Rp_lar_d hZF ω A P R U σ) {τ}
    (other : Rp_lar_d hZF ω A P R U τ) : σ = τ := by
  obtain ⟨r,a,nr,na,pair⟩ := name
  obtain ⟨t,b,nt,nb,pair'⟩ := other
  have er := nr.unique_l hZF nt
  subst t
  have ea := na.unique_l hZF nb
  subst b
  exact nkpair_unique_l M hZF.1 pair pair'

theoremₛ Rp_lar_pair_d.name (bundle : Rp_lar_pair_d hZF ω A P R σ) : Name_d M P σ := by
  obtain ⟨_,r,a,nr,na,pair⟩ := bundle
  exact nkpair_name_l M hZF na.1 nr.name pair

theoremₛ Rp_lar_d.sym_l (name : Rp_lar_d hZF ω A P R U σ)
    (hw : M.IsOmega ω) (product : Fp_product_d hZF ω A P R) : Fp_sym_name_d hZF P R σ := by
  obtain ⟨r,a,nr,na,pair⟩ := name
  refine ⟨nkpair_name_l M hZF na.1 nr.name pair,?_⟩
  intro F aut
  have fixed := nr.aut_fixed_l hZF product aut
  exact aut_nkpair_fixed_l hZF aut.aut na.1 nr.name (na.aut_fixed_l hZF hw aut.aut nr.name fixed) fixed pair

theoremₛ Rp_lar_d.value_l (name : Rp_lar_d hZF ω A P R U σ)
    (product : Fp_product_d hZF ω A P R) {G} (generic : Generic_d M P R P G) :
    let E := extension_l M hZF P R P G
    ∃ r α, Rp_name_d hZF ω A P r ∧ Ap_name_d ω U P R r α ∧
      ∃ B A' K : E.Domain, Qval_d M P R P G r B ∧ Qval_d M P R P G α A' ∧
        Qval_d M P R P G σ K ∧ KPair_d E K A' B ∧ E.MemberSubset A' B := by
  obtain ⟨r,α,nr,na,pair⟩ := name
  obtain ⟨B,vb⟩ := name_value_l (R := R) (z := P) (U := G) nr.name
  obtain ⟨A',va⟩ := name_value_l (R := R) (z := P) (U := G) na.1
  obtain ⟨K,vk⟩ := name_value_l (R := R) (z := P) (U := G) (nkpair_name_l M hZF na.1 nr.name pair)
  have O := product.order_l hZF
  exact ⟨r,α,nr,na,B,A',K,vb,va,vk,nkpair_val_l O hZF generic pair va vb vk,na.subset_l hZF O generic vb va⟩

end YesMetaZFC.Model.Forcing.Internal
