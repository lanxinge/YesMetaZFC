import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateMasterTruth
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateTheoryImage

/-! # 以一张完整理论表为见证的存在块
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X c R d i x A n t q p u α χ B N ρ σ K : M.Domain}

section
variable (k : M.Models KP)
local_alias "I" => kp_pair_l k
variable (hs : Spred_d I c X B R)
local_alias "M₁" => smdl_structure_l I (R := R) hs.1.2.1

/-- 纯理论的下一个存在块。前三个槽依次为序数界、参数和相应的完整理论表。
σ 写出本次允许查询的序数界，矩阵的句法在应用时由 Pr_sigma1_d 控制。 -/
def Rth_block_d (ω σ : M.Domain) {n} (ρ : Env M₁ n) (φ : Formula 1 (n+3)) : Prop :=
  ∃ i x t : M₁.Domain, M.mem i.val σ ∧ Ra_mc_d k ω c X i.val x.val t.val ∧
    Formula.satisfies (((ρ.push t).push x).push i) φ
end

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
include Z

/-- 把一次理论询问的矩阵编为统一的一级公式，外部三个实参依次是条目、
实参界和参数。前三个槽留给下一步填入理论的界、参数和表。 -/
theoremₛ rth_matrix_l (hw : M.IsOmega ω) :
    ∃ φ : Formula 1 6, Pr_sigma1_d φ ∧ φ.FreeClosed ∧
      ∀ {A B α c X R}, M.IsOrdinal α → Ja_value_d A α X →
      ∀ hs : Spred_d I c X B R, Ra_closed_d B X →
      ∀ ρ : Env (smdl_structure_l I (R := R) hs.1.2.1) 6,
        Formula.satisfies ρ φ ↔ ∃ u, M.mem u X ∧
          Se_quad_d u (ρ.bound 5).val (ρ.bound 0).val (ρ.bound 1).val (ρ.bound 2).val ∧
          Ra_mc_row_d k ω c X (ρ.bound 4).val u (ρ.bound 3).val := by
  haveₛ⟨ψ,pr,hc,read⟩ := ra_mc_formula_l Z hw
  let tag : Formula 1 7 := set! (u i q t _ _ p) ⟪⌜se_quad_m⌝ₚ(u,p,i,q,t)⟫
  have d : tag.IsDelta0 := se_quad_delta_l ..
  have ct : tag.FreeClosed := by closedₛ
  let inc : Fin 3 → Fin 7 := Fin.cases 4 (Fin.cases 5 (fun _ => 0))
  haveₛ⟨χ,pχ,cχ,eq⟩ := pr_s1_conj_l.{u} (.bounded (.pure d)) (pr_base_closed_l tag ct)
    (pr.bind_l fun i => .bound (inc i)) ((Definitional.Formula.freeClosed_rename inc ψ).mpr hc)
  refine ⟨.existsE χ,.existsE pχ,cχ,?_⟩
  intro A B α c X R oa lx hs cl ρ
  let N := smdl_structure_l I (R := R) hs.1.2.1
  have one (u : N.Domain) :
      Formula.satisfies (ρ.push u) χ ↔
      Se_quad_d u.val (ρ.bound 5).val (ρ.bound 0).val (ρ.bound 1).val (ρ.bound 2).val ∧
      Ra_mc_row_d k ω c X (ρ.bound 4).val u.val (ρ.bound 3).val := by
    apply (eq _).trans
    refine and_congr ((pr_base_sat_l I k hs (ja_value_trans_l K lx) _ _ d).trans ?_) ?_
    · exact se_quad_sat_l Z.1 _ (.bound 0) (.bound 6) (.bound 1) (.bound 2) (.bound 3)
    exact (Formula.satisfies_rename ..).trans (read oa lx hs cl _)
  refine (Formula.satisfies_exists_iff ..).trans ⟨?_,?_⟩
  · rintro ⟨u,h⟩
    exact ⟨u.val,u.property,(one _).mp h⟩
  rintro ⟨u,ux,h⟩
  exact ⟨⟨u,ux⟩,(one _).mpr h⟩

/-- 将已有的第二行查询编为存在块。外部三槽依次为条目、实参上界和参数；
与表一起压入的三个见证只在矩阵中使用。 -/
theoremₛ rth_cut_formula_l (hw : M.IsOmega ω) :
    ∃ φ : Formula 1 6, Pr_sigma1_d φ ∧ φ.FreeClosed ∧
      ∀ {A B α c X R σ}, M.IsOrdinal α → Ja_value_d A α X →
      ∀ hs : Spred_d I c X B R, Ra_closed_d B X → M.MemberSubset σ X →
      ∀ ρ : Env (smdl_structure_l I (R := R) hs.1.2.1) 3,
        Rth_block_d k hs ω σ ρ φ ↔ Rth_cut_row_d k ω c X σ
          (ρ.bound 1).val (ρ.bound 2).val (ρ.bound 0).val := by
  haveₛ⟨φ,pr,hc,read⟩ := rth_matrix_l Z hw
  refine ⟨φ,pr,hc,?_⟩
  intro A B α c X R σ oa lx hs cl sub ρ
  constructor
  · rintro ⟨i,q,t,low,tab,sat⟩
    exact ⟨_,low,_,q.property,_,t.property,tab,(read oa lx hs cl _).mp sat⟩
  rintro ⟨i,low,q,qx,t,tx,tab,hit⟩
  exact ⟨⟨i,sub _ low⟩,⟨q,qx⟩,⟨t,tx⟩,low,tab,(read oa lx hs cl _).mpr hit⟩

end YesMetaZFC.SetTheory.InnerModel
