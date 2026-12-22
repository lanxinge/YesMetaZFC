import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateExpandedHull
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateNameBound

/-! # 在任一可截取的扩张中构造低序数有界的见证壳

只要没有短 club，每批旧种子和一个任意参数都有一个带实际 Σ₁ 见证的壳，
且壳与 ν 的交被 ν 以下单个序数界住。计算最早见证的顺序取自构造谓词，
内部公式则在指定的解释谓词上求值。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω c X θ A B D F G H P Q R S T U V W : M.Domain}
variable {a b p q r s t u v w x y z i j m n α β γ δ η κ ξ ρ σ τ ν : M.Domain}
variable {C E L N d f g h l : M.Domain}
variable {e e' x' y' f' g' u' v' p' q' t' r' : M.Domain}
variable {Y O W' L' b' a' : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

variable (hw : M.IsOmega ω) (lim : M.IsLimitOrdinal ν)
    (lu : Ja_value_d A ν U) (ht : Ra_height_d ν U)
    (kn : M.mem κ ν) (num : Ra_local_size_d κ ν U)
    (cut : Ra_power_cut_d A ν U κ α X) (hs : Spred_d I c X B R) (cl : Ra_closed_d B X)
include hw lim lu ht kn num cut hs cl

theoremₛ Ra_power_cut_d.witness_hull_l (du : M.mem D U) (px : M.mem p X) :
    (∃ C, Ra_approach_d k κ ν U C) ∨
    ∃ H b, M.mem b ν ∧ M.MemberSubset H X ∧ M.MemberSubset D H ∧ M.mem D H ∧ M.mem p H ∧
      M.MemberSubset ω H ∧ Rd_closed_d H ∧ Rnm_witnesses_d k X R H hs.1.2.1 ∧
      (∀ y, M.mem y ν → M.mem y H → M.mem y b) := by
  have oa := cut.ordinal
  have lx := cut.level
  have ux := ja_value_mono_l K cut.above lu lx
  obtain_dep ⟨δ,dn,V,lv,dv⟩ := (ja_limit_l K lim lu D).mp du
  have vu := ja_value_mem_l K dn lv lu
  have vx : M.MemberSubset V X := fun y h => ux _ (ja_value_trans_l K lu _ vu y h)
  have cv := (ja_value_closed_l K (lim.1.mem dn) lv).1
  have wv := ja_nat_subset_l Z hw lv dv
  obtain_dep ⟨P,G,sel⟩ := rnm_selection_l Z oa lx cl hw hs
  obtain_dep ⟨e,S,sp⟩ := spred_exists_l I Z ⟨p,px⟩ sel.subset
  obtain_dep ⟨H,hull⟩ := rnm_hull_l Z X P p V
  rcases cut.names_bound_l Z hw lim lu ht kn num sp sel.closed px vu with club | ⟨b,bn,bound⟩
  · exact .inl club
  have vh := hull.seed_l cv vx
  refine .inr ⟨H,b,bn,hull.sub_l,fun z h => vh _ (ja_value_trans_l K lv _ dv z h),vh _ dv,
    hull.param_l Z hw oa lx sp sel.closed cv wv vx px,fun i iw => vh _ (wv i iw),
    hull.rud_l Z hw oa lx sp sel.closed cv wv vx px,sel.witnesses_l Z hw oa lx sp cv wv vx px hull hs,?_⟩
  intro y yn yh
  obtain_dep ⟨w,wv',name⟩ := ((hull y).mp yh).2
  exact bound y yn w wv' name

theoremₛ Ra_power_cut_d.elementary_hull_l (du : M.mem D U) (px : M.mem p X) :
    (∃ C, Ra_approach_d k κ ν U C) ∨
    ∃ H b e S, M.mem b ν ∧ M.MemberSubset D H ∧ M.mem D H ∧ M.mem p H ∧
      M.MemberSubset ω H ∧ Rd_closed_d H ∧ (∀ y, M.mem y ν → M.mem y H → M.mem y b) ∧
      ∃ incl : Ssub_d I c e X R H S, Spred_s1sub_d I incl := by
  rcases cut.witness_hull_l Z hw lim lu ht kn num hs cl du px with club |
      ⟨H,b,bn,hx,dh,dh',ph,wh,ch,witness,bound⟩
  · exact .inl club
  obtain_dep ⟨e,S,incl⟩ := smdl_substructure_l I Z hs.1 hx ⟨p,ph⟩
  exact .inr ⟨H,b,e,S,bn,dh,dh',ph,wh,ch,bound,incl,spred_s1sub_of_witness_l k hs incl witness⟩

end YesMetaZFC.SetTheory.InnerModel
