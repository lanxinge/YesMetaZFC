import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateApproachCapture
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFactorLevel

/-! # 共尾回拉共同后继层及可数多张低表

先在支撑参数中加入输入上界 d，再捕获共尾列。因子图在低层中的限制
保留被动谓词、序数截面和局部编号。每张被指定的低表都有整张原像。
-/

namespace YesMetaZFC.SetTheory
open Definitional.Project Internal InnerModel Ideal LargeCardinal
universe u
variable {M : Structure.{u}} {ω μ θ X A B T D K R i P H L F : M.Domain}
variable {N U W E S G C' χ κ ν π σ τ η ζ ι ρ j α β γ a b c d e f g p q r s x y z : M.Domain}
variable {A' B' C₀ D' H' N' R' P' S' T' U' V V' W' X' Y Y' Z' : M.Domain}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

variable (hw : M.IsOmega ω) (seq : M.IsSequenceOfLength I R μ)
    (right : Lr_stage_d k ω μ W B R j H' N' D' π)
    (jm : M.mem j μ) (unc : ¬ M.IsCofinality I ω j) (acc : Oc_acc_d S j)
include hw seq right jm unc acc
theoremₛ Lr_stage_d.low_factor_l (sub : M.MemberSubset A N') (size : M.CardinalLessOrEqual I A ω)
    (cn : Ra_closed_d D' N') (bn : M.mem b N') (cf : M.IsCofinality I ω b)
    (lb : M.IsLimitOrdinal b) (lv : Ja_value_d D' b V') (vn : M.mem V' N')
    (ht : Ra_height_d b V') (db : M.mem d b) (num : Ra_local_size_d d b V') :
    ∃ i, M.mem i j ∧ M.mem i S ∧ ∀ H N D σ, Lr_stage_d k ω μ W B R i H N D σ → Ra_closed_d D N →
      ∃ τ a V κ g, Spred_emb_d I ω N D N' D' τ ∧ Wd_crit_d I N τ i j ∧
        (∀ x y, Rd_entry_d x y τ ↔ ∃ z, Rd_entry_d x z σ ∧ Rd_entry_d y z π) ∧
        (∀ x, M.mem x A → ∃ y, Rd_entry_d y x τ) ∧ Rd_entry_d a b τ ∧ Ra_image_union_d τ a b ∧
        M.IsLimitOrdinal a ∧ Ja_value_d D a V ∧ Rd_entry_d V V' τ ∧ Ra_height_d a V ∧
        M.mem κ a ∧ Ra_local_size_d κ a V ∧ M.IsRestrictionOf I g τ V ∧
        Ra_delta_map_d k V V' g ∧ Ra_fin_map_d k V D V' D' g ∧ Rd_entry_d κ d g ∧
        Ra_image_union_d g V V' ∧ Ra_cofinal_d V' g ∧
        ∀ x, M.mem x A → M.mem x V' → ∃ y, M.mem y V ∧ Rd_entry_d y x g := by
  have tn := right.2.1.1
  obtainₛ E,add := ⟪A ∪ {d}⟫
  have en : M.MemberSubset E N' := fun x h =>
    ((add x).mp h).elim (sub x) (fun eq => eq.symm ▸ tn _ bn d db)
  have inf : M.IsInfiniteCardinal I ω ω :=
    ⟨ZF.omega_cardinal_l I Z hw,ZF.exists_inclusionInjection Z I (fun _ h => h)⟩
  obtain_dep ⟨i,ij,is',early⟩ := right.continuous_factor_l Z hw seq jm unc acc en
    (ZF.infinite_insert_l I Z hw inf size add) bn cf
  refine ⟨i,ij,is',?_⟩
  intro H N D σ left cl
  obtain_dep ⟨τ,a,emb,crit,law,hit,ab,sup⟩ := early H N D σ left
  have e := spred_s1_of_emb_l I Z hw emb
  have map := e.bounded_l k left.2.1.1 tn
  obtain_dep ⟨V,g,la,lu,vu,res,f,fin,_,union,co⟩ := sup.level_l Z left.2.1.1 tn cl cn e ab lb lv vn
  obtain_dep ⟨κ,kd⟩ := hit d ((add d).mpr (.inr rfl))
  have ka : M.mem κ a := by
    transferₛ from db via map.delta using [kd,ab] reading Formula.satisfies_mem_iff
  have hh : Ra_height_part_d a V := by
    transferₛ from (ra_height_part_iff_l.mpr ht) via map.delta using [ab,vu,k,ra_height_part_delta_l]
      reading ra_height_part_sat_l
  have height := ra_height_part_iff_l.mp hh
  have small : Ra_local_size_d κ a V := by
    transferₛ from num via map.delta using [kd,ab,vu,ra_local_size_delta_l] reading ra_local_size_sat_l
  have at' x (xa : M.mem x A) := hit x ((add x).mpr (.inl xa))
  refine ⟨τ,a,V,κ,g,emb,crit,law,at',ab,sup,la,lu,vu,height,ka,small,res,f,fin,
    (res.2 κ d).mpr ⟨((height κ).mp ka).1,kd⟩,union,co,?_⟩
  intro x xa xv
  obtain_dep ⟨y,yx⟩ := at' x xa
  have yv : M.mem y V := by
    transferₛ from xv via map.delta using [yx,vu] reading Formula.satisfies_mem_iff
  exact ⟨y,yv,(res.2 y x).mpr ⟨yv,yx⟩⟩

end YesMetaZFC.SetTheory
