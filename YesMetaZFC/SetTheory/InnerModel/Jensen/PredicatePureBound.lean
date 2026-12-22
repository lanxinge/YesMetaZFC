import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicatePureRecoding
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateLocalEnumeration
import YesMetaZFC.SetTheory.Ord.Code.Parity

/-! # 纯理论的投射界不能落在已有编号的区间内

若 κ<ρ<ν，旧层含有 ρ+1 到 κ 的单射。用最后一个编号表示默认值，
其余编号逐个翻译序数实参。在包含 ρ 的早期层中核验全部语法记录，
便能从 κ 理论恢复缺失的 ρ 理论。解释谓词在高层上无须可截取。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω c X θ A B D F G H P Q R S T U V W : M.Domain}
variable {a b p q r s t u v w x y z i j m n α β γ δ η κ ξ ρ σ τ ν : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

variable (hw : M.IsOmega ω) (ot : M.IsOrdinal θ) (tx : M.MemberSubset θ X)
  (oa : M.IsOrdinal α) (lx : Ja_value_d A α X) (hs : Spred_d I c X B R)
  (lim : M.IsLimitOrdinal ν) (lu : Ja_value_d V ν U) (ht : Ra_height_d ν U)
  (ux : M.MemberSubset U X) (nt : M.MemberSubset ν θ) (num : Ra_local_size_d κ ν U)
include hw ot tx oa lx hs lim lu ht ux nt num

theoremₛ Rth_level_d.bound_l (h : Rth_level_d k ω c X θ n D ρ) (kr : M.mem κ ρ) :
    M.MemberSubset ν ρ := by
  have pr := h.unfold_l.2.1
  rcases KP.ordinal_trichotomy_l k lim.1 (pr.ordinal_l ot) with eq | lt | rn
  · exact eq ▸ fun _ h => h
  · exact (pr.ordinal_l ot).transitive _ lt
  exfalso
  rcases pr.1 with eq | ⟨_,bad⟩
  · exact KP.mem_irrefl_d k θ (eq ▸ nt ρ rn)
  apply bad
  have ru := ((ht ρ).mp rn).1
  obtain_dep ⟨η,en,Y,ly,ry⟩ := (ja_limit_l K lim lu ρ).mp ru
  have oy := lim.1.mem en
  have yx := ux _ (ja_value_mem_l K en ly lu)
  have ky := ja_value_trans_l K ly ρ ry κ kr
  obtain_dep ⟨δ,dn,ld,_⟩ := ja_inner_limit_l Z lim lu ht rn
  have wn := KP.ordinal_mem_transitive_of_subset_l k (hw.isOrdinal k) ld.1
    (hw.subset_limitOrdinal k ld) lim.1.transitive dn
  obtain_dep ⟨β,_,rb⟩ := KP.ordinal_successor_l k (lim.1.mem rn)
  obtain_dep ⟨f,fu,fn⟩ := num β (oc_succ_in_lim_l k lim rn rb)
  intro p px
  obtain_dep ⟨t,tab⟩ := h.table_l Z hw ρ p
  have tX := tab.recoded_l Z hw ot tx h oa lx hs oy ly yx (tx _ (nt _ wn))
    (ja_nat_subset_l Z hw ly ry) ry ky rb (ux f fu) ((co_inj0_iff_l k).mp fn) px (pr.2 κ kr)
  exact ⟨t,tX,(h.entry_l Z hw ot).mpr ⟨nt ρ rn,px,tX,tab⟩⟩

theoremₛ Rth_drop_d.previous_l (drop : Rth_drop_d k ω c X θ κ n D ρ) (mn : M.mem m n)
    (g : Rth_level_d k ω c X θ m G σ) : M.MemberSubset ν σ :=
  g.bound_l Z hw ot tx oa lx hs lim lu ht ux nt num (drop.2.2 _ mn _ _ g)

end YesMetaZFC.SetTheory.InnerModel
