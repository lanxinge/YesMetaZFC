import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFixedColumnCode
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateParameterSupportBound

/-! # 固定有限自然数支持的统一查询列
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X c R j f P i x y a b r A n z t h F p u v α : M.Domain}
variable {η m B Q s ρ κ K C l : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (hs : Spred_d I c X B R)
include Z hw oa lx hs

/-- 将三元纯公式的中间实参固定为给定的有限自然数集 P。
查询的首坐标仍是任意低序数，末坐标由理论的默认值提供。 -/
theoremₛ rz_column_l (px : M.mem P X) (fin : Finite_d I ω P) (sub : M.MemberSubset P ω)
    {Φ : M.Domain → M.Domain → M.Domain → Prop}
    (test : Rp_form_d hs (l := 3) (fun v => Φ (v 0) (v 1) (v 2))) (p : M.Domain) :
    ∃ t, M.mem t X ∧ Rz_form_d hs ω p (l := 1) (fun v => v 0 = t) ∧
      ∀ {κ u x z}, M.MemberSubset ω κ → M.MemberSubset κ X → M.mem u X → M.mem x κ →
        KPair_d M z x t → (Ra_mc_row_d k ω c X κ u z ↔ Φ x P u) := by
  have tr := ja_value_trans_l K lx
  have cl := (ja_value_closed_l K oa lx).1
  have nat := ja_nat_subset_l Z hw lx px
  haveₛ⟨φ,pr,hc,read⟩ := test
  haveₛ⟨b,bw,pb,_⟩ := rp_support_bound_l Z hw (hw.isLimitOrdinal k) fin sub
  haveₛ⟨v,vw,len⟩ := fin
  haveₛ⟨m,f,mw,_,en⟩ := ZF.small_enumeration_l I Z (ZF.omega_cardinal_l I Z hw) vw len
  haveₛ⟨a,n,F,r,i,l,code,iw,lw,succ,compile⟩ := pr_s1_finite_value_l I Z hw mw pr hc
  haveₛ⟨s,fn,app⟩ := Combinatorics.tr_append_l I k ((hw.isOrdinal k).mem mw) succ
    (en.1.1.mono_target_l I sub) bw
  have key : Rp_key_d k ω ω a i s := ⟨n,F,r,l,code,iw,lw,fn⟩
  haveₛ⟨u,num⟩ := sc_num_exists_l I Z hw code.1
  have uw := sc_num_natural_l I Z hw num
  haveₛ⟨j,idx⟩ := oc_pair_exists_l I Z ((hw.isOrdinal k).mem uw) ((hw.isOrdinal k).mem iw)
  have jw := oc_pair_natural_l I Z hw uw iw idx
  have sx := rd_finite_seq_mem_l Z hw cl px lw (fn.mono_target_l I nat)
  haveₛ⟨t,tx,tag⟩ := cl.pair_l k (nat _ jw) sx
  refine ⟨t,tx,key.column_l Z hw oa lx hs jw tag,?_⟩
  intro κ y x z wk kx yx xk pair
  haveₛ⟨Q,tab⟩ := ra_mc_exists_l Z (c := c) (C := X) (ρ := κ) (p := y) hw
  have row : Ra_mc_row_d k ω c X κ y z ↔ Rd_entry_d x t Q :=
    (tab z).symm.trans ⟨fun h => ⟨z,pair,h⟩,fun ⟨_,tag,h⟩ => I.unique tag pair ▸ h⟩
  have law := compile en.1.1 en.2 pb (fn.mono_target_l I nat) (fun _ _ => app _ _) hs tr yx px ⟨x,kx _ xk⟩
  let η : Env (smdl_structure_l I (R := R) hs.1.2.1) 3 :=
    ⟨fun i => [⟨x,kx _ xk⟩,⟨P,px⟩,⟨y,yx⟩].get i,fun _ => ⟨y,yx⟩⟩
  exact row.trans ((tab.section_l Z hw tag lw (fn.mono_target_l I wk) iw idx num code).trans
    ((and_iff_right xk).trans (law.trans (read η))))

end YesMetaZFC.SetTheory.InnerModel
