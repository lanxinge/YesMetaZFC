import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateParameterMove
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateMasterCode

/-! # 从真理论取得任意内部有限赋值
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X c e R j d f g i a b r δ A n z t F u v α η : M.Domain}
variable {m s T W K : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
include Z

/-- 理论中恒真的一列已经包含每一条内部有限赋值。
借此取得实参容器，无需实参界处在更早的极限宏层里。 -/
theoremₛ rp_sequences_l (hw : M.IsOmega ω) (hs : Spred_d I c X A R)
    (tr : M.TransitiveSet X) (ax : M.MemberSubset α X)
    (da : M.mem δ α) (ux : M.mem u X) (tw : M.mem T W) (trans : M.TransitiveSet W)
    (rows : ∀ z, Ra_mc_row_d k ω c X α u z → M.mem z T)
    {m s} (mw : M.mem m ω) (sn : M.IsSetFunctionFromTo I s m α) : M.mem s W := by
  let ψ : Formula 1 1 := .neg (.mem .newest .newest)
  have d : ψ.IsDelta0 := .neg (.mem ..)
  have hc : ψ.FreeClosed := by closedₛ
  haveₛ⟨a,n,F,r,v,code,num,compile⟩ :=
    pr_s1_code_l I Z hw (.bounded (.pure d)) (pr_base_closed_l _ hc)
  haveₛ⟨b,nb⟩ := sc_num_exists_l I Z hw code.1
  have iw := num_mem_l Z.1 hw (num 0)
  haveₛ⟨j,key⟩ := oc_pair_exists_l I Z (hw.members_areOrdinals k _ (sc_num_natural_l I Z hw nb))
    (hw.members_areOrdinals k _ iw)
  have src := sn.mono_target_l I ax
  haveₛ⟨f,fill,ff⟩ := senv_fill_exists_l I Z (ω := ω) src ux
  haveₛ⟨g,upd,fg⟩ := senv_update_exists_l I Z ff iw (ax _ da)
  let η : Env (smdl_structure_l I (R := R) hs.1.2.1) 1 := envₛ[⟨δ,ax _ da⟩]
  have yes : Ssk_wit_d I ω c X u a (v 0) s δ := by
    have arg : ∀ i, M.PairMember I (v i) (η.bound i).val g := by
      have hit := (upd.2 (v 0) δ).mpr (.inl ⟨rfl,rfl⟩)
      intro i
      have e : i = 0 := by omega
      exact e.symm ▸ hit
    rw [ssk_wit_decode_l I Z.1 mw src fill upd,compile.sat_l I Z code.1 hs tr fg η arg,
      pr_base_sat_l I k hs tr η ψ d]
    exact KP.mem_irrefl_d k δ
  haveₛ⟨t,js⟩ := I.total j s
  haveₛ⟨z,key'⟩ := I.total δ t
  have zt := rows z ⟨δ,t,j,s,key',js,da,⟨m,mw,sn⟩,b,v 0,a,n,F,r,iw,key,nb,code,yes⟩
  exact (js.mem_l M trans (key'.mem_l M trans (trans _ tw _ zt)).2).2

end YesMetaZFC.SetTheory.InnerModel
