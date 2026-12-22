import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateOmegaCollapse
import YesMetaZFC.Model.SetTheory.Source.Rudimentary
import YesMetaZFC.SetTheory.HereditaryFunction

/-! # 从正则遗传层得到非平凡可数闭壳

把一个大小超过 2^ν 的序数 ζ 加入种子。逆坍塌 σ 的源大小至多 2^ν，
故 ζ 的原像严格小于 ζ。目标谓词只需是遗传层的子集。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω N W H σ f X V F B G μ A P D c R S T ν : M.Domain}
variable {χ ζ d x y a b α β U E h t u g p q r s i j X' N' D' W' H' T' : M.Domain}
variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

variable (hw : M.IsOmega ω) (reg : M.IsRegularCardinal I χ) (hh : H_d I χ W)
include hw reg hh

theoremₛ ra_h_closed_l (wc : M.mem ω χ) (B : M.Domain) : Ra_closed_d B W := by
  obtain_dep ⟨c,R,hm⟩ := smdl_membership_l I Z ⟨ω,ZF.h_ordinal_l I Z reg.isLimitOrdinal hh wc⟩
  have src : Smem_d I c W R := hm
  have th := sc_h_theory_l C hw reg wc hh R src
  exact ⟨th.rud_l Z hw (ZF.h_transitive_l I Z hh) src,fun x xw y cut =>
    ZF.h_subsets_l I Z reg.isLimitOrdinal hh xw y (fun _ t => (cut.1 _ t).1)⟩

theoremₛ ra_h_omega_hull_l (inf : M.IsInfiniteCardinal I ω ν) (pow : M.IsPowerSetOf P ν)
    (zc : M.mem ζ χ) (large : ¬ M.CardinalLessOrEqual I ζ P) (bw : M.MemberSubset B W)
    (aw : M.MemberSubset A W) (small : M.CardinalLessOrEqual I A ν) :
    ∃ N D σ H d, M.TransitiveSet N ∧ Ra_closed_d D N ∧ M.mem ω N ∧
      (∀ f, Fn0_d ω N f → M.mem f N) ∧ Spred_emb_d I ω N D W B σ ∧
      M.IsSetBijectionFromTo I σ N H ∧ M.MemberSubset A H ∧ M.MemberSubset H W ∧
      M.CardinalLessOrEqual I N P ∧ M.mem ω d ∧ M.mem d ζ ∧ Rd_entry_d d ζ σ := by
  have lim := reg.isLimitOrdinal
  have oz := lim.1.mem zc
  obtain_dep ⟨u,up⟩ := (ZF.cardinalLess_powerSet Z I pow).1
  have wz : M.mem ω ζ := by
    obtain_dep ⟨v,wv⟩ := inf.2
    have wp := ZF.exists_compositionInjection Z I wv up
    rcases KP.ordinal_trichotomy_l k (hw.isOrdinal k) oz with rfl | lt | gt
    · exact (large wp).elim
    · exact lt
    · obtain_dep ⟨_,inj⟩ := wp
      obtainₛ inc,fi := ⟪ζ ↪ ω⟫ using I via ((hw.isOrdinal k).transitive ζ gt)
      exact (large (ZF.exists_compositionInjection Z I fi inj)).elim
  have wc := lim.1.transitive ζ zc ω wz
  have ww := ZF.h_ordinal_l I Z lim hh wc
  have zw := ZF.h_ordinal_l I Z lim hh zc
  have tw := ZF.h_transitive_l I Z hh
  have lines f (ff : Fn0_d ω W f) := ZFC.h_function_l C hw reg wc hh ww (fn0_function_l k ff)
  obtainₛ E,add := ⟪A ∪ {ζ}⟫
  obtainₛ T,more := ⟪E ∪ {ω}⟫
  have ew : M.MemberSubset E W := fun x h => ((add x).mp h).elim (aw x) (fun eq => eq.symm ▸ zw)
  have sub : M.MemberSubset T W := fun x h => ((more x).mp h).elim (ew x) (fun eq => eq.symm ▸ ww)
  obtain_dep ⟨_,size⟩ := ZF.infinite_insert_l I Z hw inf (ZF.infinite_insert_l I Z hw inf small add) more
  obtain_dep ⟨N,D,σ,H,tn,cn,wn,closed,emb,bij,th,hw',np⟩ := ra_omega_hull_l C hw tw
    (ra_h_closed_l C hw reg hh wc B) bw lines ((more ω).mpr (.inr rfl)) sub inf pow
    (ZF.exists_compositionInjection Z I size up)
  have map := (spred_s1_of_emb_l I Z hw emb).bounded_l k tn tw
  have fixed := map.omega_l k Z hw wn
  obtain_dep ⟨d,dn,dz⟩ := bij.2 ζ (th _ ((more ζ).mpr (.inl ((add ζ).mpr (.inr rfl)))))
  have wd : M.mem ω d := by
    transferₛ from wz via map.delta using [fixed,dz] reading Formula.satisfies_mem_iff
  have od : M.IsOrdinal d := by
    transferₛ from oz via map.delta using [dz,k,KP.ord0_delta_l] reading KP.ord0_sat_l
  refine ⟨N,D,σ,H,d,tn,cn,wn,closed,emb,bij,fun x h =>
    th _ ((more x).mpr (.inl ((add x).mpr (.inl h)))),hw',np,wd,?_,dz⟩
  have no (s : M.MemberSubset ζ d) : False := by
    obtain_dep ⟨_,inj⟩ := np
    obtainₛ i,fi := ⟪ζ ↪ N⟫ using I via (fun x h => tn d dn x (s x h))
    exact large (ZF.exists_compositionInjection Z I fi inj)
  rcases KP.ordinal_trichotomy_l k od oz with rfl | lt | gt
  · exact (no fun _ h => h).elim
  · exact lt
  · exact (no (od.transitive ζ gt)).elim

end YesMetaZFC.SetTheory.InnerModel
