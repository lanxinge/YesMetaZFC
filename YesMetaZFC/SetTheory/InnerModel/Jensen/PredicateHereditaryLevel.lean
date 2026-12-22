import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateHereditaryHull
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateCutPreimage

/-! # 可数闭壳中取回内部后继层

先由序数高度给整层一个遗传大小界。种子只要含有高度就能取回该层。
其序数部和每个低序数的编号由有界公式反射。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω N W H σ f X V F B G μ A P D c R S T ν : M.Domain}
variable {θ χ ζ d x y a b α β U E h t u g p q r s i j X' N' D' W' H' T' : M.Domain}
variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

include C in
theoremₛ ja_h_mem_l (hw : M.IsOmega ω) (lim : M.IsLimitOrdinal χ) (hh : H_d I χ W)
    (wt : M.MemberSubset ω θ) (tc : M.mem θ χ) (lu : Ja_value_d B θ U) : M.mem U W := by
  have ot := lim.1.mem tc
  obtain_dep ⟨μ,⟨cm,eq⟩,_⟩ := ZF.ordinalCardinal_existsUnique Z I ot
  have mc : M.mem μ χ := by
    rcases KP.ordinal_trichotomy_l k cm.1 ot with eq' | lt | gt
    · exact eq'.symm ▸ tc
    · exact lim.1.transitive θ tc μ lt
    · exact (cm.2 θ gt (eq.symm Z I)).elim
  obtain_dep ⟨_,inv⟩ := eq.symm Z I
  obtainₛ j,inj := ⟪ω ↪ θ⟫ using I via wt
  have inf : M.IsInfiniteCardinal I ω μ := ⟨cm,ZF.exists_compositionInjection Z I inj inv.1⟩
  exact (hh U).mpr (ZF.hmem_of_subset_l I Z lim (ja_value_trans_l K lu) (fun _ h => h) mc
    (ja_cardinal_bound_l Z hw inf ot lu ⟨_,inv.1⟩))

theoremₛ ra_h_omega_level_l (hw : M.IsOmega ω) (reg : M.IsRegularCardinal I χ)
    (hh : H_d I χ W) (inf : M.IsInfiniteCardinal I ω ν) (pow : M.IsPowerSetOf P ν)
    (large : ¬ M.CardinalLessOrEqual I ζ P) (lz : M.IsLimitOrdinal ζ)
    (bw : M.MemberSubset B W) (aw : M.MemberSubset A W) (small : M.CardinalLessOrEqual I A ν)
    (tc : M.mem θ χ) (zt : M.mem ζ θ) (lu : Ja_value_d B θ U)
    (ht : Ra_height_d θ U) (num : Ra_local_size_d ζ θ U) :
    ∃ N D σ H d b V, M.TransitiveSet N ∧ Ra_closed_d D N ∧ M.mem ω N ∧
      (∀ f, Fn0_d ω N f → M.mem f N) ∧ Spred_emb_d I ω N D W B σ ∧
      M.IsSetBijectionFromTo I σ N H ∧ M.MemberSubset A H ∧ M.MemberSubset H W ∧
      M.CardinalLessOrEqual I N P ∧ M.mem ω d ∧ M.mem d ζ ∧ Rd_entry_d d ζ σ ∧
      Rd_entry_d b θ σ ∧ Rd_entry_d V U σ ∧ M.IsLimitOrdinal d ∧ M.mem d b ∧
      M.IsLimitOrdinal b ∧ Ja_value_d D b V ∧ Ra_height_d b V ∧ Ra_local_size_d d b V := by
  have lim := reg.isLimitOrdinal
  have ot := lim.1.mem tc
  have zc := lim.1.transitive θ tc _ zt
  have tw := ZF.h_transitive_l I Z hh
  have tW := ZF.h_ordinal_l I Z lim hh tc
  have wt : M.MemberSubset ω θ := fun i iw => ot.transitive ζ zt _ (hw.subset_limitOrdinal k lz i iw)
  have uw := ja_h_mem_l C hw lim hh wt tc lu
  obtainₛ T,add := ⟪A ∪ {θ}⟫
  have sub : M.MemberSubset T W := fun x h => ((add x).mp h).elim (aw x) (fun e => e.symm ▸ tW)
  obtain_dep ⟨N,D,σ,H,d,tn,cn,wn,closed,emb,bij,th,hw',np,wd,dz,move⟩ :=
    ra_h_omega_hull_l C hw reg hh inf pow zc large bw sub (ZF.infinite_insert_l I Z hw inf small add)
  have e := spred_s1_of_emb_l I Z hw emb
  have map := e.bounded_l k tn tw
  obtain_dep ⟨b,_,bt⟩ := bij.2 θ (th _ ((add θ).mpr (.inr rfl)))
  have fixed := map.omega_l k Z hw wn
  have wz : M.mem ω ζ := by
    transferₛ from wd via map.delta using [fixed,move] reading Formula.satisfies_mem_iff
  have cw := ra_h_closed_l C hw reg hh (lim.1.transitive ζ zc _ wz) B
  obtain_dep ⟨V,_,vu,ld,db,lb,lv,hb,sz⟩ :=
    e.local_preimage_l Z tn tw cn cw move bt lz ot zt lu uw ht num
  exact ⟨N,D,σ,H,d,b,V,tn,cn,wn,closed,emb,bij,fun x h => th _ ((add x).mpr (.inl h)),hw',np,
    wd,dz,move,bt,vu,ld,db,lb,lv,hb,sz⟩

end YesMetaZFC.SetTheory.InnerModel
