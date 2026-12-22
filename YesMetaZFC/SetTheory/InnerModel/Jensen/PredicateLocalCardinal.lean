import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateInternalCardinal
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateApproachability
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFirstProgramName

/-! # 取旧层中最小的公共编号界

局部后继的定义只给出 κ 这个上界。取最小可用上界 μ，
先由层内单射的合成得到基数性，再由有限序数不可压缩排除有限情形。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω c X θ A B D F G H P Q R S T U V W : M.Domain}
variable {a b p q r s t u v w x y z i j m n α β γ δ η κ ξ ρ σ τ ν : M.Domain}
variable {C E L N d f g h l : M.Domain}
variable {e e' x' y' f' g' u' v' p' q' t' r' : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

include Z in
theoremₛ Ra_local_size_d.cardinal_l (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lu : Ja_value_d A α U)
    (lim : M.IsLimitOrdinal ν) (sub : M.MemberSubset ν U)
    (kn : M.mem κ ν) (num : Ra_local_size_d κ ν U) :
    ∃ μ, M.mem μ ν ∧ M.MemberSubset μ κ ∧ Ra_card_d μ U ∧ M.IsLimitOrdinal μ ∧ Ra_local_size_d μ ν U := by
  obtainₛ D,read := ⟪i ∈ ν | Ra_local_size_d(i,ν,U)⟫
  obtain_dep ⟨μ,md,min⟩ := KP.mem_minimal_exists_d k ⟨κ,(read κ).mpr ⟨kn,num⟩⟩
  obtain ⟨mn,low⟩ := (read μ).mp md
  have om := lim.1.mem mn
  have mk : M.MemberSubset μ κ := by
    rcases lim.1.compare_eq_l Z.1 mn kn with rfl | lt | gt
    · exact fun _ h => h
    · exact (lim.1.mem kn).transitive _ lt
    · exact (min κ ((read κ).mpr ⟨kn,num⟩) gt).elim
  have card : Ra_card_d μ U := by
    refine ⟨sub _ mn,om,?_⟩
    rintro i im ⟨g,gu,gi⟩
    have inn := lim.1.transitive μ mn i im
    apply min i _ im
    refine (read i).mpr ⟨inn,?_⟩
    intro j jn
    obtain_dep ⟨f,fu,fm⟩ := low j jn
    obtain_dep ⟨h,hu,fn⟩ := ja_comp_inj_l Z oa lu (sub _ jn) (sub _ mn) (sub _ inn) fu gu
      ((co_inj0_iff_l k).mp fm) ((co_inj0_iff_l k).mp gi)
    exact ⟨h,hu,(co_inj0_iff_l k).mpr fn⟩
  refine ⟨μ,mn,mk,card,?_,low⟩
  rcases KP.ordinal_trichotomy_l k (hw.isOrdinal k) om with eq | lt | gt
  · exact eq ▸ hw.isLimitOrdinal k
  · exact card.limit_l Z hw oa lu lt
  · obtain_dep ⟨b,step,bw⟩ := hw.1.2 μ gt
    obtain_dep ⟨f,_,inj⟩ := low b (ra_limit_omega_l Z hw lim b bw)
    exact (ZF.finite_ordinal_not_le_l I Z hw b bw μ step.predecessor_mem ⟨f,(co_inj0_iff_l k).mp inj⟩).elim

theoremₛ Ra_approach_d.mono_l {l : M.Models KP} (h : Ra_approach_d l δ ν U C)
    (sub : M.MemberSubset δ κ) : Ra_approach_d l κ ν U C := by
  obtain_dep ⟨club,⟨τ,f,rank,short⟩,cuts⟩ := h
  exact ⟨club,⟨τ,f,rank,fun i it => sub _ (short i it)⟩,cuts⟩

theoremₛ Ra_power_cut_d.shrink_l (cut : Ra_power_cut_d A ν U κ α X)
    (sub : M.MemberSubset δ κ) : Ra_power_cut_d A ν U δ α X :=
  ⟨cut.ordinal,cut.above,cut.level,fun W wx wd => cut.old W wx fun x h => sub _ (wd x h)⟩

end YesMetaZFC.SetTheory.InnerModel
