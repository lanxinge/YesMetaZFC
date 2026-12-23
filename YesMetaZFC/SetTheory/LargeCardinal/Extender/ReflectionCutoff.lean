import YesMetaZFC.SetTheory.LargeCardinal.Extender.TowerSyntax
import YesMetaZFC.SetTheory.LargeCardinal.Extender.ReflectionPassive

/-! # 统一反射所有低于给定基数的后继层塔
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω Y R j f i x a b δ A n t h p C U θ K : M.Domain}

variable (k₀ : M.Models KP) in
/-- 一个序数上的实际关系码。单射性让序型受 C 的外部大小控制，
关系本身只使用编号内的有序对。 -/
set_predicate Ek_seed_d / ek_seed_m (a R C f) in M using k₀,k₀.1 :=
  ⟪KP.ord0_sat_l(a) ∧ (∀ p ∈ R, ∃ i ∈ a, ∃ j ∈ a, kpair0_sat_l(p,i,j)) ∧
    Co_inj0_d(a,C,f) ∧ wc_map_sat_l(a,R,C,f)⟫

theoremₛ ek_seed_delta_l {n} (a R C f : Term n) : (ek_seed_m a R C f).IsDelta0 :=
  .conj (KP.ord0_delta_l _)
    (.conj (.forallMem _ (.existsMem _ (.existsMem _ (kpair0_delta_l ..))))
      (.conj (co_inj0_delta_l ..) (wc_map_delta_l ..)))

variable (k₀ : M.Models KP) in
/-- 在 θ 之前已经有一项反射失败。只给出一个实际层，不取并类的满足关系。 -/
set_predicate Ek_low_d / ek_low_m (ω δ C R θ) in M using k₀,k₀.1 :=
  ⟪∃ b ∈ θ, ∃ U, InnerModel.ja_value_sat_l(R,b,U) ∧ ∃ A ∈ U, (∀ t ∈ A, Eg_tuple_d(ω,δ,t)) ∧
    ¬ Ek_check_d(ω,δ,C,A)⟫

variable (k₀ : M.Models KP) in
set_predicate Ek_cutoff_d / ek_cutoff_m (θ) in M using k₀,k₀.1 :=
  ⟪∀ ω δ C, δ ∈ θ → ek_tower_sat_l(ω,δ,C) →
    (∀ a R f, Ek_seed_d(a,R,C,f) → Ek_low_d(ω,δ,C,R,θ)) ∧
    ∀ P, InnerModel.ja_value_sat_l(P,δ,C) → ∃ ν, KP.ord0_sat_l(ν) ∧
      (P ⊆ C → ν ⊆ θ) ∧ Ek_low_d(ω,δ,C,P,ν)⟫

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

/-- θ 固定之后同时处理所有序数码。即使该码后来才在某条枝上选出，
也能共用同一个公式和同一个高度界。 -/
theoremₛ ek_cutoff_l (card : M.IsCardinal I θ) : Im_woodin_d Z ∨ Ek_cutoff_d θ := by
  by_cases wd : Im_woodin_d Z
  · exact .inl wd
  right
  intro ω δ C dt tower
  have K := ZF.models_kpi_l Z
  have inf : M.IsInfiniteCardinal I ω θ :=
    ⟨card,ZF.exists_inclusionInjection Z I fun x xw => card.1.transitive _ dt _
      (tower.omega.subset_limitOrdinal k tower.limit x xw)⟩
  haveₛ lt := ZF.infiniteCardinal_isLimitOrdinal via [Z,tower.omega,ZF.omega_cardinal_l I Z tower.omega]
  have low {P Y} (ly : InnerModel.Ja_value_d P θ Y)
      (witness : ∃ A, M.mem A Y ∧ (∀ t, M.mem t A → Eg_tuple_d ω δ t) ∧ ¬ Ek_check_d ω δ C A) :
      Ek_low_d ω δ C P θ := by
    haveₛ⟨A,ay,words,bad⟩ := witness
    haveₛ⟨b,bt,U,lu,au⟩ := (ja_limit_l K lt ly A).mp ay
    exact ⟨b,bt,U,lu,A,au,words,bad⟩
  constructor
  case right =>
    intro P lc
    haveₛ⟨Y,ly⟩ := ja_value_exists_l K P θ
    by_cases pc : M.MemberSubset P C
    · exact ⟨θ,card.1,fun _ _ h => h,low ly ((tower.passive_l CM lc pc card dt ly).resolve_left wd)⟩
    have hc : Ja_member_d P C := ⟨θ,Y,card.1,ly,ja_value_mem_l K dt lc ly⟩
    haveₛ⟨A,⟨b,U,ob,lu,au⟩,words,bad⟩ := (tower.jensen_l Z hc).resolve_left wd
    haveₛ⟨ν,on',succ⟩ := KP.ordinal_successor_l k ob
    exact ⟨ν,on',fun h => (pc h).elim,b,succ.predecessor_mem,U,lu,A,au,words,bad⟩
  intro a R f seed
  haveₛ⟨oa,pairs,inj,code⟩ := seed
  have bound : Rw_bound_d a R := pairs
  have rel : M.IsSetRelationOn I R a := by
    refine ⟨?_,fun _ _ h => bound.entry_l h⟩
    intro p pr
    haveₛ⟨i,_,j,_,tag⟩ := bound _ pr
    exact ⟨i,j,tag⟩
  haveₛ⟨_,cover⟩ := tower.enumeration_l CM
  haveₛ⟨_,inv⟩ := ZF.exists_inverseBijection Z I cover
  haveₛ⟨_,ad⟩ := ZF.exists_compositionInjection Z I ((co_inj0_iff_l k).mp inj) inv.1
  have at' : M.mem a θ := by
    rcases KP.ordinal_trichotomy_l k oa card.1 with eq | lt | gt
    · exact (ZF.cardinal_not_le_member_l I Z card dt ⟨_,eq ▸ ad⟩).elim
    · exact lt
    obtainₛ _,inc := ⟪θ ↪ a⟫ using I via oa.transitive _ gt
    exact (ZF.cardinal_not_le_member_l I Z card dt (ZF.exists_compositionInjection Z I inc ad)).elim
  haveₛ⟨Y,ly⟩ := ja_value_exists_l K R θ
  have hc := ja_relation_decode_l Z oa rel code
  exact low ly ((tower.bounded_failure_l Z hc dt card at' rel ly).resolve_left wd)

end YesMetaZFC.SetTheory.LargeCardinal
