import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateLocalEnumeration
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateHistoryLocal

/-! # 低子集一致时的遗传大小刻画

旧层 X 的高度是 θ，较高层 U 尚未增加 κ 的子集。
用 U 中的层级历史给小集合的成员选择出现层号，再把全部层号同时界在 θ 以下。
因此 X 正好由 U 中有 κ 小传递容器的对象组成。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable {ω A a X b Y θ κ V Q h L i x y : M.Domain}
variable {α β γ c D E U W C f g : M.Domain}
variable {B P p q r j u v w z ξ η : M.Domain}
variable {H R G t T : M.Domain}

private set_predicate Ra_birth_bound_d / ra_birth_bound_m (X D F f j i) in M :=
  ⟪∃ T ∈ X, rd_entry0_sat_l(j,T,F) ∧ ∀ d ∈ D, rd_entry0_sat_l(d,i,f) → d ∈ T⟫

variable (hw : M.IsOmega ω) (lk : M.IsLimitOrdinal κ) (lim : M.IsLimitOrdinal θ) (lx : Ja_value_d A θ X)
    (ht : Ra_height_d θ X) (kt : M.mem κ θ) (small : Ra_local_size_d κ θ X)
    (s : Ra_power_cut_d A θ X κ c U)
include Z hw lk lim lx ht kt small s

theoremₛ Ra_power_cut_d.small_l (du : M.mem D U) (dx : M.MemberSubset D X)
    (fu : M.mem f U) (num : M.IsSetInjectionFromTo I f D κ) : M.mem D X := by
  have inc := ja_value_mono_l K s.above lx s.level
  have kx := ((ht κ).mp kt).1
  have xu : M.mem X U ∨ U = X := by
    rcases KP.ordinal_trichotomy_l k lim.1 s.ordinal with eq | lt | gt
    · exact .inr (ja_value_unique_l K s.level (eq ▸ lx))
    · exact .inl (ja_value_mem_l K lt lx s.level)
    · exact (KP.mem_irrefl_d k c (s.above _ gt)).elim
  rcases xu with xu | eq
  · obtain_dep ⟨F,hu,hist⟩ := ra_history_local_l Z lim.1 lx xu (ja_value_trans_l K s.level)
      (ja_value_closed_l K s.ordinal s.level)
    obtain_dep ⟨r,ru,ord⟩ := ja_ordinal_part_l Z s.ordinal s.level xu
    have tu : M.mem θ U := Z.1.eq_of_same_members r θ (fun x => (ord x).trans (ht x).symm) ▸ ru
    have read := (ra_history_sound_l Z hist).2
    let φ : Delta0BinarySchema 4 := {
      code := closedₛ ra_birth_bound_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 1) .newest
      delta0 := deltaₛ .existsMem _ (.conj (rd_entry0_delta_l ..)
        (.forallMem _ (.imp (rd_entry0_delta_l ..) (.mem ..)))) }
    let e : Env M 4 := ⟨fun i => [X,D,F,f].get i,fun _ => X⟩
    have sat j i : φ.toBinarySchema.denote e j i ↔ Ra_birth_bound_d X D F f j i :=
      readₛ ra_birth_bound_sat_l Z.1 ..
    obtain_dep ⟨g,gu,fn,choice⟩ := ja_uniform_l Z s.ordinal s.level (inc _ kx) tu φ e
      (Fin.cases xu (Fin.cases du (Fin.cases hu (Fin.cases fu (fun i => i.elim0))))) (by
        intro i _
        by_cases used : ∃ x, Rd_entry_d x i f
        · obtain_dep ⟨x,xi⟩ := used
          obtain_dep ⟨j,jt,B,lb,xb⟩ := (ja_limit_l K lim lx x).mp (dx x (num.1.input_mem_of_pairMember xi))
          obtain_dep ⟨T,tX,jT⟩ := hist.2.1.2.1 j jt
          obtain rfl := ja_value_unique_l K lb (read _ _ jT)
          exact ⟨j,jt,(sat j i).mpr ⟨B,tX,jT,fun d _ di => num.2 x d i xi di ▸ xb⟩⟩
        · obtain_dep ⟨T,tX,kT⟩ := hist.2.1.2.1 κ kt
          exact ⟨κ,kt,(sat κ i).mpr ⟨T,tX,kT,fun d _ di => (used ⟨d,di⟩).elim⟩⟩)
    obtain_dep ⟨b,bt,bound⟩ := s.bounded_l Z hw lk lim.1 lx lim ht kt small gu (fn0_function_l k fn).1
    obtain_dep ⟨B,lb⟩ := ja_value_exists_l K A b
    apply (s.agree_l Z hw lim lx ht kt small).subset_l k
      (ja_value_closed_l K lim.1 lx).1 (ja_value_closed_l K s.ordinal s.level).1
      (ja_value_mem_l K bt lb lx) du
    intro x xd
    obtain_dep ⟨i,ik,xi⟩ := num.1.2.2 x xd
    obtain_dep ⟨j,jt,ij⟩ := fn.2.1 i ik
    obtain_dep ⟨T,_,jT,cover⟩ := (sat j i).mp (choice i j ij)
    exact ja_value_mono_l K ((lim.1.mem bt).transitive j (bound i j ik jt ij))
      (read _ _ jT) lb x (cover x xd xi)
  · exact eq ▸ du

/-- 从前驱内部看，X 是所有遗传大小至多为 κ 的对象。 -/
theoremₛ Ra_power_cut_d.hereditary_l :
    M.mem x X ↔ ∃ T, M.mem T U ∧ M.TransitiveSet T ∧ M.mem x T ∧
      ∃ g, M.mem g U ∧ M.IsSetInjectionFromTo I g T κ := by
  constructor
  · intro xx
    obtain_dep ⟨T,f,tx,tr,xt,fx,num⟩ := ja_container_l Z hw lim lx ht kt small xx
    have inc := ja_value_mono_l K s.above lx s.level
    exact ⟨T,inc _ tx,tr,xt,f,inc _ fx,num⟩
  · rintro ⟨T,tu,tr,xt,g,gu,num⟩
    apply Classical.byContradiction
    intro out
    obtainₛ D,cut := ⟪y ∈ T | y ∉ X⟫
    obtain_dep ⟨y,yd,first⟩ := KP.mem_minimal_exists_d k ⟨x,(cut x).mpr ⟨xt,out⟩⟩
    obtain ⟨yt,miss⟩ := (cut y).mp yd
    have yu := ja_value_trans_l K s.level T tu y yt
    have ku := ja_value_mono_l K s.above lx s.level κ ((ht κ).mp kt).1
    obtain_dep ⟨f,fu,inj⟩ := ja_restrict_injection_l Z s.ordinal s.level gu yu ku num (tr y yt)
    apply miss
    apply s.small_l Z hw lk lim lx ht kt small yu _ fu inj
    intro z zy
    exact Classical.byContradiction fun bad => first z ((cut z).mpr ⟨tr _ yt _ zy,bad⟩) zy

end YesMetaZFC.SetTheory.InnerModel
