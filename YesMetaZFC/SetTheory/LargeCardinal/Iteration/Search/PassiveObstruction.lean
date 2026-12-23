import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.FirstRow
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.IndexFailure
import YesMetaZFC.SetTheory.LargeCardinal.Extender.PassiveHull

/-! # 谓词截面在壳中时的首个新元素
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω Y R d γ P x y a b δ A V h D α η B T U W G N : M.Domain}
variable {W' P₀ θ K O C : M.Domain}

/-- 在统一反例界 b 以前发现首个新谓词元素，保留原反例以及
这一步之前壳和末模型共有的被动层。 -/
structure Itv_early_d (l : M.Models KP) (ω P γ Y δ C D N : M.Domain) : Prop where
  inside : M.mem D N
  data : ∃ θ b U A η V W x, M.mem δ θ ∧ Ra_card_d θ N ∧ M.mem b θ ∧ M.mem b N ∧
    InnerModel.Ja_value_d D b U ∧ M.mem A U ∧ M.mem A N ∧
    (∀ t, M.mem t A → Eg_tuple_d ω δ t) ∧ ¬ Ek_check_d ω δ C A ∧
    Itv_first_d P γ Y δ C D N b η V W x ∧
    ∀ d F, Eg_row_d l ω P d η F → M.mem δ η ∧ Eg_counter_d l ω P η V d F

/-- 排除操作行自身的反例后，D 是 N 中的真实截面，首次新增必须
发生在同一条失败关系的出现高度以前。 -/
structure Itv_gap_d (l : M.Models KP) (ω T O G R P γ Y N δ C D : M.Domain) : Prop where
  total : Itp_delta_d R δ
  height : M.mem δ N
  carrier : M.mem C N
  common : Itv_common_d ω T O G R δ C
  tower : Ek_tower_d ω δ C
  level : InnerModel.Ja_value_d P δ C
  missing : ¬ M.mem P N
  cut : Ra_cut_d P C D
  check : ∀ x, M.mem x N → M.mem x Y → Ek_check_d ω δ C x
  early : Itv_early_d l ω P γ Y δ C D N

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z

/-- 截面已在壳里而末谓词不在时，取反例的出现高度 b。
若到 min(b,γ) 都没有新的谓词元素，短端时原谓词已在壳中，
长端时反例在末模型中。 -/
theoremₛ Ek_hull_d.early_l (keep : Ek_hull_d N) (tr : M.TransitiveSet N)
    (ne : Nonempty {x // M.mem x N}) (l : (rt_model_l N ne).Models KP)
    (tower : Ek_tower_d ω δ C) (dn : M.mem δ N) (inside : M.mem D N)
    (lc : InnerModel.Ja_value_d P δ C) (og : M.IsOrdinal γ) (ly : InnerModel.Ja_value_d P γ Y)
    (acc : Ra_acceptable_d k P γ) (py : M.MemberSubset P Y) (pn : ¬ M.mem P N) (cut : Ra_cut_d P C D)
    (pass : ∀ x, M.mem x N → M.mem x Y → Ek_check_d ω δ C x) :
    Im_woodin_d Z ∨ Itv_early_d k ω P γ Y δ C D N := by
  by_cases wd : Im_woodin_d Z
  · exact .inl wd
  have ld := ja_value_trace_l K tower.limit.1 lc cut
  rcases keep.predicate_l CM tr ne l tower dn inside ld with
    wd | ⟨θ,b,U,A,dt,card,bn,ob,bound,lu,an,au,words,bad⟩
  · exact .inl wd
  have bt := bound (fun _ h => (cut.1 _ h).1)
  have new {a W x} (ag : M.MemberSubset a γ) (ab : M.MemberSubset a b)
      (lw : InnerModel.Ja_value_d P a W) (xw : M.mem x W) (xp : M.mem x P) (xc : ¬ M.mem x C) :
      Itv_early_d k ω P γ Y δ C D N := by
    haveₛ⟨η,V,W',y,first⟩ := itv_first_new_l Z tr ne l inside bn ob tower.limit.1 lc cut og ly ag ab lw xw xp xc
    have accept : Ra_acceptable_d k P η := fun i h => acc i (og.transitive _ first.below _ h)
    exact ⟨inside,θ,b,U,A,η,V,W',y,dt,card,bt,bn,lu,au,an,words,bad,first,
      fun _ _ row => first.counter_l CM tower lc pass tr accept wd row⟩
  right
  by_cases short : M.mem γ b
  · have change : ¬ M.MemberSubset P C := by
      intro sub
      have eq : P = D := Z.1.eq_of_same_members P D fun x =>
        ⟨fun h => cut.2 _ (sub _ h) h,fun h => (cut.1 _ h).2⟩
      exact pn (eq.symm ▸ inside)
    obtain ⟨x,xp,xc⟩ := (Classical.not_forall.mp change).imp fun _ h => Classical.not_imp.mp h
    exact new (fun _ h => h) (ob.transitive _ short) ly (py _ xp) xp xc
  have bg : M.MemberSubset b γ := by
    rcases KP.ordinal_trichotomy_l k ob og with eq | lt | gt
    · exact eq ▸ fun _ h => h
    · exact og.transitive _ lt
    exact (short gt).elim
  haveₛ⟨W,lw⟩ := ja_value_exists_l K P b
  by_cases add : ∃ x, M.mem x W ∧ M.mem x P ∧ ¬ M.mem x C
  · haveₛ⟨x,xw,xp,xc⟩ := add
    exact new bg (fun _ h => h) lw xw xp xc
  have le : InnerModel.Ja_value_d D b W := ja_value_congr_l K ob lw fun x xw =>
    ⟨fun xp => cut.2 _ (Classical.byContradiction fun xc => add ⟨x,xw,xp,xc⟩) xp,
      fun h => (cut.1 _ h).2⟩
  obtain rfl := ja_value_unique_l K le lu
  exact (bad (pass _ an (ja_value_mono_l K bg lw ly _ au))).elim

end YesMetaZFC.SetTheory.LargeCardinal
