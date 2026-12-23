import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSplitRow
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFirstProjectum

/-! # 从拆出的顶行计算真实的首次低投射级
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω c R d P i x a δ n t h H D F p m E B T U W G : M.Domain}
variable {ρ σ θ K C : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z

include Z in
/-- 首个低投射级、这一行的解释图和投射由载体与切点唯一确定。 -/
theoremₛ Rth_drop_d.unique_l (hw : M.IsOmega ω) (ot : M.IsOrdinal δ)
    (one : Rth_drop_d k ω c U δ d n G ρ) (two : Rth_drop_d k ω c U δ d m F σ) :
    n = m ∧ G = F ∧ ρ = σ := by
  rcases (hw.isOrdinal k).compare_eq_l Z.1 one.1.unfold_l.1 two.1.unfold_l.1 with eq | nm | mn
  · subst m
    exact ⟨rfl,one.1.unique_l Z hw ot two.1⟩
  · exact (KP.mem_irrefl_d k d (one.2.1 _ (two.2.2 _ nm G ρ one.1))).elim
  exact (KP.mem_irrefl_d k d (two.2.1 _ (one.2.2 _ mn F σ two.1))).elim

/-- n 用从零开始的纯理论下标表示。零行是一级存在理论。
保留低级理论的实际截面，以及顶行和混合谓词的可顺从性。 -/
structure Rth_degree_d (l : M.Models KP) (ω d θ H U δ T B c R n G ρ : M.Domain) : Prop where
  model : Spred_d (kp_pair_l l) c U B R
  first : Rth_first_d l ω c U B δ H θ d n G ρ
  unique : ∀ m F σ, Rth_drop_d l ω c U δ d m F σ → n = m ∧ G = F ∧ ρ = σ
  row : Ra_closed_d T U
  amenable : Ra_closed_d B U
  test : ∃ σ, Ra_pr1_d l ω c U σ ∧ M.MemberSubset σ U ∧
    (Num_d 0 n ↔ M.MemberSubset σ d) ∧ (M.MemberSubset σ d ∨ M.MemberSubset θ σ) ∧
    ((∃ C, Ra_approach_d l d θ H C) ∨ ∀ p, M.mem p U →
      Rnm_bounded_d l U B p H θ ∧ Rnm_small_d l ω c U p H θ ∧
      (Ra_r1_gen_d l ω c U σ p → M.mem θ σ))

include Z in
/-- 从真正增加的 d 子集求首次缺表的次数。这里用的是作用段的实际高度 δ，
宏层号 a 只用来定位这个集合及其后继。 -/
theoremₛ Ra_split_d.degree_l (hw : M.IsOmega ω)
    (lim : M.IsLimitOrdinal θ) (lh : Ja_value_d D θ H) (ht : Ra_height_d θ H)
    (dt : M.mem d θ) (small : Ra_local_size_d d θ H) (cut : Ra_power_cut_d D θ H d a U)
    (od : M.IsOrdinal δ) (hu : Ra_height_d δ U)
    (split : Ra_split_d D a U W δ P T B) (ct : Ra_closed_d T U)
    (fresh : ∃ E, M.mem E W ∧ M.MemberSubset E d ∧ ¬ M.mem E U) :
    ∃ c R n G ρ, Rth_degree_d k ω d θ H U δ T B c R n G ρ := by
  have sub := ja_value_mono_l K cut.above lh cut.level
  have td : M.MemberSubset θ δ := fun i it =>
    (hu _).mpr ⟨sub _ ((ht _).mp it).1,lim.1.mem it⟩
  have du := sub d ((ht d).mp dt).1
  have tr := ja_value_trans_l K cut.level
  haveₛ⟨c,R,model⟩ := spred_exists_l I Z ⟨d,du⟩ (fun p h => ((split.pair p).mp h).1)
  haveₛ⟨E,ew,ed,out⟩ := fresh
  have defE := split.append.def_l Z hw cut.ordinal split.level hu model split.step ew ed (tr _ du)
  haveₛ⟨n,G,ρ,first⟩ := defE.first_l Z hw lim lh ht dt small sub cut.old cut.ordinal cut.level od
    (fun i h => ((hu i).mp h).1) td model out
  have cb := split.pair.closed_l Z cut.ordinal cut.level ct
  exact ⟨c,R,n,G,ρ,model,first,fun _ _ _ h => first.drop.unique_l Z hw od h,ct,cb,
    cut.sigma_l Z hw lim lh ht dt small model cb od (td d dt) first.drop defE
    (fun eh => out (sub _ eh))⟩

end YesMetaZFC.SetTheory.InnerModel
