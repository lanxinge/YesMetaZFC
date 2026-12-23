import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateStageRanks
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateStageMatrix
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateGradeSpan

/-! # 低界的高一级理论是层内带序数标记的阶段之并
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X c R γ f i x y a δ A V n h D p w α m B T U : M.Domain}
variable {W ρ θ K l : M.Domain}

section
variable (l : M.Models KP) (ω : M.Domain)
    (hs : Spred_d (kp_pair_l l) c X B R) (D ρ : M.Domain) (kind : Ru_kind M) (h a p : M.Domain)

/-- 按生成参数 h 和界 a 的实际纯理论计算成功阶段。 -/
abbrev Rst_true_d (δ x : M.Domain) : Prop :=
  Rst_seen_d l ω X D ρ (Rp_value_d l hs kind h) (Rst_ask_d l ω c X a p) δ x

abbrev Rst_lt_d (x y : M.Domain) : Prop :=
  Rst_before_d l ω X D ρ (Rp_value_d l hs kind h) (Rst_ask_d l ω c X a p) x y

abbrev Rst_bound_d (V γ f : M.Domain) : Prop :=
  Rst_ranks_d l ω X D ρ (Rp_value_d l hs kind h) (Rst_ask_d l ω c X a p) V γ f
end

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable {kind : Ru_kind M}
variable (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (hs : Spred_d I c X B R) (cl : Ra_closed_d B X)
    (ht : Ra_height_d θ X) (layer : Rg_level_d k ω c X θ n D ρ)
    (prior : Rk_prev_d k ω c X θ D kind)
    (hx : M.mem h X) (px : M.mem p X)
    (tab : Rth_positive_d k ω c X D ρ a p T)
include Z hw oa lx hs cl ht layer prior hx px tab

/-- 给定任意高参数，只要查询所用的序数界低于本级投射，
每一阶段的真例集和首次成功标签图就都是层内集合。 -/
theoremₛ Rth_positive_d.stages_l (ar : M.mem a ρ) (dr : M.mem δ ρ) :
    ∃ W γ f, M.mem W X ∧ M.mem γ X ∧ M.mem f X ∧ M.MemberSubset W T ∧
      (∀ x, M.mem x W ↔ Rst_true_d k ω hs D ρ kind h a p δ x) ∧
      Rst_bound_d k ω hs D ρ kind h a p W γ f := by
  haveₛ⟨_,_,U,lb,lu,hu,ux⟩ := layer.initial
  have low : M.MemberSubset ρ X := fun _ h => ux _ ((hu _).mp h).1
  have ax := low _ ar
  have au := ((hu _).mp ar).1
  haveₛ⟨i,ib,V,lv,av⟩ := (ja_limit_l K lb lu _).mp au
  have vu := ja_value_mem_l K ib lv lu
  haveₛ⟨m,succ,_⟩ := hw.1.2 _ layer.theory.unfold_l.1
  have line : Rth_table_d k ω c X θ m a p T :=
    .inr ⟨n,succ.predecessor_mem,D,ρ,succ,layer.theory,tab⟩
  have small := line.bounded_l Z hw (ja_value_closed_l K (lb.1.mem ib) lv).1
    (ja_nat_subset_l Z hw lv av) (ja_value_trans_l K lv _ av)
  have ask := rst_ask_l Z hw oa lx hs cl ax px
  have name := rp_value_l Z hs (ja_value_trans_l K lx) kind hx
  haveₛ⟨W,γ,f,wx,gx,fx,read,ranks⟩ := prior.ranks_l Z hw oa lx hs cl ht layer name ask lb lu hu ux vu dr
  have sound {x} (hit : Rst_true_d k ω hs D ρ kind h a p δ x) : M.mem x T :=
    (tab.ask_l Z cl.1 low px).mpr hit.sound_l
  exact ⟨W,γ,f,wx,gx,fx,fun _ xw => sound ((read _).mp xw).2,fun x =>
    (read x).trans (and_iff_right_of_imp fun yes => small _ (sound yes)),ranks⟩

omit ht prior hx in
/-- 每个真正成立的条目都出现在某一阶段。这里 a 可以超过本级投射。 -/
theoremₛ Rth_positive_d.success_l
    (gen : Rp_gen_d ω ρ hs kind h) :
    M.mem x T ↔ ∃ δ, M.mem δ ρ ∧ Rst_true_d k ω hs D ρ kind h a p δ x := by
  haveₛ⟨_,_,_,lb,lu,hu,ux⟩ := layer.initial
  have lim := hu.nonempty_limit_l Z lb.1 lu ((hu _).mp layer.wide).1
  have low : M.MemberSubset ρ X := fun _ h => ux _ ((hu _).mp h).1
  rw [tab.ask_l Z cl.1 low px]
  refine ⟨?_,fun ⟨_,_,ok⟩ => ok.sound_l⟩
  rintro ⟨w,input,yes⟩
  exact input.seen_l Z hw oa lx hs cl lim low (gen _ (input.mem_l Z cl.1 low)) yes

end YesMetaZFC.SetTheory.InnerModel
