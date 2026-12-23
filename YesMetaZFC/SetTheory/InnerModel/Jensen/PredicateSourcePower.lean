import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateInternalSuccessor
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateCardinalBound
import YesMetaZFC.Model.SetTheory.Source.RankSizeInitial

/-! # 可接受极限层中的幂集与最大基数
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y f g P i b r δ A h D u v w α β E s T ρ κ : M.Domain}
variable {θ K C : M.Domain}

variable (l : M.Models KP) in
/-- 不仅每个序数，每个层内集合都在层内单射到 κ。 -/
set_predicate Ra_largest_d / ra_largest_m (κ X) in M using l,l.1 :=
  ⟪Ra_card_d(κ,X) ∧ ∀ D ∈ X, Ra_number_d(κ,X,D)⟫

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (hw : M.IsOmega ω) (lim : M.IsLimitOrdinal α)
    (lx : Ja_value_d A α X) (acc : Ra_acceptable_d k A α)
include Z hw lim lx acc

/-- 给定集合 D 先放入更早的层。若该层的高度 r 有内部后继基数，
则第一个不能单射到 r 的层已包含 D 的一切内部子集。 -/
theoremₛ ja_power_or_largest_l : Sc_power_d X ∨ ∃ κ, Ra_largest_d κ X := by
  refine Classical.or_iff_not_imp_right.mpr ?_
  intro none D dx
  haveₛ⟨b,ba,T,lt,dt⟩ := (ja_limit_l K lim lx D).mp dx
  have tx := ja_value_mem_l K ba lt lx
  haveₛ⟨r,rx,part⟩ := ja_ordinal_part_l Z lim.1 lx tx
  have ht : Ra_height_d r T := part
  have lr := ht.nonempty_limit_l Z (lim.1.mem ba) lt dt
  have big : ∃ δ, M.IsOrdinal δ ∧ M.mem δ X ∧ ¬ Ra_number_d r X δ := by
    apply Classical.byContradiction
    intro bad
    have number δ (od : M.IsOrdinal δ) (δx : M.mem δ X) : Ra_number_d r X δ :=
      Classical.byContradiction fun h => bad ⟨δ,od,δx,h⟩
    haveₛ⟨κ,card,code⟩ := ja_cardinal_of_l Z lim.1 lx lr.1 rx
    have rk : Ra_number_d κ X r := code.elim (fun h => h ▸ number _ lr.1 rx) id
    haveₛ⟨f,fx,fr⟩ := rk
    haveₛ⟨β,mul,_⟩ := ZF.ordinalMultiplication_existsUnique Z I ω lim.1
    have high := ja_height_l Z hw lim.1 mul lx
    apply none
    refine ⟨κ,card,fun E ex => ?_⟩
    haveₛ⟨Y,s,g,yx,tr,ey,sb,gx,gy⟩ := ja_earlier_number_l Z hw lim lx high ex
    haveₛ⟨sx,os⟩ := (high _).mp sb
    haveₛ⟨h,hx,hs⟩ := number _ os sx
    haveₛ⟨u,ux,eu⟩ := ja_restrict_injection_l Z lim.1 lx gx ex sx gy (tr _ ey)
    haveₛ⟨v,vx,ev⟩ := ja_comp_inj_l Z lim.1 lx ex sx rx ux hx eu ((co_inj0_iff_l k).mp hs)
    haveₛ⟨w,wx,ew⟩ := ja_comp_inj_l Z lim.1 lx ex rx card.1 vx fx ev ((co_inj0_iff_l k).mp fr)
    exact ⟨w,wx,(co_inj0_iff_l k).mpr ew⟩
  haveₛ⟨δ,od,δx,no⟩ := big
  haveₛ⟨θ,rt,_,card,num⟩ := ja_internal_next_l Z lim.1 lx lr.1 rx od δx no
  haveₛ⟨ta,lt',Y,ly,hy,small,cut⟩ := card.successor_level_l Z hw lr lim.1 lx rt num acc
  have yx := ja_value_mem_l K ta ly lx
  have ty := ja_index_le_of_ordinals_l Z hw (lim.1.mem ba) lt'.1 lt ly fun i it oi =>
    ((hy i).mp (lt'.1.transitive _ rt _ ((ht i).mpr ⟨it,oi⟩))).1
  have dy := ja_value_mono_l K ty lt ly D dt
  have agree := cut.agree_l Z hw lt' ly hy rt small
  let φ : Delta0UnarySchema 1 := {code := closedₛ set! (C D) ⟪C ⊆ D⟫, delta0 := deltaₛ .atom ..}
  let ρ := envₛ[D]
  haveₛ⟨P,px,read⟩ := ja_separation_l Z lim.1 lx yx φ ρ (by rowₛ)
  refine ⟨P,px,fun C => (read C).trans ?_⟩
  have test : φ.toUnarySchema.denote ρ C ↔ M.MemberSubset C D := readₛ Formula.satisfies_subset_iff ..
  rw [test]
  exact ⟨fun h => ⟨ja_value_trans_l K lx _ yx _ h.1,h.2⟩,fun h =>
    ⟨agree.subset_l k (ja_value_closed_l K lt'.1 ly).1 (ja_value_closed_l K lim.1 lx).1
      dy h.1 h.2,h.2⟩⟩

end YesMetaZFC.SetTheory.InnerModel
