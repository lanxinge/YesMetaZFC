import YesMetaZFC.SetTheory.LargeCardinal.Extender.DerivedCoherence
import YesMetaZFC.SetTheory.LargeCardinal.Extender.PowerDiagonal
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateHeightInclusion
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateInternalSuccessor

/-! # 行号压缩与有限幂测试域变化的等价性
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X d γ f g a A n z h D B L T U N θ K : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (hw : M.IsOmega ω) (ld : M.IsLimitOrdinal d) (ol : M.IsOrdinal L)
    (dl : M.mem d L) (lx : InnerModel.Ja_value_d B L X) (ht : Ra_height_d L X)
    (og : M.IsOrdinal γ) (ln : InnerModel.Ja_value_d B γ N) (inside : M.mem L N)
include Z hw ld ol dl lx ht og ln inside

/-- 在 L 上无 d 编号时，取 N 中的第一个无 d 编号的序数 θ。
它的层 U 已含 N 中的全部低测试，且 U ⊆ X。 -/
theoremₛ eg_test_level_l (acc : Ra_acceptable_d k B γ) (large : ¬ Ra_number_d d N L) :
    M.mem L γ ∧ M.mem X N ∧
      ∃ θ U, M.IsLimitOrdinal θ ∧ M.MemberSubset θ L ∧ InnerModel.Ja_value_d B θ U ∧
        M.MemberSubset U X ∧ Ra_agree_d d U N ∧ Ea_agree_d ω d X N ∧
        M.mem d θ ∧ Ra_card_d θ N ∧ Ra_local_size_d d θ U ∧ Ra_height_d θ U := by
  haveₛ⟨lg,xn⟩ := ht.inside_l Z ol lx ol og ln inside
  have sub := ja_value_trans_l K ln _ xn
  have dn := sub _ ((ht d).mp dl).1
  haveₛ⟨θ,dt,tl,card,num⟩ := ja_internal_next_l Z og ln ld.1 dn ol inside large
  haveₛ⟨_,lt,U,lu,hu,low,cut⟩ := card.successor_level_l Z hw ld og ln dt num acc
  have agree := cut.agree_l Z hw lt lu hu dt low
  have ux := ja_value_mono_l K tl lu lx
  have powers := agree.powers_l Z hw lt.1 lu (ja_value_closed_l K og ln).1
  exact ⟨lg,xn,θ,U,lt,tl,lu,ux,agree,
    (fun n D A nw sp ad => ⟨sub _,fun h => ux _ ((powers n D A nw sp ad).mpr h)⟩),dt,card,low,hu⟩

/-- 反方向只需一个坐标。若 L 可压到 d，构造一个非空的一元测试，
它属于上层而不属于行号层。 -/
theoremₛ eg_test_escape_l (num : Ra_number_d d N L) :
    ∃ n T A, M.mem n ω ∧ Num_d 1 n ∧ Ep_space_d d n T ∧ M.MemberSubset A T ∧
      M.mem A N ∧ ¬ M.mem A X ∧ ∃ a, M.mem a A := by
  have dx := ((ht _).mp dl).1
  have lim := ht.nonempty_limit_l Z ol lx dx
  haveₛ⟨_,xn⟩ := ht.inside_l Z ol lx ol og ln inside
  have tr := ja_value_trans_l K ln
  have dn := tr _ xn _ dx
  haveₛ⟨f,fn,inj⟩ := ja_level_number_l Z hw ol lx lim ht og ln xn
  haveₛ⟨g,gn,code⟩ := num
  haveₛ⟨h,hn,small⟩ := ja_comp_inj_l Z og ln xn inside dn fn gn inj ((co_inj0_iff_l k).mp code)
  haveₛ⟨z,zero,zw⟩ := hw.1.1
  haveₛ⟨n,step,nw⟩ := hw.1.2 z zw
  have zd := hw.subset_limitOrdinal k ld z zw
  haveₛ⟨T,tn,sp⟩ := (ja_generated_source_l Z hw og ln dn).space n nw
  haveₛ⟨A,an,sub,miss⟩ := ep_diagonal_l Z og ln dn (tr _ dn _ zd)
    step.predecessor_mem tn sp xn (fun _ h => h) hn small
  refine ⟨n,T,A,nw,⟨z,zero,step⟩,sp,sub,an,miss,?_⟩
  apply Classical.byContradiction
  intro empty
  have eq := Z.1.eq_of_same_members A z fun a => iff_of_false (fun h => empty ⟨a,h⟩) (zero a)
  exact miss (eq.symm ▸ ja_value_trans_l K lx _ dx _ zd)

/-- 对可接受层，有限幂测试域相同恰好等价于不能把层号压入字母表。 -/
theoremₛ eg_tests_iff_l (acc : Ra_acceptable_d k B γ) :
    Ea_agree_d ω d X N ↔ ¬ Ra_number_d d N L := by
  constructor
  · intro same num
    haveₛ⟨n,T,A,nw,_,sp,sub,an,miss,_⟩ := eg_test_escape_l Z hw ld ol dl lx ht og ln inside num
    exact miss ((same n T A nw sp sub).mpr an)
  intro large
  haveₛ⟨_,_,_,_,_,_,_,_,_,same,_⟩ := eg_test_level_l Z hw ld ol dl lx ht og ln inside acc large
  exact same

end YesMetaZFC.SetTheory.LargeCardinal
