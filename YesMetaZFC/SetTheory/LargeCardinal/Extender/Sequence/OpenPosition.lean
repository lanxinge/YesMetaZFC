import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sequence.CutPosition
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sequence.Placement

/-! # 在实际后继索引处寻找初段记录
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y j d P x a b r n H F v α β E L T K l : M.Domain}

/-- 缺少符合初段条件的行。v 是非 Z 型自然截点，后继索引确已算出。
无论用哪份表示重算索引，两个位置的每个候选都在一份具体低测试上不符。 -/
def Eg_failed_cut_d (l : M.Models KP) (ω P X Y j d b H F v α : M.Domain) : Prop :=
  Eg_natural_d ω X j d b v v ∧ Eg_cut_index_d l ω X Y j d v α ∧
    ¬ Eg_z_d l ω X Y j d b v α ∧
    ∀ β, Eg_cut_index_d l ω X Y j d v β → ∀ E, Eg_place_d l ω P X v β d E →
      ∃ n, M.mem n ω ∧ ∃ a, Co_inj0_d n v a ∧ ∃ x, M.mem x H ∧
        ¬ (Eg_hit_d E a x ↔ Eg_hit_d F a x)

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
include Z

theoremₛ Eg_missing_cut_d.failed_l (out : Eg_missing_cut_d k ω P X Y j d b v α) :
    Eg_failed_cut_d k ω P X Y j d b H F v α := by
  haveₛ⟨nat,idx,no,blocked⟩ := out
  refine ⟨nat,idx,no,fun β other E site => ?_⟩
  obtain rfl := idx.unique_l Z other
  haveₛ⟨_,_,_,_,va,_⟩ := idx
  exact (blocked.excludes_l va site).elim

/-- 在 r 处直接寻找初段位置。若有候选与全图对低层的全部测试相符，
就把整张限制表收回供体。否则对每一候选给出一个不同的测试。 -/
theoremₛ Eg_record_d.position_l (hw : M.IsOmega ω) (row : Eg_record_d k ω P L d F X)
    (acc : Ra_acceptable_d k P L) (rl : M.mem r L) (lim : M.IsLimitOrdinal r) (hx : M.mem H X)
    (nat : Eg_natural_d ω X j d b r r) (idx : Eg_cut_index_d k ω X Y j d r α) :
    (∃ T, M.mem T X ∧ Eg_piece_d ω r F H T) ∨ Eg_failed_cut_d k ω P X Y j d b H F r α := by
  by_cases found : ∃ E, Eg_place_d k ω P X r α d E ∧
      ∀ n, M.mem n ω → ∀ a, Co_inj0_d n r a → ∀ x, M.mem x H →
        (Eg_hit_d E a x ↔ Eg_hit_d F a x)
  · haveₛ⟨E,site,same⟩ := found
    haveₛ⟨ol,lx,ht,_⟩ := row.level_l Z
    have ex := site.internal_l Z hw row acc rl
    haveₛ⟨_,_,_,_,⟨_,_,_,_,_,part,_⟩,_⟩ := row
    haveₛ⟨map,_⟩ := part.recover_l Z hw
    haveₛ⟨_,_,_,_,crit,_⟩ := part
    have wx := ja_value_trans_l K lx _ crit.source _ (crit.above_omega_l Z hw map)
    haveₛ⟨T,tx,old⟩ := eg_layer_piece_l Z ol lx wx ((ht _).mp rl).1 ex hx
    exact .inl ⟨T,tx,old.replace_l same⟩
  refine .inr ⟨nat,idx,Eg_z_d.not_limit_l Z lim,fun β other E site => ?_⟩
  obtain rfl := idx.unique_l Z other
  exact Classical.byContradiction fun no => found ⟨E,site,fun n nw a inj x xh =>
    Classical.byContradiction fun bad => no ⟨n,nw,a,inj,x,xh,bad⟩⟩

end YesMetaZFC.SetTheory.LargeCardinal
