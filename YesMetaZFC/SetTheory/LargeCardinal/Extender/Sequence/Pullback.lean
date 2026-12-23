import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sequence.Change
import YesMetaZFC.SetTheory.LargeCardinal.Extender.InternalReflection
import YesMetaZFC.SetTheory.LargeCardinal.Extender.ReflectedRow

/-! # 从共尾像的一条闭句拉回源中的索引行
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y j d γ P i x a δ A V n h D F u α η m U ρ : M.Domain}
variable {σ δ' K C : M.Domain}

/-- 可见的编码错误，或根谓词中一行的完整反例。行确由被动谓词
读出，故行号固定时，临界点和扩张子都唯一。 -/
def Eg_obstruction_d (l : M.Models KP) (ω A α : M.Domain) : Prop :=
  Eg_unreadable_d l ω A α ∨ ∃ i U d F, M.mem i α ∧
    Eg_record_d l ω A i d F U ∧ Eg_counter_d l ω A i U d F

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
include CM

/-- 共尾像的变化点满足完整反射时，沿图拉回这一条闭句。
只有在源中才调用索引超幂和外部可数完备性的检验。 -/
theoremₛ eg_change_counter_l (fin : Ra_fin_map_d k X A Y P j) (co : Ra_cofinal_d Y j)
    (oa : M.IsOrdinal α) (lx : InnerModel.Ja_value_d A α X) (acc : Ra_acceptable_d k A α)
    (lim : M.IsLimitOrdinal γ) (ly : InnerModel.Ja_value_d P γ Y)
    (eg : M.mem η γ) (fresh : Ra_change_d P η V)
    (n : Nonempty {x // M.mem x V}) (l : (rt_model_l V n).Models KP)
    (all : Ek_total_d ω δ C V) (none : ¬ Im_woodin_d Z) : Eg_obstruction_d k ω A α := by
  let ρ : Env (rt_model_l V n) 0 := ⟨Fin.elim0,fun _ => ⟨δ,all.index⟩⟩
  have hw := all.tower.omega
  have test := (ek_complete_sat_l l ρ).mpr (all.read_l Z (ja_value_trans_l K fresh.1) n l)
  haveₛ⟨i,U,ia,mark,read⟩ := fin.change_sentence_l Z co oa lx lim ly eg fresh n
    ek_complete_m (by closedₛ) ρ test
  rcases eg_changed_row_l Z hw oa acc ia mark with bad | ⟨d,F,row⟩
  · exact .inl bad
  have good : Ra_acceptable_d k A i := fun a h => acc a (oa.transitive _ ia _ h)
  haveₛ⟨_,m,model⟩ := row.model_l Z hw good
  refine m.elim fun u => ?_
  let σ : Env (rt_model_l U m) 0 := ⟨Fin.elim0,fun _ => u⟩
  have sub := ZFCMinus.models_kp_l model
  have pass := (ek_complete_sat_l sub σ).mp (read m σ)
  haveₛ⟨δ',D,total⟩ := pass.total_l Z hw (ja_value_trans_l K mark.1) m sub
  exact .inr ⟨i,U,d,F,ia,row,(row.level_l Z).2.2.2.counter_l CM total mark.1 good none⟩

end YesMetaZFC.SetTheory.LargeCardinal
