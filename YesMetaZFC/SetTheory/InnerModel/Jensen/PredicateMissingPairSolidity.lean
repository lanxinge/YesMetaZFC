import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateMissingPair

/-! # 最早缺失对的逐位坚实性与低界理论
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω P i x a b t h D T ρ K : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (hw : M.IsOmega ω) (ord : M.IsOrdinal ρ)
include Z hw ord
variable (first : Rmp_first_d k ω ρ D h P a)
include first

omit ord in
/-- 读完全部高位后，可以把末界降到任一更小的许可序数。 -/
theoremₛ Rmp_first_d.earlier_l (ba : M.mem b a) (wb : M.MemberSubset ω b) : Rp_data_d D b P h := by
  haveₛ⟨⟨⟨fin,sub,high⟩,oa,_,ar⟩,_⟩ := first.1
  have low := oa.transitive _ ba
  haveₛ⟨x,_,xw⟩ := hw.1.1
  have small : Rmp_valid_d k ω ρ P b :=
    ⟨⟨⟨fin,sub,fun _ h _ t => high _ h _ (low _ t)⟩,oa.mem ba,
      ⟨x,wb _ xw⟩,fun _ t => ar _ (low _ t)⟩,wb⟩
  exact first.2.2 P b small (.inr ⟨fun _ h => h,ba,fun _ t no => (no t).elim⟩)

/-- 在每个参数位 i 提前结束，得到真正的 i 上的高尾理论。 -/
theoremₛ Rmp_first_d.solid_l : Rp_solid_d D P h := by
  haveₛ⟨⟨⟨fin,sub,high⟩,_,_,_⟩,wa⟩ := first.1
  intro i ip
  haveₛ⟨T,tail⟩ := rp_tail_l Z P i
  have tp : M.MemberSubset T P := fun _ h => ((tail _).mp h).1
  have oi := ord.mem (sub _ ip)
  have bound x (xt : M.mem x T) := (ord.mem (sub _ (tp _ xt))).transitive _ ((tail _).mp xt).2
  have wi : M.MemberSubset ω i := fun _ h => high _ ip _ (wa _ h)
  haveₛ⟨o,_,ow⟩ := hw.1.1
  have valid : Rmp_valid_d k ω ρ T i :=
    ⟨⟨⟨ZF.finite_subset_l I Z fin tp,fun _ h => sub _ (tp _ h),bound⟩,oi,
      ⟨o,wi _ ow⟩,ord.transitive _ (sub _ ip)⟩,wi⟩
  exact ⟨T,tail,first.2.2 T i valid (.inl ⟨i,ip,
    fun it => KP.mem_irrefl_d k i ((tail i).mp it).2,fun _ h => h,fun _ t no => (no (tp _ t)).elim⟩)⟩

end YesMetaZFC.SetTheory.InnerModel
