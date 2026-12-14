import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSmallPart
import YesMetaZFC.Model.SetTheory.LevyReflection.Admissible

/-! # 小传递容器产生的 KP 模型

令 θ 为 κ 的 Hartogs 数。层中具有大小不超过 κ 的传递容器的集合构成
传递 KP 模型。它含 θ 以下每个序数，成员归纳由背景的正则性给出。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω κ θ F b B H : M.Domain} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

namespace Ra_part_d
variable (p : Ra_part_d k κ B H) (h : Ra_high_d k κ F b B) (next : M.IsHartogsNumber I θ κ)
  (tb : M.mem θ B)
include p h next tb

theoremₛ ordinal_l : M.MemberSubset θ H := by
  intro a at'
  have ab := ja_value_trans_l K h.level θ tb a at'
  have oa := next.1.mem at'
  exact (p a).mpr ⟨ab, a, ab, oa.transitive, (next.2 a oa).mp at', fun _ q => q⟩

variable (hw : M.IsOmega ω) (inf : M.IsInfiniteCardinal I ω κ)
include hw inf

theoremₛ model_l (ne : Nonempty {x // M.mem x H}) : (rt_model_l H ne).Models KPi := by
  have cl := (ja_value_closed_l K h.limit.1 h.level).1
  have tr := p.trans_l C (ja_value_trans_l K h.level)
  have wh := p.ordinal_l C h next tb ω ((next.2 ω (hw.isOrdinal k)).mpr inf.2)
  have sub : M.MemberSubset H B := fun x hx => ((p x).mp hx).1
  apply rt_model_admissible_l Z hw tr wh ne (p.pair_l C hw inf h)
  · intro x xh
    obtain_dep ⟨xb, T, tb', tt, tk, xt⟩ := (p x).mp xh
    obtain_dep ⟨U, ub, un⟩ := cl.exists_l k .union xb xb xb
    refine ⟨U, (p U).mpr ⟨ub, T, tb', tt, tk, ?_⟩, un⟩
    intro y uy
    obtain_dep ⟨z, zx, yz⟩ := (un y).mp uy
    balance [tt, xt]
  · intro x xh n φ ρ par
    obtain_dep ⟨Y, yb, cut⟩ := ja_separation_l Z h.limit.1 h.level (sub x xh) φ ρ (fun i => sub _ (par i))
    exact ⟨Y, p.subset_l C xh yb (fun z hz => ((cut z).mp hz).1), cut⟩
  · intro x xh n φ ρ par
    exact p.collect_l C hw inf h next tb (sub x xh) (p.size_l C xh) φ ρ (fun i => sub _ (par i))

end Ra_part_d

end YesMetaZFC.SetTheory.InnerModel
