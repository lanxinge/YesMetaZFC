import YesMetaZFC.SetTheory.InnerModel.DoddJensen.ExtenderBase
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreAbsolute
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreGraphs
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateOrderMap

/-! # 带谓词嵌入的像对规范选值封闭
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω κ X U δ Y V j A G : M.Domain} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

/-- 在 K 中重算规范有序微层，所得良序就是背景所见的良序。 -/
theoremₛ Dj_core_d.order_l {b} (hw : M.IsOmega ω) (cv : Dj_core_d k ω V)
    (ob : M.IsOrdinal b) (ly : Ja_value_d V b Y) :
    ∃ β P, M.IsOrdinal β ∧ Ra_order_value_d V β Y P ∧ Dj_core_d k ω P := by
  let D := dj_core_model_l Z ω
  let W := dj_core_zf_l Z hw
  let e : D.Domain → M.Domain := Subtype.val
  let v : D.Domain := ⟨V, cv⟩
  let a : D.Domain := ⟨b, dj_core_ordinal_l Z b ob⟩
  have im := dj_core_inner_l Z ω
  have oa := (KP.kp_ord_image_l (ZF.modelsKP W) k e im.inj im.full (a := a)).mpr ob
  obtain_dep ⟨H, lev⟩ := ja_value_exists_l (ZF.models_kpi_l W) v a
  obtain_dep ⟨β, P, oβ, order⟩ := ja_order_rep_l W oa lev
  have same : H.val = Y := ja_value_unique_l K (lev.image_l e im.inj im.full) ly
  have ord : Ra_order_value_d V β.val H.val P.val := order.image_l e im.inj im.full
  exact ⟨β.val, P.val, (KP.kp_ord_image_l (ZF.modelsKP W) k e im.inj im.full).mp oβ, same ▸ ord, P.property⟩

/-- 原层中有解时，目标层的最小解必落在像内。 -/
theoremₛ Dj_base_d.minimum_l {b β P} (s : Dj_base_d k κ X U δ Y V j)
    (ob ly) (oβ : M.IsOrdinal β) (ord : Ra_order_value_d V β Y P)
    {n} (φ : Delta0UnarySchema n) (ρ η : Env M n) (par : ∀ i, Rd_entry_d (ρ.bound i) (η.bound i) j)
    (ex : ∃ x, M.mem x X ∧ φ.denote ρ x) :
    ∃ x y, Rd_entry_d x y j ∧ φ.denote η y ∧ ∀ t, M.mem t Y → Rd_entry_d t y P → ¬ φ.denote η t := by
  obtain_dep ⟨a, oa, lx⟩ := s.level
  obtain_dep ⟨α, L, oα, ol⟩ := ja_order_rep_l Z oa lx
  have wo := (ra_order_coherence_l K oα ol).2.1
  obtain_dep ⟨D, sep⟩ := KP.separation_exists_d k φ ρ X
  have sub : M.MemberSubset D X := fun z hz => ((sep z).mp hz).1
  obtain_dep ⟨x, xd, least⟩ := wo.least D sub (ex.imp fun x => (sep x).mpr)
  have xx := sub x xd
  have min t (tx : M.mem t X) (lt : Rd_entry_d t x L) (val : φ.denote ρ t) : False := by
    rcases least t ((sep t).mpr ⟨tx, val⟩) with eq | gt
    · exact wo.linear.2.1.1 x xx (Z.1.eq_of_same_members x t eq ▸ lt)
    · exact wo.linear.2.1.1 x xx (wo.linear.2.1.2 x xx t tx x xx gt lt)
  obtain_dep ⟨_, _, _, _, src, dst, m⟩ := s.graph
  obtain_dep ⟨y, _, xy⟩ := m.inject.1.2.2 x xx
  exact ⟨x, y, xy, m.minimum_l Z oa lx ob ly oα ol oβ ord src dst φ ρ η par xy ((sep x).mp xd).2 min⟩

end YesMetaZFC.SetTheory.InnerModel
