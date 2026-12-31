import YesMetaZFC.Model.Forcing.Applications.Laver.Internal.Extension
import YesMetaZFC.Model.Forcing.Applications.Laver.Internal.Presentation

/-! # 任意 ZFC 地模型的一般理想 Laver 谱 -/
namespace YesMetaZFC.Model.Forcing.Internal.Laver
open SetTheory SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}}

open SetTheory.Ideal
variable {I : kpair_convention_l.Interpretation M} {ω J F B R κ : M.Domain} {U : M.Domain → Prop}
namespace View
variable (L : View I ω J F B)
include L

theoremₛ omega_regular_l : M.IsRegularCardinal I ω := by
  obtain ⟨D, K, _⟩ := L.source
  have lim := K.nat.isLimitOrdinal K.kp
  refine (ZF.cf_omega_countable_l I K.zf K.nat).mpr ⟨ω, ⟨lim, sub_refl_l _, ?_⟩, K.count_nat_l⟩
  exact fun i => ⟨lim.2.2 i, fun ⟨j, m, e⟩ => K.ord.transitive j m i e⟩

/-- 任取泛型滤子，地面的 ω 见证由全树给出，在每个实际泛型中都有效。 -/
theoremₛ generic_branch_l (O : Lv_order_d M B R) (G : Generic_d M B R B U) :
    InGeneric_l L.zf (O.cond_l L.zf) G ω := by
  obtain ⟨P, g⟩ := G.inhabited
  obtain ⟨C, c⟩ := L.branch_l (G.proper P g).1
  exact (generic_iff_l L.zf O G L.ord).mpr ⟨ω, C, P, L.ord, g, c⟩

/-- 这里的 κ 仅在地面正则；不假定扩张保持其正则性或基数性。 -/
theoremₛ generic_spectrum_l (O : Lv_order_d M B R) (G : Generic_d M B R B U)
    (reg : M.IsRegularCardinal I κ) :
    InGeneric_l L.zf (O.cond_l L.zf) G κ ↔ κ = ω := by
  constructor
  · intro h
    obtain ⟨X, C, q, x, _, v⟩ := (generic_iff_l L.zf O G reg.isLimitOrdinal.1).mp h
    exact (L.spectrum_l reg).mp ⟨X, C, q, x, v⟩
  · rintro rfl
    exact L.generic_branch_l O G

end View

end YesMetaZFC.Model.Forcing.Internal.Laver
