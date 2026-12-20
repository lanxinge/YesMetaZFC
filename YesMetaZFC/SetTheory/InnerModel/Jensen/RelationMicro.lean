import YesMetaZFC.SetTheory.InnerModel.Jensen.RelationRudimentary
import YesMetaZFC.SetTheory.InnerModel.Jensen.RelationSeparation

/-! # 由关系代数在相对 Jensen 后继上恢复名字

外部谓词只需能在每个已编码载体上读出它的迹。有限基的封闭和内部归纳
由两个分支共用的截面族定理完成。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}} {κ L : M.Domain} {G : M.Domain → Prop} (Z : M.Models ZF)
include Z

theoremₛ Rj_algebra_d.family_l (t : Rj_algebra_d κ L G) : Rj_family_d (Rj_coded_d L G) :=
  ⟨fun _ h => h.1,fun _ h _ => h.form_l Z t⟩

theoremₛ Rj_algebra_d.successor_l {ω A T x} (hw : M.IsOmega ω) (alg : Rj_algebra_d κ L G)
    (trace : ∀ {E} (h : Rj_chart_m L G E), Rj_rel_d L G (fun a _ => M.mem (h.π a) A))
    (sep : ∀ F, ∃ B, ∀ i, M.mem i B ↔ M.mem i ω ∧
      ∀ S, Rd_entry_d i S F → ∃ D, Rj_coded_d L G D ∧ M.mem S D)
    (step : Ja_step_d A L T) (xt : M.mem x T) : ∃ D, Rj_coded_d L G D ∧ M.mem x D := by
  refine (alg.family_l Z).cover_l Z hw alg.trans ((alg.coded_l Z).self_l Z alg) ?_ sep step xt
  intro D S cd sd _
  obtain_dep ⟨W,cut⟩ := ra_cut_exists_l (ZF.modelsKP Z) A S
  obtain_dep ⟨E,ce,de,we⟩ := cd.cut_l Z alg trace sd cut
  exact ⟨E,W,ce,de S sd,we,fun z zs => (ra_cut_iff_l.mp cut z).trans (and_iff_right zs)⟩

end YesMetaZFC.SetTheory.InnerModel
