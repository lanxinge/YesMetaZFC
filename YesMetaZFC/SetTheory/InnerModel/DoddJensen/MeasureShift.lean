import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureFiniteGeneration
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureHistorySize
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateCofinalComposition

/-! # 单测度历史的共尾移位

每个目标元素由源函数和有限临界点列生成。包住代表函数的传递集的像
包含整个值域，因而原始箭头共尾。经由任一中间阶段分解即得所有箭头共尾。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K₀" => ZF.models_kpi_l Z

set_predicate Dj_shift_d / dj_shift_m (γ a X U b Y W f) in M using Z, k, Z.1 :=
  ⟪Ra_fin_map0_d(X,U,Y,W,f) ∧ Ra_cofinal_d(Y,f) ∧ rd_entry0_sat_l(a,b,f) ∧
    γ ⊆ a ∧ γ ⊆ b ∧ ∀ x ∈ γ, rd_entry0_sat_l(x,x,f)⟫

namespace Dj_history_d
variable {ω D X U α L Q G K V i j a A N c R b B W d S f : M.Domain}
  (h : Dj_history_d k D X U α L Q G K V)
include h

/-- 源测度已取实际迹时，所有阶段都无需再裁剪谓词。 -/
theoremₛ trace_model_l (ux : M.MemberSubset U X) (si : Dj_at_d Q K V i a A N c R) :
    Dj_stage_model_d I A N c N R := by
  have hi := (h.index_domain i).mpr ⟨a, si.1⟩
  haveₛ⟨_, P, src⟩ := h.stages i a A N c R si
  have sub : M.MemberSubset N A := by
    rcases (h.diagram.order.ordinal.mem hi).classify Z.1 with empty | ⟨t, _, step⟩ | lim
    · obtain ⟨_, rfl, rfl⟩ := fillₛ h.root via []
      exact ux
    · haveₛ⟨q, T, F, v, E, st⟩ := h.at_l (h.diagram.order.ordinal.transitive i hi t step.predecessor_mem)
      haveₛ⟨_, _, _, _, _, _, _, _, _, _, _, pred, _⟩ := h.successor via []
      exact fun x hx => ((pred x).mp hx).1
    · haveₛ⟨_, _, _, _, _, _, _, _, dst, _⟩ := h.limit_access_l Z hi lim si
      exact dst.2.1
  have eq := ra_cut_unique_l Z.1 src.1
    (show Ra_cut_d N A N from ⟨fun x hx => ⟨sub x hx, hx⟩, fun _ _ hx => hx⟩)
  exact eq ▸ src

theoremₛ cofinal_l (hw : M.IsOmega ω) (ij : It_map_d G i j f) (si)
    (sj : Dj_at_d Q K V j b B W d S) : Ra_cofinal_d B f := by
  obtain ⟨hi, hj⟩ := h.diagram.order.bound i j (h.diagram.map_bound_l ij)
  obtainₛ o, zero := ⟪∅[M]⟫
  have ord := h.diagram.order.ordinal
  have ho := ord.empty_mem_of_nonempty k ⟨i, hi⟩ zero
  haveₛ⟨_, _, _, c₀, R₀, so⟩ := h.at_l ho
  obtain ⟨rfl, rfl, rfl⟩ := fillₛ h.root via []
  haveₛ⟨p, op⟩ := h.map_l ho hi ((ord.compare_eq_l Z.1 ho hi).imp_right fun t => t.resolve_right (zero i))
  haveₛ⟨q, oq⟩ := h.map_l ho hj ((ord.compare_eq_l Z.1 ho hj).imp_right fun t => t.resolve_right (zero j))
  haveₛ⟨_, _, lev⟩ := (fillₛ h.stages .. so).1.level
  intro y hy
  haveₛ⟨_, _, _, _, _, F, fx, _, F', _, _, _, _, ff', sy⟩ := h.supported_l via []
  haveₛ⟨T, tx, tr, ft⟩ := ja_transitive_enclosure_l Z lev fx
  chaseₛ [(h.arrow_function_l op so si)] at T as ⟨P, pa, tp⟩
  chaseₛ [(h.arrow_function_l ij si sj)] at P as ⟨H, _, ph⟩
  haveₛ th := h.diagram.comp .. op ij oq T P H tp ph
  exact ⟨P, H, ph, (rd_entry_transitive_l (fillₛ h.trans_image_l via [])
    ((h.mem_iff_l oq ff' th).mp ft) sy).2⟩

theoremₛ shift_l {γ} (hw ux ij si sj) (low : M.MemberSubset γ a) :
    Dj_shift_d Z γ a A N b B W f := by
  have src := h.trace_model_l Z ux si
  have dst := h.trace_model_l Z ux sj
  haveₛ⟨_, _, la⟩ := (h.stages i a A N c R si).1.level
  haveₛ⟨_, _, lb⟩ := (h.stages j b B W d S sj).1.level
  have g := (h.elementary_l Z).arrows i j f c A N R d B W S ij si.2.2.1 sj.2.2.1 src.2 dst.2
  haveₛ ab := h.critical .. ij si.1 sj.1
  have fix x hx := h.fixed_l Z ij si.1 (low x hx)
  exact ⟨(ra_fin_map_iff_l k).mpr ((g.s0_l I).fin_map_l k src.2 dst.2
    (ja_value_trans_l K₀ la) (ja_value_trans_l K₀ lb)), h.cofinal_l Z hw ij si sj, ab, low,
    fun x hx => (h.mem_iff_l ij (fix x hx) ab).mp (low x hx), fix⟩

end Dj_history_d

namespace Dj_shift_d
variable {γ a X U b Y V c T W f g : M.Domain}

theoremₛ comp_l (lx : Ra_level_d U X) (u : Dj_shift_d Z γ a X U b Y V f) (v : Dj_shift_d Z γ b Y V c T W g) :
    ∃ h, Dj_shift_d Z γ a X U c T W h ∧
      ∀ x y z, Rd_entry_d x y f → Rd_entry_d y z g → Rd_entry_d x z h := by
  have p := (ra_fin_map_iff_l k).mp u.1
  have q := (ra_fin_map_iff_l k).mp v.1
  haveₛ⟨h, m, leg⟩ := p.comp_l Z q
  refine ⟨h, ⟨(ra_fin_map_iff_l k).mpr m, ?_, leg a b c u.2.2.1 v.2.2.1, u.2.2.2.1,
    v.2.2.2.2.1, fun x hx => leg x x x (u.2.2.2.2.2 x hx) (v.2.2.2.2.2 x hx)⟩, leg⟩
  exact p.composite_cofinal_l Z (lx.closed_l K₀).1 u.2.1 q v.2.1 m leg

end Dj_shift_d
end YesMetaZFC.SetTheory.InnerModel
