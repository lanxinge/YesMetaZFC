import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverPredicateReindex
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateTestPointwise

/-! # 高阶提升用到的实际代表函数

在首个检测等级的前一级取全部有限项。只把它们在低序数上的限制图收为
代表，不假定这些图属于前驱层。重标由低层投影与原项复合得到。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω R η L a X Y N r v D p f : M.Domain}

/-- 低层映射、实际最小等级及其前一级的统一求值。 -/
structure Dj_test_m (k : M.Models KP) (ω R η L a X Y N r : M.Domain) extends
    Dj_gap_map_d k ω R η L a X Y N r where
  c : M.Domain
  P : M.Domain
  β : M.Domain
  O : M.Domain
  n : M.Domain
  G : M.Domain
  H : M.Domain
  m : M.Domain
  S : M.Domain
  T : M.Domain
  Ξ : M.Domain
  model : Spred_d (kp_pair_l k) c X R P
  index : M.IsOrdinal β
  order : Ra_order_value_d R β X O
  degree : Ra_degree_d k ω R X O η L n G H
  next : M.SuccessorOf n m
  grade : Ra_grade_d k ω R X O m S T
  jump : Ra_jump_d k X O T G
  stock : Ra_stock_d k X Y S Ξ

namespace Dj_test_m
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable (h : Dj_test_m k ω R η L a X Y N r)
include h

theoremₛ base_l : Ra_base_d X := ja_base_l K h.ordinal h.level h.model.1.2.1

theoremₛ low_l (ve : M.mem v η) : M.mem v X :=
  ja_value_ordinals_l K h.ordinal h.level v (h.above v ve)

theoremₛ term_l (gb : M.mem f h.Ξ) :
    ∃ p, M.mem p X ∧ ∀ i y, Rd_entry_d i y f → Ra_tm_d k X h.S p i y :=
  ((h.stock f).mp gb).2

theoremₛ admit_l (ve : M.mem v η) (fx : M.mem f X) (fn : Fn0_d v X f) : M.mem f h.Ξ :=
  (h.stock f).mpr ⟨(ja_step_spec_l K h.step).2.1 f fx,h.grade.apply_l Z h.omega h.ordinal h.level
    h.index h.order h.model (h.low_l Z ve) fx fn⟩

theoremₛ extend_l (ve : M.mem v η) (px : M.mem p X) :
    ∃ f, M.mem f h.Ξ ∧ Fn0_d v X f ∧ ∀ i y, Rd_entry_d i y f → Ra_tm_d k X h.S p i y := by
  have cut := ra_cut_iff_l.mpr fun x => (and_iff_right_of_imp (h.model.2.1 x)).symm
  have ty := (h.grade.mem_l Z h.omega h.ordinal h.level h.model h.step cut h.index h.order).2
  exact h.stock.extend_l Z h.ordinal h.level h.step (h.base_l Z) h.grade.unfold_l.2.1 ty (h.low_l Z ve) px

theoremₛ pool_l (v : M.Domain) : ∃ D, ∀ f, M.mem f D ↔ Fn0_d v X f ∧ M.mem f h.Ξ := by
  let Ξ := h.Ξ
  obtainₛ D,read := ⟪f ∈ Ξ | fn0_sat_l(v,X,f)⟫
  exact ⟨D,fun f => (read f).trans and_comm⟩

variable (ve : M.mem v η) (pool : ∀ f, M.mem f D ↔ Fn0_d v X f ∧ M.mem f h.Ξ)
include ve pool

/-- 代表的取值方程在整个新界上成立。 -/
theoremₛ realize_l (px : M.mem p X) :
    ∃ f, M.mem f D ∧ ∀ i, M.mem i v → ∀ y, Rd_entry_d i y f ↔ Ra_tm_d k X h.S p i y := by
  obtain_dep ⟨g,ga,gn,val⟩ := h.extend_l Z ve px
  refine ⟨g,(pool g).mpr ⟨gn,ga⟩,fun i iv y => ⟨val i y,fun run => ?_⟩⟩
  obtain_dep ⟨z,_,iz⟩ := gn.2.1 i iv
  have t := h.base_l Z
  exact (val i z iz).unique_l Z t.trans t.closed h.grade.functions_l.1 run ▸ iz

theoremₛ pad_l {u} (uv : M.mem u v) (fa : M.mem f h.Ξ) (fn : Fn0_d u X f) :
    ∃ g, M.mem g D ∧ ∀ ⦃i z⦄, Rd_entry_d i z f → Rd_entry_d i z g := by
  obtain_dep ⟨_,px,read⟩ := h.term_l Z fa
  obtain_dep ⟨g,gd,val⟩ := h.realize_l Z ve pool px
  have sub := ((h.limit_l Z).1.mem ve).transitive u uv
  exact ⟨g,gd,fun i z iz => (val i (sub i (fn.bound_l iz).1) z).mpr (read i z iz)⟩

theoremₛ project_l : Dj_projectable_d v L X D := by
  intro g f gl gn fd
  have t := h.base_l Z
  have gx := ja_value_mono_l K h.above h.source h.level g gl
  have vx := h.low_l Z ve
  obtain_dep ⟨p,px,read⟩ := h.grade.apply_l Z h.omega h.ordinal h.level h.index h.order h.model vx gx
    (gn.mono_target_l (t.trans _ vx))
  obtain ⟨fn,fa⟩ := (pool f).mp fd
  obtain_dep ⟨q,qx,run⟩ := h.term_l Z fa
  obtain_dep ⟨z,zx,comp⟩ := t.comp_l k px qx
  obtain_dep ⟨s,sd,val⟩ := h.realize_l Z ve pool zx
  refine ⟨s,sd,((pool s).mp sd).1,fun i iv => ?_⟩
  obtain_dep ⟨l,lv,il⟩ := gn.2.1 i iv
  obtain_dep ⟨x,xx,lx⟩ := fn.2.1 l lv
  exact ⟨l,lv,x,xx,il,lx,(val _ iv _).mpr (comp (read i l il) (run l x lx))⟩

end Dj_test_m
end YesMetaZFC.SetTheory.InnerModel
