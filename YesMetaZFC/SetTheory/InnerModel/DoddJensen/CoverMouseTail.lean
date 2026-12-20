import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureClass
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureInitial
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureShift
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateUnion

/-! # 临界序列决定的测度迹与首个失败界

对任意集合长度的列，只在当前 Jensen 层中按尾段判定测度。
若这个判定在所有含端点的层上都给出正规阶段，则并类有可测基数。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω ξ c d a b X Y U V F : M.Domain}

/-- 对实际递增序列，j ∉ i 表示 j 不早于 i。 -/
set_predicate Dj_eventual_d / dj_eventual_m (ξ c d x) in M :=
  ⟪x ⊆ d ∧ ∃ i ∈ ξ, ∀ j ∈ ξ, j ∉ i → ∃ y ∈ x, rd_entry0_sat_l(j,y,c)⟫

theoremₛ dj_eventual_delta_l {n} (ξ c d x : Term n) : (dj_eventual_m ξ c d x).IsDelta0 :=
  .conj (.atom ..) (.existsMem _ (.forallMem _ (.imp (.neg (.mem ..))
    (.existsMem _ (rd_entry0_delta_l ..)))))

variable (k : M.Models KP) in
set_predicate Dj_tail_level_d / dj_tail_level_m (ξ c d a X U) in M using k,k.1 :=
  ⟪KP.ord0_sat_l(a) ∧ Ja_value_d(U,a,X) ∧ U ⊆ X ∧
    ∀ x ∈ X, x ∈ U ↔ Dj_eventual_d(ξ,c,d,x)⟫

variable (k : M.Models KP) in
set_predicate Dj_tail_rules_d / dj_tail_rules_m (ω) in M using k,k.1 :=
  ⟪∀ ξ c d, KP.ord0_sat_l(d) → ω ∈ d →
    (∀ a, KP.ord0_sat_l(a) → ∃ X U, Dj_tail_level_d(ξ,c,d,a,X,U)) ∧
    ∃ b Y V, Dj_tail_level_d(ξ,c,d,b,Y,V) ∧ d ∈ Y ∧ ¬ Dj_stage0_d(d,Y,V)⟫

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

include Z in
theoremₛ dj_tail_filter_l (ξ c d : M.Domain) : ∃ F, ∀ x, M.mem x F ↔ Dj_eventual_d ξ c d x := by
  obtainₛ P,pow := ⟪𝒫(d)⟫
  obtainₛ F,read := ⟪x ∈ P | Dj_eventual_d(ξ,c,d,x)⟫
  exact ⟨F,fun x => (read x).trans ⟨And.right,fun h => ⟨(pow x).mpr h.1,h⟩⟩⟩

include Z in
theoremₛ Dj_tail_level_d.trace_l (f : ∀ x, M.mem x F ↔ Dj_eventual_d ξ c d x)
    (h : Dj_tail_level_d ξ c d a X U) : Ja_value_d F a X ∧ Ra_cut_d F X U := by
  have read x hx := (h.2.2.2 x hx).trans (f x).symm
  exact ⟨ja_value_congr_l K h.1 h.2.1 read,
    fun x xu => ⟨h.2.2.1 x xu,(read x (h.2.2.1 x xu)).mp xu⟩,fun x xx => (read x xx).mpr⟩

theoremₛ dj_tail_rules_l (hw : M.IsOmega ω) (no : ¬ Im_measurable_d Z) : Dj_tail_rules_d ω := by
  intro ξ c d od wd
  obtain_dep ⟨F,f⟩ := dj_tail_filter_l Z ξ c d
  have level {a Y V} (oa : M.IsOrdinal a) (ly : Ja_value_d F a Y) (cut : Ra_cut_d F Y V) :
      Dj_tail_level_d ξ c d a Y V :=
    ⟨oa,ja_value_trace_l K oa ly cut,fun x xv => (cut.1 x xv).1,fun x xy =>
      ((ra_cut_iff_l.mp cut x).trans (and_iff_right xy)).trans (f x)⟩
  constructor
  · intro a oa
    obtain_dep ⟨X,lx⟩ := ja_value_exists_l K F a
    obtain_dep ⟨U,cut⟩ := ra_cut_exists_l k F X
    exact ⟨X,U,level oa lx cut⟩
  apply Classical.byContradiction
  intro all
  obtain_dep ⟨V,mem,trace,_⟩ := ja_union_trace_l Z F
  have total : Dj_total_d d F V := by
    refine ⟨ja_member_ordinal_l Z F od,mem,?_⟩
    intro b Y ob ly dy vy
    have cut : Ra_cut_d F Y V :=
      ⟨fun x xv => ⟨ja_value_trans_l K ly V vy x xv,((trace x).mp xv).1⟩,
        fun x xy xf => (trace x).mpr ⟨xf,b,Y,ob,ly,xy⟩⟩
    exact dj_stage0_iff_l.mp (Classical.byContradiction fun fail => all ⟨b,Y,V,level ob ly cut,dy,fail⟩)
  exact no (total.inner_l Z hw wd)

include Z in
/-- 只要用同一列计算，低层带实际迹就是高层的初段。 -/
theoremₛ Dj_tail_level_d.initial_l (low : Dj_tail_level_d ξ c d a X U)
    (high : Dj_tail_level_d ξ c d b Y V) (ab : M.MemberSubset a b) : Dj_initial_d X U Y V := by
  obtain_dep ⟨F,f⟩ := dj_tail_filter_l Z ξ c d
  have l := low.trace_l Z f
  have h := high.trace_l Z f
  exact dj_initial_of_cut_l Z low.1 high.1 ab l.1 h.1 l.2 h.2

theoremₛ Dj_history_d.tail_level_l {D T W α L Q G R H e S}
    (h : Dj_history_d k D T W α L Q G R H) (sub : M.MemberSubset W T)
    (lim : M.IsLimitOrdinal ξ) (tip : Dj_at_d Q R H ξ d X U e S)
    (cut : M.IsRestrictionOf I c R ξ) : ∃ a, Dj_tail_level_d ξ c d a X U := by
  have st := (h.stages _ _ _ _ _ _ tip).1
  obtain_dep ⟨a,oa,lev⟩ := st.level
  have high := h.diagram.order.ordinal.transitive ξ ((h.index_domain ξ).mpr ⟨d,tip.1⟩)
  refine ⟨a,oa,lev,(h.trace_model_l Z sub tip).2.2.1,?_⟩
  intro x xx
  by_cases xd : M.MemberSubset x d
  case neg => exact iff_of_false (fun xu => xd (st.ultra.base.bounds x xu)) (fun q => xd q.1)
  obtain_dep ⟨i,ix,tail⟩ := h.limit_measure_tail_l Z lim tip xx xd
  constructor
  · intro xu
    refine ⟨xd,i,ix,?_⟩
    intro j jx ji
    obtain_dep ⟨y,jy⟩ := (h.index_domain j).mp (high j jx)
    have le := (lim.1.compare_eq_l Z.1 ix jx).imp_right fun r => r.resolve_right ji
    exact ⟨y,(tail j y jx le jy).mp xu,(cut.2 j y).mpr ⟨jx,jy⟩⟩
  · rintro ⟨_,j,jx,yes⟩
    have meet t (tx : M.mem t ξ) (le : i = t ∨ M.mem i t) (tj : ¬ M.mem t j) : M.mem x U := by
      obtain_dep ⟨y,yx,ty⟩ := yes t tx tj
      exact (tail t y tx le ((cut.2 t y).mp ty).2).mpr yx
    rcases lim.1.compare_eq_l Z.1 ix jx with eq | ij | ji
    · exact meet j jx (.inl eq) (KP.mem_irrefl_d k j)
    · exact meet j jx (.inr ij) (KP.mem_irrefl_d k j)
    · exact meet i ix (.inl rfl) (fun ij => KP.mem_irrefl_d k i ((lim.1.mem ix).transitive j ji i ij))

end YesMetaZFC.SetTheory.InnerModel
