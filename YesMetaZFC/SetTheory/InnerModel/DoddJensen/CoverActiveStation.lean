import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverActiveOrderType
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverActiveSpanImage
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverMouseCatalog

/-! # 可数坍塌列由第 ω 站的一个参数决定

把根到高站的迭代箭头分解为经过第 ω 站的两段。缺口前驱和见证均来自根，
所以第二段的值域包含运算所需的全部数据。第二段固定此前每个临界点
以及它的全部前驱，因而保持所计算的序型。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω η B d X U θ T V W Y P n i b R S N A J : M.Domain}
  (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

theoremₛ Ra_mspan_d.restrict_l {s q c H} (h : Ra_mspan_d W P n s q N i H)
    (cut : M.IsRestrictionOf I c N i) : Ra_mspan_d W P n s q c i H := by
  refine ⟨⟨h.1.1,h.1.2.1,fun j ji z jz => h.1.2.2 _ ji _ ((cut.2 _ _).mp jz).2⟩,h.2.1,?_⟩
  intro A seed cl
  exact h.2.2 _ ⟨seed.1,seed.2.1,fun j ji z jz => seed.2.2 _ ji _ ((cut.2 j z).mpr ⟨ji,jz⟩)⟩ cl

theoremₛ Dj_reduced_m.catalog_l {h : Dj_marked_m k ω η B d X U θ T V W Y P n}
    (r : Dj_reduced_m h ω) (gap : Dj_active_gap_d η B d X U b R S) :
    ∃ a A J N p C, Dj_omega_column_d k ω d X U a A J N ∧ M.mem p A ∧
      Dj_catalog_d ω a A J N p C ∧ Dj_enum_seq_d ω N C r.c := by
  let u := h.r
  have m := u.history
  have ta := u.length.predecessor_mem
  have wt := h.low ω (h.height.transitive _ h.mark.small _ h.mark.naturals)
  have wa := m.diagram.order.ordinal.transitive θ ta ω wt
  obtain_dep ⟨a,A,J,c,L,here⟩ := m.at_l wa
  have st := (m.stages _ _ _ _ _ _ here).1
  obtain_dep ⟨_,oa,lev⟩ := st.level
  have tr := ja_value_trans_l K lev
  have inA := tr a st.index
  obtain_dep ⟨f,wf⟩ := m.map_l wa ta (.inr wt)
  have src := m.trace_model_l Z h.sub here
  have dst := m.trace_model_l Z h.sub u.tip
  have g := (m.elementary_l Z).arrows ω θ f c A J L u.l T V u.S wf here.2.2.1 u.tip.2.2.1 src.2 dst.2
  have map : Dj_base_d k a A J θ T V f :=
    ⟨st.level,((u.leg_l Z).base_l Z h.sub).1.trans,⟨c,L,u.l,u.S,src.2,dst.2,g.s0_l I⟩,
      m.critical _ _ _ _ _ wf here.1 u.tip.1⟩
  -- 第 ω 站包含所有较早临界点，后续迭代逐点固定它们。
  let D := u.N
  obtainₛ N,cut := ⟪D ↾ ω⟫ using I
  have iz {i z} (e : Rd_entry_d i z N) := ((u.res.2 i z).mp ((cut.2 _ _).mp e).2).2
  have low i (iw : M.mem i ω) z (e : Rd_entry_d i z N) := m.index_lt_l Z iw (iz e) here.1
  have fn := fn0_of_function_l k (cut.isSetFunctionFromTo (fn0_function_l k u.column) r.length)
  have col : Dj_omega_column_d k ω d X U a A J N := by
    refine ⟨m.iterate_l Z here,fn.retarget_l (fun i z e => low i (fn.bound_l e).1 z e),?_⟩
    intro i iw
    obtain_dep ⟨z,_,e⟩ := fn.2.1 i iw
    obtain_dep ⟨Y,V,_,_,atI⟩ := m.at_index_l (iz e)
    exact ⟨z,low i iw _ e,e,Y,V,m.iterate_l Z atI⟩
  have oa' := (m.index_domain u.o).mpr ⟨d,u.root.1⟩
  have ow := (m.diagram.order.ordinal.compare_eq_l Z.1 oa' wa).imp_right fun h => h.resolve_right (u.empty ω)
  obtain_dep ⟨v,ov⟩ := m.map_l oa' wa ow
  have lift {x y} (xy : Rd_entry_d x y u.f) : ∃ z, M.mem z A ∧ Rd_entry_d z y f := by
    obtain_dep ⟨z,za,xz⟩ := (m.arrow_function_l ov u.root here).2.2 x
      ((m.arrow_function_l u.leg u.root u.tip).input_mem_of_pairMember xy)
    obtain_dep ⟨w,_,zw⟩ := g.inject.1.2.2 z za
    have xw := m.diagram.comp _ _ _ _ _ _ ov wf u.leg x z w xz zw
    exact ⟨z,za,(m.arrow_function_l u.leg u.root u.tip).1.2 _ _ _ xw xy ▸ zw⟩
  obtain_dep ⟨W₀,wa',ww⟩ := lift ((u.leg_l Z).gap_l Z h.sub h.above gap h.gap).2
  obtain_dep ⟨_,pq⟩ := h.root
  obtain_dep ⟨q,qa,qq⟩ := lift pq
  obtain ⟨p⟩ := map.program_copy_l Z ww h.t
  have sa : M.mem h.s a := (m.mem_iff_l ov
    (m.fixed_l Z ov u.root.1 (h.above _ h.mark.small)) (m.critical _ _ _ _ _ ov u.root.1 here.1)).mp
      (h.above _ h.mark.small)
  have sb := st.ordinal.transitive h.s sa
  have na := sb n (h.naturals_l Z _ h.degree)
  obtain_dep ⟨C,hc,same⟩ := p.span_l Z (r.span.restrict_l Z cut)
    (fun x xa => m.fixed_l Z wf here.1 xa) sb qq low
  obtain_dep ⟨t,ha,pack⟩ := dj_catalog_pack_l Z (ja_value_closed_l K oa lev).1 wa'
    (g.inject.1.input_mem_of_pairMember p.order) (g.inject.1.input_mem_of_pairMember p.eval)
    (inA _ na) (inA _ sa) qa p.ops hc
  refine ⟨a,A,J,N,t,C,col,ha,pack,?_⟩
  intro i iw
  obtain_dep ⟨z,za,iz⟩ := col.2.1.2.1 i iw
  obtain_dep ⟨x,_,ix⟩ := r.column.2.1 i iw
  obtain_dep ⟨e,enum⟩ := r.enum_l Z ix ((cut.2 i z).mp iz).2
  exact ⟨z,x,e,iz,ix,enum.congr_l fun w wz => (same w (st.ordinal.transitive _ za _ wz)).symm⟩

end YesMetaZFC.SetTheory.InnerModel
