import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureComparison
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureRegularity
import YesMetaZFC.SetTheory.Ideal.ClubNormal
import YesMetaZFC.SetTheory.Ideal.Nonstationary

/-! # 极限迭代的闭无界滤子迹

较早临界点组成实际的连续共尾序列，故其值域闭无界。当极限临界点是
正则不可数基数时，极限测度恰是背景闭无界滤子在目标 Jensen 层上的迹。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Ideal LargeCardinal
universe u
variable {M : Structure.{u}}

theorem Dj_history_d.critical_sequence_l (Z : M.Models ZF)
    {D X U α L Q G K V j b : M.Domain} (h : Dj_history_d (ZF.modelsKP Z) D X U α L Q G K V)
    (lim : M.IsLimitOrdinal j) (jb : Rd_entry_d j b K) :
    let I := kp_pair_l (ZF.modelsKP Z)
    ∃ f C, M.IsCofinalOrdinalSequence I f j b ∧ M.IsContinuousOrdinalSequence I f j ∧ M.IsRangeOf I C f ∧
      ∀ x, M.mem x C ↔ ∃ i, M.mem i j ∧ Rd_entry_d i x K := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  have hj := (h.index_domain j).mpr ⟨b,jb⟩
  obtain_dep ⟨Y,W,d,S,sj⟩ := h.at_index_l jb
  have st := (h.stages j b Y W d S sj).1
  obtain_dep ⟨f,res⟩ := ZF.exists_restriction Z I K j
  have fn := res.isSetFunction h.index_function
  have dom := res.isDomainOf h.index_domain (h.diagram.order.ordinal.transitive j hj)
  obtain_dep ⟨C,ran⟩ := ZF.exists_range_of_setFunction Z I fn dom
  have read x : M.mem x C ↔ ∃ i, M.mem i j ∧ Rd_entry_d i x K :=
    (ran x).trans (exists_congr fun i => res.2 i x)
  have ord : M.IsOrdinalValuedSequence I f j :=
    ⟨⟨lim.1,fn,dom⟩,fun i hi x ix => st.ordinal.mem (h.index_lt_l Z hi ((res.2 i x).mp ix).2 jb)⟩
  have inc : M.IsIncreasingOrdinalSequence I f j :=
    ⟨ord,fun i _ t _ it x y ix ty => h.index_lt_l Z it ((res.2 i x).mp ix).2 ((res.2 t y).mp ty).2⟩
  have union x : M.mem x b ↔ ∃ y, M.mem y C ∧ M.mem x y := (h.index_limit_l Z lim jb x).trans
    ⟨fun ⟨i,y,hi,iy,xy⟩ => ⟨y,(read y).mpr ⟨i,hi,iy⟩,xy⟩,
      fun ⟨y,yC,xy⟩ => ((read y).mp yC).imp fun i hi => ⟨y,hi.1,hi.2,xy⟩⟩
  have cof : M.IsCofinalOrdinalSequence I f j b :=
    ⟨st.limit_l,inc,⟨st.ordinal,ord,C,ran,union⟩,
      fun i hi x ix => h.index_lt_l Z hi ((res.2 i x).mp ix).2 jb⟩
  have norm : M.IsContinuousOrdinalSequence I f j := by
    refine ⟨ord,?_⟩
    intro i hi a ha
    obtain_dep ⟨g,r⟩ := ZF.exists_restriction Z I f i
    obtain_dep ⟨T,ranT⟩ := ZF.exists_range_of_setFunction Z I (r.isSetFunction fn)
      (r.isDomainOf dom (lim.1.transitive i hi))
    have mem y : M.mem y T ↔ ∃ t, M.mem t i ∧ Rd_entry_d t y K :=
      (ranT y).trans (exists_congr fun t => (r.2 t y).trans
        ((and_congr_right fun _ => res.2 t y).trans ⟨fun p => ⟨p.1,p.2.2⟩,
          fun p => ⟨p.1,lim.1.transitive i hi t p.1,p.2⟩⟩))
    refine ⟨g,T,r,ranT,fun x => (h.index_limit_l Z ha.1 ((res.2 i a).mp ha.2).2 x).trans ?_⟩
    exact ⟨fun ⟨t,y,ht,ty,xy⟩ => ⟨y,(mem y).mpr ⟨t,ht,ty⟩,xy⟩,
      fun ⟨y,hy,xy⟩ => ((mem y).mp hy).imp fun t ht => ⟨y,ht.1,ht.2,xy⟩⟩
  exact ⟨f,C,cof,norm,ran,read⟩

theorem Dj_history_d.club_trace_l (Z : M.Models ZF)
    {ω D X U α L Q G K V j b Y W d S F : M.Domain}
    (h : Dj_history_d (ZF.modelsKP Z) D X U α L Q G K V)
    (hw : M.IsOmega ω) (wb : M.mem ω b) (reg : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP Z)) b)
    (lim : M.IsLimitOrdinal j) (sj : Dj_at_d Q K V j b Y W d S) (Fcl : Oc_club_filter_d b F) :
    Ra_cut_d F Y W := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  obtain_dep ⟨_,C,cof,norm,ran,read⟩ := h.critical_sequence_l Z lim sj.1
  have hC := oc_normal_range_club_l I Z cof norm ran
  have hj := (h.index_domain j).mpr ⟨b,sj.1⟩
  obtain_dep ⟨_,_,_,_,_,_,_,_,model,_⟩ := h.limit_access_l Z hj lim sj
  have st := (h.stages j b Y W d S sj).1
  have measured {A} (AY : M.mem A Y) (sub : M.MemberSubset A b) : M.mem A W ↔ M.mem A F := by
    obtain_dep ⟨i,hi,tail⟩ := h.limit_measure_tail_l Z lim sj AY sub
    obtain_dep ⟨a,ia⟩ := (h.index_domain i).mp (h.diagram.order.ordinal.transitive j hj i hi)
    obtain_dep ⟨B,hB,sB⟩ := oc_tail_club_l k st.limit_l (h.index_lt_l Z hi ia sj.1)
    obtain_dep ⟨T,hT,sT⟩ := oc_inter_club_l I Z hw wb reg hC hB
    have test x (xT : M.mem x T) : M.mem A W ↔ M.mem x A := by
      obtain ⟨xC,xB⟩ := (sT x).mp xT
      obtain_dep ⟨t,ht,tx⟩ := (read x).mp xC
      have ax := ((sB x).mp xB).2
      have le : i = t ∨ M.mem i t := by
        rcases lim.1.compare_eq_l Z.1 hi ht with eq | it | ti
        · exact .inl eq
        · exact .inr it
        · exact (KP.mem_irrefl_d k x ((st.ordinal.mem (hC.1.1 x xC)).transitive a ax x (h.index_lt_l Z ti tx ia))).elim
      balance [tail]
    refine ⟨fun h => (Fcl A).mpr ⟨sub,T,hT,fun x hx => (test x hx).mp h⟩,?_⟩
    intro hF
    obtain_dep ⟨_,B',hB',sub'⟩ := (Fcl A).mp hF
    obtain_dep ⟨P,hP,sP⟩ := oc_inter_club_l I Z hw wb reg hT hB'
    obtain_dep ⟨x,xP,_⟩ := hP.2 ω wb
    exact (test x ((sP x).mp xP).1).mpr (sub' x ((sP x).mp xP).2)
  refine ra_cut_iff_l.mpr fun A => ⟨?_,?_⟩
  · intro AW
    have AY := model.2.1 A AW
    exact ⟨AY,(measured AY (st.ultra.base.bounds A AW)).mp AW⟩
  · rintro ⟨AY,AF⟩
    exact (measured AY ((Fcl A).mp AF).1).mpr AF

/-- 比较阶段的载体可以用背景闭无界滤子直接重建。 -/
theorem Dj_iterate_d.club_level_l (Z : M.Models ZF) {ω D X U j b Y W F : M.Domain}
    (p : Dj_iterate_d (ZF.modelsKP Z) D X U j b Y W)
    (hw : M.IsOmega ω) (wb : M.mem ω b) (reg : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP Z)) b)
    (lim : M.IsLimitOrdinal j) (Fcl : Oc_club_filter_d b F) :
    Ra_cut_d F Y W ∧ Ra_level_d F Y := by
  let k := ZF.modelsKP Z
  obtain_dep ⟨α,L,Q,G,K,V,d,S,_,rec,sj⟩ := p
  have h := (dj_history0_iff_l k).mp rec
  have cut := h.club_trace_l Z hw wb reg lim sj Fcl
  obtain_dep ⟨a,oa,hy⟩ := (h.stages j b Y W d S sj).1.level
  exact ⟨cut,a,oa,ja_value_congr_l (ZF.models_kpi_l Z) oa hy (fun x hx =>
    ⟨fun h => (cut.1 x h).2,cut.2 x hx⟩)⟩

end YesMetaZFC.SetTheory.InnerModel
