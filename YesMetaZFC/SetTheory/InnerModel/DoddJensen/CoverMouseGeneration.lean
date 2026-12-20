import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverMouseMove
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateTestGraphs
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateHullDerivation
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSkolemImage

/-! # 有限次移动后的生成性

把原生成段和此前最后一个临界点同时界在 η 以下。原层像由参数像及
原生成段生成。其他元素是像中函数在有限临界点列上的值。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Ideal
universe u
variable {M : Structure.{u}} {ω η s n d X U D T W α L Q G R H : M.Domain}
  (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable (hw : M.IsOmega ω) (lim : M.IsLimitOrdinal η) (we : M.mem ω η)
  (move : Dj_moved_d k ω η s n d X U)
include hw lim we move

private theoremₛ Dj_moved_d.bound_l {ρ} (code : Rd_triple_d s D T W) (re : M.mem ρ η)
    (h : Dj_history_d k D T W α L Q G R H) (na : M.mem n α) :
    ∃ u, M.mem u η ∧ M.mem ω u ∧ M.mem ρ u ∧ ∀ ⦃i x⦄, M.mem i n → Rd_entry_d i x R → M.mem x u := by
  have upper {x y} (xe : M.mem x η) (ye : M.mem y η) :
      ∃ v, M.mem v η ∧ M.mem x v ∧ M.mem y v := by
    rcases lim.1.compare_eq_l Z.1 xe ye with rfl | lt | gt
    · obtain_dep ⟨v,ve,xv⟩ := lim.2.2 x xe
      exact ⟨v,ve,xv,xv⟩
    · obtain_dep ⟨v,ve,yv⟩ := lim.2.2 y ye
      exact ⟨v,ve,(lim.1.mem ve).transitive y yv x lt,yv⟩
    · obtain_dep ⟨v,ve,xv⟩ := lim.2.2 x xe
      exact ⟨v,ve,xv,(lim.1.mem ve).transitive x xv y gt⟩
  obtain_dep ⟨v,ve,wv,rv⟩ := upper we re
  rcases (hw.members_areOrdinals k n move.finite).classify Z.1 with zero | ⟨i,_,step⟩ | ln
  · exact ⟨v,ve,wv,rv,fun j x jn _ => (zero j jn).elim⟩
  · have ki := step.predecessor_mem
    obtain_dep ⟨a,Y,V,_,_,here⟩ := h.at_l (h.diagram.order.ordinal.transitive n na i ki)
    have ae := move.before ki ⟨D,T,W,code,h.iterate_l Z here⟩
    obtain_dep ⟨u,ue,vu,au⟩ := upper ve ae
    have tu := (lim.1.mem ue).transitive
    refine ⟨u,ue,tu v vu ω wv,tu v vu ρ rv,?_⟩
    intro j x jn jx
    rcases (step j).mp jn with ji | eq
    · exact tu a au x (h.index_lt_l Z ji jx here.1)
    · obtain rfl := Z.1.eq_of_same_members j i eq
      exact (h.index_function.2 _ _ _ here.1 jx) ▸ au
  · exact (KP.mem_irrefl_d k n (hw.subset_limitOrdinal k ln n move.finite)).elim

/-- 可把所有额外的有限支撑位置吸收到序数段，保留原来的单个参数像。 -/
theoremₛ Dj_moved_d.generated_l (short : Dj_short_d k ω η s) :
    ∃ u r q, M.mem ω u ∧ M.mem u η ∧ M.mem r η ∧ M.SuccessorOf r u ∧ Dj_gen1_d k ω d X U r q := by
  obtain_dep ⟨D,T,W,_,ρ,p,tag,m,re,_,gen⟩ := short
  obtain_dep ⟨_,_,_,code,a,L,Q,G,R,H,c,S,step,rec',tip⟩ := move.station
  obtain ⟨rfl,rfl,rfl⟩ := rd_triple_injective_l tag code
  have h := (dj_history0_iff_l k).mp rec'
  have na := step.predecessor_mem
  obtain_dep ⟨u,ue,wu,ru,bound⟩ := move.bound_l Z hw lim we tag re h na
  obtain_dep ⟨r,ord,us⟩ := KP.ordinal_successor_l k (lim.1.mem ue)
  have pe := oc_succ_in_lim_l k lim ue us
  have rd := move.above r pe
  obtainₛ z,zero := ⟪∅[M]⟫
  have oz := h.diagram.order.ordinal
  have za := oz.empty_mem_of_nonempty k ⟨n,na⟩ zero
  obtain_dep ⟨e,P,root⟩ := h.root_at_l ⟨n,na⟩ zero
  obtain_dep ⟨f,leg⟩ := h.map_l za na ((oz.compare_eq_l Z.1 za na).imp_right fun t => t.resolve_right (zero n))
  obtain_dep ⟨q,A,β,O,J,B,_,_,_,fin,op,cut,ob,order,seed,hull,range,_⟩ :=
    h.generator_range_l Z hw leg root tip gen
  have src := h.trace_model_l Z m.2.2.1 root
  have dst := h.trace_model_l Z m.2.2.1 tip
  obtain rfl := ra_cut_unique_l Z.1 dst.1 cut
  have st := (h.stages _ _ _ _ _ _ tip).1
  obtain_dep ⟨α,oa,lev⟩ := st.level
  have tx := ja_value_trans_l K lev
  have qx := hull.2.1.1 q (hull.1 q ((seed q).mpr (.inr rfl)))
  obtainₛ E,ins := ⟪r ∪ {q}⟫
  refine ⟨u,r,q,wu,ue,pe,us,rd,fin,op,U,β,O,E,dst.1,ob,order,ins,?_,
    ⟨fun _ h => h,by intros; assumption⟩,?_⟩
  · intro x xe
    exact ((ins x).mp xe).elim (tx r (tx d st.index r rd) x) fun eq => eq.symm ▸ qx
  intro C inc cl
  have old : M.MemberSubset B C := by
    apply hull.2.2 C _ cl
    intro x xj
    exact inc x ((ins x).mpr (((seed x).mp xj).imp_left
      (ord.transitive ρ ((us ρ).mpr (.inl ru)) x)))
  have uc := inc u ((ins u).mpr (.inl us.predecessor_mem))
  have rc x xr := inc x ((ins x).mpr (.inl xr))
  have wc : M.MemberSubset ω C := fun x xw =>
    rc x (ord.transitive ω ((us ω).mpr (.inl wu)) x xw)
  have closed := cl.rud_l Z hw oa lev ob order dst.2 uc
  have arrow := ((h.elementary_l Z).arrows z n f e T W P c X U S leg root.2.2.1 tip.2.2.1 src.2 dst.2).s0_l I
  obtain_dep ⟨b,ob',lt⟩ := (h.stages _ _ _ _ _ _ root).1.level
  intro y yx
  obtain_dep ⟨_,m,mw,D',dt,F,ft,t,F',_,_,ff,seeds,ff',ty⟩ := h.supported_l Z hw zero tip leg yx
  have fc := old F' ((range F').mpr ⟨F,ff'⟩)
  have tuple : Fn0_d m r t := seeds.1.retarget_l fun i v iv => by
    obtain_dep ⟨j,jn,jv⟩ := seeds.2.2 i v iv
    exact (us v).mpr (.inl (bound jn jv))
  have finM : Finite_d I ω m := ⟨m,mw,ZF.exists_inclusionInjection Z I (fun _ h => h)⟩
  have tc := rd_finite_graph_l Z hw closed ⟨u,uc⟩ (fun i hi => wc _ (hw.transitive k m mw i hi))
    rc finM (fn0_function_l k tuple)
  obtain_dep ⟨D'',_,dd⟩ := arrow.inject.1.2.2 D' dt
  have graph := arrow.function_image_l k src.2 dst.2 (ja_value_trans_l K lt) tx
    (ja_value_closed_l K ob' lt).1 dd ff' (fn0_function_l k ff)
  exact cl.apply_l Z hw oa lev dst.2 ob order fc tc graph.1 ty

end YesMetaZFC.SetTheory.InnerModel
