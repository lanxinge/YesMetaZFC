import YesMetaZFC.Model.SetTheory.Embedding.FiniteArrowCheck
import YesMetaZFC.Model.SetTheory.Internal.FiniteRecordBounded
import YesMetaZFC.Model.SetTheory.ReducedPower.SourceModelCheck
import YesMetaZFC.SetTheory.Card.CountablePair
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.MapBounded

/-! # 原迭代图全部过渡箭头的有界档案 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}}

variable (kp : M.Models KP) in
set_predicate Il_history_arrow0_d / il_history_arrow0_m (S ω L C α Q G r p) in M using kp, kp.1 :=
  ⟪∃ i ∈ S, ∃ j ∈ S, ∃ c ∈ S, ∃ X ∈ S, ∃ R ∈ S, ∃ d ∈ S, ∃ Y ∈ S, ∃ V ∈ S,
    ∃ f ∈ S, ∃ J ∈ S, ∃ K ∈ S, ∃ F ∈ S, ∃ U ∈ S,
    rt_tuple0_sat_l(rowₛ[i,j,c,X,R,d,Y,V,f,J,K,F,U] ,p) ∧
    i ∈ α ∧ j ∈ α ∧ kpair0_sat_l(r,i,j) ∧ rd_entry0_sat_l(i,c,Q) ∧ rd_entry0_sat_l(j,d,Q) ∧
    Smdl0_d(c,X,R) ∧ Smdl0_d(d,Y,V) ∧ rd_entry0_sat_l(r,f,G) ∧ Sft_arrow_d(ω,L,C,X,R,Y,V,f,J,K,F,U)⟫

theorem il_history_arrow0_delta_l {n} (S ω L C α Q G r p : Term n) :
    (il_history_arrow0_m S ω L C α Q G r p).IsDelta0 := by
  iterate 13 apply Formula.IsDelta0.existsMem
  exact .conj (rt_tuple0_delta_l ..) (.conj (.mem _ _) (.conj (.mem _ _) (.conj (kpair0_delta_l ..)
    (.conj (rd_entry0_delta_l ..) (.conj (rd_entry0_delta_l ..) (.conj (smdl0_delta_l ..)
    (.conj (smdl0_delta_l ..) (.conj (rd_entry0_delta_l ..) (sft_arrow_delta_l ..)))))))))

variable (kp : M.Models KP) in
set_predicate Il_history_arrows0_d / il_history_arrows0_m (S ω L C α T Q G W A) in M using kp, kp.1 :=
  ⟪Fn0_d(T,W,A) ∧ W ⊆ S ∧
    ∀ r ∈ T, ∀ p ∈ W, rd_entry0_sat_l(r,p,A) → Il_history_arrow0_d(S,ω,L,C,α,Q,G,r,p)⟫

theorem il_history_arrows0_delta_l {n} (S ω L C α T Q G W A : Term n) :
    (il_history_arrows0_m S ω L C α T Q G W A).IsDelta0 :=
  .conj (fn0_delta_l ..) (.conj (.atom _ _ _) (.forallMem _ (.forallMem _
    (.imp (rd_entry0_delta_l ..) (il_history_arrow0_delta_l ..)))))

variable (ZC : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l ZC
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l ZC)
local_alias "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))

/-- 每条原箭头都取得实际档案，包括跨越极限的箭头。档案由同一原图的边集编号；
    任意包含档案值域的传递支撑都能检验同一张表。 -/
theorem il_history_arrows_collect_l {ω L C α T Q G : M.Domain}
    (hw : M.IsOmega ω) (diag : It_diagram_d I ω α T Q G) (codes : Scode_d I ω C) :
    ∃ W A, M.IsRangeOf I W A ∧ M.IsSetFunctionFromTo I A T W ∧
      ∀ S, M.TransitiveSet S → M.MemberSubset W S → Il_history_arrows0_d kp S ω L C α T Q G W A := by
  let ρ : Env M 6 := ⟨fun i => [ω,L,C,α,Q,G].get i,fun _ => ω⟩
  let φ : BinarySchema 6 := {
    code := closedₛ .existsE (il_history_arrow0_m .newest (.bound 3) (.bound 4) (.bound 5) (.bound 6)
      (.bound 7) (.bound 8) (.bound 2) (.bound 1)) }
  have spec r p : φ.denote ρ r p ↔ ∃ S, Il_history_arrow0_d kp S ω L C α Q G r p := by
    simp only [φ,schema_eval,Formula.satisfies_exists_iff,il_history_arrow0_sat_l kp]
    rfl
  have total r (rT : M.mem r T) : ∃ p, φ.denote ρ r p := by
    obtain_dep ⟨i,j,rᵢ⟩ := diag.order.relation r rT
    have ⟨iα,jα⟩ := diag.order.bound i j ⟨r,rᵢ,rT⟩
    obtain_dep ⟨c,X,R,ic,src⟩ := diag.model_l Z iα
    obtain_dep ⟨d,Y,V,jd,dst⟩ := diag.model_l Z jα
    obtain_dep ⟨f,rf⟩ := (diag.map_domain r).mp rT
    have map := diag.elementary i j f c X R d Y V ⟨r,rᵢ,rf⟩ ic jd src dst
    obtain_dep ⟨J,K,F,U,test⟩ := smap_chart_exists_l Z hw (L := L) codes src dst map
    let w : Fin 13 → M.Domain := fun k => [i,j,c,X,R,d,Y,V,f,J,K,F,U].get k
    obtain_dep ⟨p,tuple⟩ := rt_tuple_exists_l kp w
    obtain_dep ⟨s,sing⟩ := KP.exists_singleton kp p
    obtain_dep ⟨S,tc⟩ := ZF.tc_exists_l I Z s
    have cols := Rt_tuple_d.members_l (k := 12) (v := w) tuple tc.1 (tc.1 s tc.2.1 p ((sing p).mpr rfl))
    exact ⟨p,(spec r p).mpr ⟨S,i,cols 0,j,cols 1,c,cols 2,X,cols 3,R,cols 4,d,cols 5,Y,cols 6,
      V,cols 7,f,cols 8,J,cols 9,K,cols 10,F,cols 11,U,cols 12,tuple,iα,jα,rᵢ,ic,jd,
      (smdl0_iff_l kp).mpr src,(smdl0_iff_l kp).mpr dst,rf,test⟩⟩
  obtain_dep ⟨B,collect⟩ := ZF.collection_exists_d Z φ ρ T total
  obtain_dep ⟨A,fn,read⟩ := ZFC.uniformize_formula_l I ZC φ ρ (X := T) (Y := B) collect
  obtain_dep ⟨W,ran⟩ := ZF.exists_range_of_setFunction Z I fn.1 fn.2.1
  have fs : M.IsSetFunctionFromTo I A T W := ⟨fn.1,fn.2.1,fun r rT => by
    obtain_dep ⟨p,_,rp⟩ := fn.2.2 r rT
    exact ⟨p,(ran p).mpr ⟨r,rp⟩,rp⟩⟩
  refine ⟨W,A,ran,fs,fun S tr inc => ⟨fn0_of_function_l kp fs,inc,fun r _ p pW rp => ?_⟩⟩
  obtain_dep ⟨S₀,i,_,j,_,c,_,X,_,R,_,d,_,Y,_,V,_,f,_,J,_,K,_,F,_,U,_,tuple,rest⟩ := (spec r p).mp (read r p rp)
  have cols := Rt_tuple_d.members_l (k := 12) (v := fun k => [i,j,c,X,R,d,Y,V,f,J,K,F,U].get k) tuple tr (inc p pW)
  exact_pack ⟨i,cols 0,j,cols 1,c,cols 2,X,cols 3,R,cols 4,d,cols 5,Y,cols 6,V,cols 7,f,cols 8,
    J,cols 9,K,cols 10,F,cols 11,U,cols 12,tuple,rest⟩

/-- 可数线性序上的箭头档案值域仍可数。 -/
theorem il_history_arrows0_l {ω L C α T Q G : M.Domain}
    (hw : M.IsOmega ω) (diag : It_diagram_d I ω α T Q G) (sizeα : M.CardinalLessOrEqual I α ω)
    (codes : Scode_d I ω C) :
    ∃ W A, M.IsRangeOf I W A ∧ M.CardinalLessOrEqual I W ω ∧
      ∀ S, M.TransitiveSet S → M.MemberSubset W S → Il_history_arrows0_d kp S ω L C α T Q G W A := by
  obtain_dep ⟨W,A,ran,fs,check⟩ := il_history_arrows_collect_l ZC hw diag (L := L) codes
  obtain ⟨P₀,pair⟩ := ZF.exists_cartesianProduct Z I α α
  obtain ⟨t,sub⟩ := ZF.exists_inclusionInjection Z I (source := T) (target := P₀) (fun r rT => by
    obtain_dep ⟨i,j,p⟩ := diag.order.relation r rT
    obtain ⟨iα,jα⟩ := diag.order.bound i j ⟨r,p,rT⟩
    exact (pair r).mpr ⟨i,iα,j,jα,p⟩)
  obtain_dep ⟨u,inj⟩ := ZF.countable_product_l I Z hw sizeα sizeα pair
  have small := ZF.exists_compositionInjection Z I sub inj
  have count := ZF.ordinal_image_bound_l I Z (hw.isOrdinal kp) small fs
    (fun p pW => ((ran p).mp pW).imp fun r rp => ⟨fs.input_mem_of_pairMember rp,rp⟩)
  exact ⟨W,A,ran,count,check⟩

variable (Z₀ : M.Models ZF)
local_alias "K₀" => ZF.modelsKP Z₀
local_alias "I₀" => kp_pair_l (ZF.modelsKP Z₀)

omit ZC in
/-- 每项初等性读取都以实际原边的键定位，并与同一模型表和箭头表逐项对齐。 -/
theorem Il_history_arrows0_d.read_l {S ω P L C α T Q G W A : M.Domain}
    (hw : M.IsOmega ω) (prod : M.IsCartesianProduct I₀ P ω ω)
    (ops : M.IsCartesianProduct I₀ L ω P) (codes : Scode_d I₀ ω C)
    (fq : M.IsSetFunction I₀ Q) (fg : M.IsSetFunction I₀ G) (dom : M.IsDomainOf I₀ T G)
    (h : Il_history_arrows0_d K₀ S ω L C α T Q G W A) :
    ∀ i j f c X R d Y V, It_map_d G i j f → Rd_entry_d i c Q → Rd_entry_d j d Q →
      Smdl_d I₀ c X R → Smdl_d I₀ d Y V → Smap_d I₀ ω c d X Y f := by
  intro i j f c X R d Y V hf ic jd src dst
  obtain_dep ⟨r,pair,rf⟩ := hf
  have rT := (dom r).mpr ⟨f,rf⟩
  obtain_dep ⟨p,pW,rp⟩ := h.1.2.1 r rT
  obtain_dep ⟨i',_,j',_,c',_,X',_,R',_,d',_,Y',_,V',_,f',_,J,_,K,_,F,_,U,_,_,_,_,pair',ic',jd',src',dst',rf',test⟩ :=
    h.2.2 r rT p pW rp
  obtain_dep ⟨ei,ej⟩ := kpair_injective_l M pair' pair
  subst i' j'
  have ec := fq.2 i c' c ic' ic
  have ed := fq.2 j d' d jd' jd
  have ef := fg.2 r f' f rf' rf
  subst c' d' f'
  obtain ⟨rfl,rfl⟩ := smdl_unique_l I₀ ((smdl0_iff_l K₀).mp src') src
  obtain ⟨rfl,rfl⟩ := smdl_unique_l I₀ ((smdl0_iff_l K₀).mp dst') dst
  exact test.read_l Z₀ hw prod ops codes src dst

end YesMetaZFC.SetTheory.Pmax
