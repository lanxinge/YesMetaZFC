import YesMetaZFC.SetTheory.LargeCardinal.Extender.GeneratedReduction

/-! # 生成元无界时的内部基数性

若 χ 有到较小序数的单射 f，取超过值域和 f 的有限支撑的生成元 γ。
在严格低于 γ 的支撑壳中，f 与 f(γ) 都已出现。
在该壳内取 f(γ) 处的纤维，便恢复 γ 自身，与生成元的定义矛盾。
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable {ω X Y c e R S j d d' γ γ' f f' g g' P P' i x y a b r δ : M.Domain}
variable {A V n z t h H D D' F F' q p u v w : M.Domain}
variable {α β η χ μ l m u' v' w' E E' B B' C J L Q s T c' r : M.Domain}

set_predicate Eg_cofinal_d / eg_cofinal_m (ω X j d χ) in M using (Extensional M) :=
  ⟪∀ i ∈ χ, ∃ γ ∈ χ, i ∈ γ ∧ Eg_generator_d(ω,X,j,d,γ)⟫

set_predicate Eg_bound_d / eg_bound_m (ω X j d L χ) in M using (Extensional M) :=
  ⟪∀ γ ∈ L, Eg_generator_d(ω,X,j,d,γ) → γ ∈ χ⟫

include Z in
/-- 对任意给定下界，同时越过它和代表函数所用的全部支撑。 -/
theoremₛ Eg_span_d.below_generator_l (hw : M.IsOmega ω) (oc : M.IsOrdinal χ)
    (high : Eg_cofinal_d ω X j d χ) (ic : M.mem i χ) (rep : Eg_span_d ω X j d χ f) :
    ∃ γ, M.mem γ χ ∧ M.mem i γ ∧ Eg_generator_d ω X j d γ ∧ Eg_span_d ω X j d γ f := by
  obtain_dep ⟨n,nw,q,inj,h⟩ := rep
  obtain_dep ⟨B,ran,fin,sub⟩ := eg_range_l Z hw nw inj.1
  obtainₛ U,both := ⟪B ∪ {i}⟫
  have small := ZF.finite_insert_l I Z hw fin both
  have inside : M.MemberSubset U χ :=
    fun x hx => ((both x).mp hx).elim (sub x) (fun e => e.symm ▸ ic)
  obtain_dep ⟨m,mu,top⟩ := ZF.finite_max_l I Z hw oc small inside ⟨i,(both i).mpr (.inr rfl)⟩
  obtain_dep ⟨γ,gc,mg,gen⟩ := high m (inside _ mu)
  have lower : M.MemberSubset U γ := fun x xu =>
    (top x xu).elim ((oc.mem gc).transitive m mg x) (fun e => e.symm ▸ mg)
  have fn := inj.1.retarget_l (C := γ) fun i x ix =>
    lower x ((both x).mpr (.inl ((ran x).mpr ⟨i,ix⟩)))
  have code := (co_inj0_iff_l k).mpr (show M.IsSetInjectionFromTo I q n γ from
    ⟨fn0_function_l k fn,((co_inj0_iff_l k).mp inj).2⟩)
  exact ⟨γ,gc,lower i ((both i).mpr (.inr rfl)),gen,n,nw,q,code,h⟩

variable (hw : M.IsOmega ω) (src : Eg_source_d ω d X)
    (emb : Ra_delta_map_d k X Y j) (crit : Wd_crit_d I X j d d')
include hw src emb crit

/-- 一个坐标若未被计为生成元，取值于 d 的代表自动把它放在 j(d) 以下。 -/
theoremₛ Eg_bound_d.below_l (cl : M.mem χ L) (bound : Eg_bound_d ω X j d L χ) :
    M.mem χ d' := by
  apply Classical.byContradiction
  intro out
  apply KP.mem_irrefl_d k χ
  apply bound χ cl
  rintro ⟨n,nw,q,_,f,_,fun',g,fg,qc⟩
  obtain_dep ⟨D,D',_,sp,dd,_⟩ := src.spaces_l Z hw emb crit.image nw
  have fn := fun'.at_l Z.1 sp
  have lift : Fn0_d D' d' g := by
    transferₛ from fn via emb.delta using [dd,crit.image,fg,fn0_delta_l] reading fn0_sat_l
  exact out (lift.bound_l qc).2

variable (ty : M.TransitiveSet Y) (cd : M.MemberSubset χ d') (oc : M.IsOrdinal χ)
    (high : Eg_cofinal_d ω X j d χ)
include ty cd oc high

theoremₛ Eg_span_d.no_injection_l (rep : Eg_span_d ω X j d χ f) (ic : M.mem i χ)
    (inj : M.IsSetInjectionFromTo I f χ i) : False := by
  obtain_dep ⟨γ,gc,ig,gen,small⟩ := rep.below_generator_l Z hw oc high ic
  have gd := cd γ gc
  obtain_dep ⟨B,h⟩ := eg_hull_l Z hw src emb crit ty (crit.ordinal_image.transitive γ gd)
  have fb := (h.read f).mpr small
  obtain_dep ⟨t,ti,gt⟩ := inj.1.2.2 γ gc
  have tb := h.low _ ((oc.mem gc).transitive i ig t ti)
  obtain_dep ⟨D,db,fiber⟩ := h.closed.exists_l k .fiber fb tb fb
  have one : M.IsSingletonOf D γ := fun x => (fiber x).trans
    ⟨fun xt => inj.2 x γ t xt gt,fun eq => eq.symm ▸ gt⟩
  have gb := h.closed.of_singleton_l db one
  exact ((h.read γ).mp gb).not_generator_l Z hw src emb crit gd gen

omit cd oc in
/-- 在原支撑生成部分，χ 是基数。 -/
theoremₛ Eg_hull_d.cardinal_l (ol : M.IsOrdinal L) (cl : M.mem χ L)
    (bound : Eg_bound_d ω X j d L χ) (span : Eg_hull_d ω X j d L B) : Ra_card_d χ B := by
  have oc := ol.mem cl
  have cd := crit.ordinal_image.transitive χ (bound.below_l Z hw src emb crit cl)
  refine ⟨span.low _ cl,oc,?_⟩
  rintro i ic ⟨f,fb,inj⟩
  have rep := ((span.read f).mp fb).reduce_l Z hw src emb crit ty cd ol bound
  exact rep.no_injection_l Z hw src emb crit ty cd oc high ic ((co_inj0_iff_l k).mp inj)

end YesMetaZFC.SetTheory.LargeCardinal
