import YesMetaZFC.SetTheory.LargeCardinal.Extender.ColorClass
import YesMetaZFC.SetTheory.LargeCardinal.Extender.UnboundedRepresentative
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateInternalCofinality

/-! # 无界代表决定最大基数的内部共尾度
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R j d f g P i x y a b r A n z t h H : M.Domain}
variable {D F α μ L s U y' ρ K : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
include Z

/-- 编号函数在每个正集上无界，故其值域在 μ 中共尾。 -/
theoremₛ Eb_unbounded_d.range_l (lim : M.IsLimitOrdinal μ)
    (big : Eb_unbounded_d D μ U g) (du : M.mem D U) :
    Ra_unbounded_d D μ g := by
  intro x xm
  haveₛ⟨r,rm,xr⟩ := lim.2.2 _ xm
  apply Classical.byContradiction
  intro no
  apply big.2 _ rm _ du
  intro s sd
  haveₛ⟨y,ym,sy⟩ := big.1.2.1 _ sd
  refine ⟨y,?_,sy⟩
  rcases lim.1.compare_eq_l Z.1 ym xm with eq | yx | xy
  · exact eq ▸ xr
  · exact (lim.1.mem rm).transitive _ xr _ yx
  exact (no ⟨s,sd,y,ym,sy,xy⟩).elim

/-- 由 d 编号有限元组给出共尾度上界。若有更短的共尾图，
按它超过 g 的某个位置给元组着色，固定色的正集将违反无界性。 -/
theoremₛ Eb_unbounded_d.cofinality_l (source : Ep_source_d I ω d K X R)
    (oa : M.IsOrdinal α) (lx : InnerModel.Ja_value_d A α X)
    (ob : M.IsOrdinal b) (lh : InnerModel.Ja_value_d A b H)
    (agree : Ra_agree_d d H X) (edge : Eg_edge_d k ω H Y j d L F)
    (family : Em_source_d ω d L X F) (mx : M.mem μ X) (lim : M.IsLimitOrdinal μ)
    (nw : M.mem n ω) (inj : Co_inj0_d n L a) (au : Rd_entry_d a U F)
    (sp : Ep_space_d d n D) (gx : M.mem g X) (big : Eb_unbounded_d D μ U g) :
    Ra_cf_d d μ X := by
  haveₛ⟨_,crit,_⟩ := edge.critical
  have hw := source.omega
  have dx := source.cardinal_mem
  have tx := source.transitive
  have dd := source.space_mem_l Z nw sp
  have ultra := family.at_l Z.1 au inj.1 sp
  have co := big.range_l Z lim ultra.base.top
  refine ⟨dx,mx,crit.ordinal,lim,?_,?_⟩
  · haveₛ⟨e,ex,idx⟩ := source.finite_index_l Z crit.ordinal
    have dk : M.MemberSubset D K := fun s sd =>
      (source.finite_l k s).mpr ⟨n,nw,fn0_function_l k ((sp s).mp sd)⟩
    haveₛ⟨h,hx,num⟩ := ja_restrict_injection_l Z oa lx ex dd dx idx dk
    haveₛ⟨t,tX,ft,onto,_⟩ := ja_retract_l Z oa lx dx dd (ultra.proper D ultra.base.top) hx num
    haveₛ⟨c,model⟩ := source.code
    have fn := fn0_of_function_l k ft
    haveₛ⟨f,fx,comp⟩ := sc_compose_l Z hw tx model source.theory dx dd tX gx fn
      (big.1.mono_target_l (tx _ mx))
    have proj := comp.retarget_l big.1
    refine ⟨f,fx.1,proj.1,fun z zm => ?_⟩
    haveₛ⟨s,sd,y,ym,sy,zy⟩ := co z zm
    haveₛ⟨i,id',is'⟩ := onto _ sd
    exact ⟨i,id',y,ym,(proj.value_l fn big.1 is').mpr sy,zy⟩
  intro r rd f fx ff high
  let φ : Delta0BinarySchema 3 := {
    code := closedₛ set! (s i μ g f) ⟪∃ x ∈ μ, ∃ y ∈ μ, ⌜rd_entry0_m⌝ₚ(s,x,g) ∧
      ⌜rd_entry0_m⌝ₚ(i,y,f) ∧ x ∈ y⟫
    delta0 := deltaₛ .existsMem _ (.existsMem _ (.conj (rd_entry0_delta_l ..)
      (.conj (rd_entry0_delta_l ..) (.mem ..)))) }
  let ρ := envₛ[μ,g,f]
  have read s i : φ.toBinarySchema.denote ρ i s ↔ ∃ x, M.mem x μ ∧ ∃ y, M.mem y μ ∧
      Rd_entry_d s x g ∧ Rd_entry_d i y f ∧ M.mem x y := by
    simp only [φ,schema_read,Formula.satisfies_existsMem_iff,Formula.satisfies_conj_iff,
      rd_entry0_sat_l Z.1,Formula.satisfies_mem_iff]
    rfl
  haveₛ⟨h,hx,fh,pick⟩ := ja_uniform_l Z oa lx dd (tx _ dx _ rd) φ ρ (by rowₛ) (by
    intro s sd
    haveₛ⟨x,xm,sx⟩ := big.1.2.1 _ sd
    haveₛ⟨i,ir,y,ym,iy,xy⟩ := high x xm
    exact ⟨i,ir,(read _ _).mpr ⟨x,xm,y,ym,sx,iy,xy⟩⟩)
  haveₛ⟨i,P,ir,pu,constant⟩ := edge.color_l Z hw ob lh (ja_value_closed_l (ZF.models_kpi_l Z) oa lx).1
    agree family nw inj au sp rd hx fh
  haveₛ⟨y,ym,iy⟩ := ff.2.1 _ ir
  apply big.2 _ ym _ pu
  intro s sp'
  haveₛ⟨x,_,y',_,sx,iy',xy⟩ := (read _ _).mp (pick _ _ (constant s sp'))
  exact ⟨x,(fn0_function_l k ff).1.2 _ _ _ iy' iy ▸ xy,sx⟩

end YesMetaZFC.SetTheory.LargeCardinal
