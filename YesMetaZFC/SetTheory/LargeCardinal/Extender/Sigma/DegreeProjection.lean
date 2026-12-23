import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.ParameterAgreement
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.FixedSegment
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.TopEntries
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.GeneratingLevels
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.PairHigher

/-! # 高次商的末行投射与零次因子
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c R S j d f g P i x y a b r A V n z h H : M.Domain}
variable {D F q p w β m E B J L Q T U W G ξ a' ρ σ τ Y₀ j₀ : M.Domain}
variable {ν θ h' T₀ p' G₀ J₀ K R₀ z' l : M.Domain}

/-- 高次作用的末行数据。零次因子在截点以下的固定性不依赖生成性。
若缺少低名字，则对前一级的每个固定参数都有一份不能由它单值指定的合法输入。
若有低名字而投射等式失败，则末行的每个固定参数都漏掉一个源元素。 -/
structure Eu_projection_d (l : M.Models KP)
    (ω c X b Y θ m D σ d P L F J j Y₀ j₀ f : M.Domain)
    (hs : Spred_d (kp_pair_l l) c X B R) (sy : Spred_d (kp_pair_l l) b Y U S) (n A ρ β E τ ν : M.Domain) : Prop where
  last : M.SuccessorOf n m
  source : Ru_top_d l ω c X θ d n A ρ (.step θ m D σ)
  lower : M.MemberSubset ρ σ
  height : Ra_height_d β Y
  target : Rth_level_d l ω b Y β n E τ
  limit : M.IsLimitOrdinal ν
  image : Ra_image_union_d j ρ ν
  same : ∀ i, M.mem i ρ → ∀ y, Rd_entry_d i y j₀ ↔ Rd_entry_d i y j
  fixed : ∀ i, M.mem i ν → Rd_entry_d i i f
  powers : ∀ i, M.mem i ν → ∀ W, M.MemberSubset W i →
    (M.mem W Y₀ ↔ M.mem W Y) ∧ (M.mem W Y → Rd_entry_d W W f)
  next : Eu_named_d l ω θ D σ hs → ∀ h, M.mem h X → Rp_gen_d ω ρ hs (.step θ m D σ) h →
    Eu_successor_d l ω d P L J j θ n A ρ β E τ h hs sy
  parameters : ∀ p h q p' h', Rp_param_d l ω θ ρ p → Rp_solid_d A p h →
    Rd_entry_d p p' j → Rd_entry_d h h' j → KPair_d M q p h → Eu_named_d l ω θ D σ hs →
    Rp_gen_d ω ρ hs (.step θ m D σ) q →
    Ra_image_union_d j ρ τ ∧ Rp_std_d l ω β E τ p' h' ∧ Rp_solid_d E p' h'
  theory : (Eu_named_d l ω θ D σ hs ∧ Eu_preserve_d ω d L F J A θ E ∧
      (∃ V ξ, Rth_level_d l ω b Y β m V ξ ∧
        ∀ p q, Rd_entry_d p q j → Rp_gen_d ω ρ hs (.step θ m D σ) p →
          Rp_gen_d ω ν sy (.step β m V ξ) q) ∧
      (∀ i, M.mem i ν → ∀ x, M.mem x Y → ∃ T₀ T, Rd_entry_d T₀ T f ∧ Rth_at_d E i x T) ∧
      (∀ a a' p p' z z', Rd_entry_d a a' j → Rd_entry_d p p' j → Rd_entry_d z z' j →
        (Rk_line_d l ω c X (.step θ n A ρ) a p z ↔ Rk_line_d l ω b Y (.step β n E ν) a' p' z')) ∧
      (ν = τ ∨ (M.mem ν τ ∧ ¬ Eu_span_d l ρ hs (.step θ m D σ) ∧
        ∀ p, M.mem p X → ∃ y, M.mem y X ∧ ¬ Rp_term_d ω ρ hs (.step θ m D σ) p y))) ∨
    (¬ Eu_named_d l ω θ D σ hs ∧ M.mem σ θ ∧
      ∀ g, Rk_prev_d l ω c X θ D g → ∀ p, M.mem p X →
        ∃ w, Rg_input_d X D σ w ∧ ¬ Rp_term_d ω σ hs g p w)
  gap : ν = τ ∨ (M.mem ρ θ ∧ ∀ p, M.mem p X → ¬ Ra_r1_gen_d l ω c X ρ p)

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (act : Eu_action_d k ω c X B R d H P L F G Q Y J b U S j (.step θ m D σ))
include Z act

/-- 同时计算两个商在低序数、低子集和原次数整表上的关系。 -/
theoremₛ Eu_factor_d.high_projection_l (low : Ew_raw_d ω d L X X F G₀ R₀)
    (col : Wc_map_d G₀ R₀ Y₀ J₀) (fn : M.IsSetFunctionFromTo I j₀ X Y₀)
    (fac : Eu_factor_d k X W Y₀ J₀ j₀ Y J j f) :
    ∃ n A ρ β E τ ν, Eu_projection_d k ω c X b Y θ m D σ d P L F J j Y₀ j₀ f
      act.quot.source.model act.quot.target n A ρ β E τ ν := by
  have uq := act.quot
  have hw := uq.source.omega
  haveₛ⟨n,A,ρ,succ,top⟩ := act.high_l Z
  haveₛ⟨β,ob,ht⟩ := KP.ordinal_part_l k uq.collapse.transitive
  haveₛ⟨E,τ,dst⟩ := rth_level_exists_l Z hw ob b Y n top.layer.theory.unfold_l.1
  haveₛ⟨ν,lim,img,step⟩ := act.sup_l Z top
  haveₛ⟨fixed,powers⟩ := fac.powers_l Z act low col top img
  have exactAt (name : Eu_named_d k ω θ D σ uq.source.model)
      (span : Eu_span_d k ρ uq.source.model (.step θ m D σ)) : ν = τ := by
    haveₛ⟨_,_,_,_,oa,lx,old,lg,lt,height,tx,gen⟩ := span
    have exact' := act.top_image_l Z succ top ht dst name oa lx old lg lt height tx gen
    exact Z.1.eq_of_same_members _ _ fun i => (img i).trans (exact' i).symm
  have ty := uq.collapse.transitive
  have sy := act.elementary.inject.1
  haveₛ⟨_,_,_,_,_,height,sub⟩ := top.layer.initial
  have sx : M.MemberSubset ρ X := fun _ h => sub _ ((height _).mp h).1
  refine ⟨n,A,ρ,β,E,τ,ν,succ,top,uq.decreasing_l Z top,ht,dst,lim,img,?_,fixed,powers,?_,
    (fun _ _ _ _ _ => act.high_standard_l Z succ top ht dst),?_,?_⟩
  · intro i ir y
    haveₛ⟨x,_,z,_,ix,xz,iz⟩ := fac.commute.2 i (sx _ ir)
    obtain rfl := fac.map.inject.2 _ _ _ xz (fixed _ (step _ _ ir iz))
    exact ⟨fun iy => fn.1.2 _ _ _ ix iy ▸ iz,fun iy => sy.1.2 _ _ _ iz iy ▸ ix⟩
  · intro named h hx gen
    have eq := exactAt named (uq.span_l Z succ top (.inr ⟨h,hx,gen⟩))
    have all : Ra_image_union_d j ρ τ := eq ▸ img
    exact act.high_successor_l Z succ top ht dst named all gen
  · by_cases yes : Eu_named_d k ω θ D σ uq.source.model
    case neg =>
      have st := uq.source.ready.2.layer.theory.unfold_l.2.1.1.elim
        (fun eq => (yes (uq.named_l Z (.inl eq))).elim) And.left
      refine .inr ⟨yes,st,fun g prior p px => ?_⟩
      apply Classical.byContradiction
      intro no
      exact yes (uq.terms_l Z prior px fun w input =>
        Classical.byContradiction fun miss => no ⟨w,input,miss⟩)
    have keep := act.high_preserve_l Z succ top ht dst yes
    haveₛ⟨V,ξ,prev,_⟩ := dst.prev_l hw succ
    refine .inl ⟨yes,keep,⟨V,ξ,prev,fun _ _ => act.high_names_l Z top ht prev yes img⟩,?_,(fun _ _ _ _ _ _ => act.sup_entry_l Z top dst keep img),?_⟩
    · intro i iv x xy
      haveₛ⟨_,_,_,du,iu⟩ := (img _).mp iv
      haveₛ⟨p,_,pi⟩ := uq.collapse.onto _ (ty _ (sy.output_mem_of_pairMember du) _ iu)
      haveₛ⟨q,_,qx⟩ := uq.collapse.onto _ xy
      haveₛ⟨r,T,nr,rt,tab,_⟩ := act.sup_table_l Z top keep img iv pi qx
      haveₛ⟨T₀,_,rt₀⟩ := col.function.2.1 _ ((low.node _).mpr nr)
      exact ⟨T₀,T,(fac.names _ _).mpr ⟨r,rt₀,rt⟩,tab⟩
    rcases KP.ordinal_trichotomy_l k lim.1 (dst.unfold_l.2.1.ordinal_l ob) with eq | lt | gt
    · exact .inl eq
    · have bad (span : Eu_span_d k ρ uq.source.model (.step θ m D σ)) : False :=
        KP.mem_irrefl_d k τ (exactAt yes span ▸ lt)
      refine .inr ⟨lt,bad,fun p px => ?_⟩
      apply Classical.byContradiction
      intro no
      exact bad (uq.span_l Z succ top (.inr ⟨p,px,fun y yx =>
        Classical.byContradiction fun miss => no ⟨y,yx,miss⟩⟩))
    exact (KP.mem_irrefl_d k τ (act.sup_le_l Z top ht dst keep img _ gt)).elim
  refine Classical.or_iff_not_imp_left.mpr fun ne => ?_
  have fail (gen : ρ = θ ∨ ∃ p, M.mem p X ∧ Ra_r1_gen_d k ω c X ρ p) : False := by
    haveₛ⟨name,span⟩ := uq.generate_l Z succ top gen
    exact ne (exactAt name span)
  exact ⟨top.layer.theory.unfold_l.2.1.1.elim (fun eq => (fail (.inl eq)).elim) And.left,
    fun p px gen => fail (.inr ⟨p,px,gen⟩)⟩

end YesMetaZFC.SetTheory.LargeCardinal
