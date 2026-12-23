import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.UpperBound
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.FixedSegment
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.SecondRow
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.ParameterAgreement
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.ProjectedNames
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.PairResult

/-! # 两个次数共同计算的投射截点
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c R S j d f P i x y a b r δ A V n z h H : M.Domain}
variable {D F q p β E B J L Q T U W G a' σ τ Y₀ j₀ ν θ h' T₀ : M.Domain}
variable {p' G₀ J₀ K R₀ z' l : M.Domain}

/-- 一级商的第一投射与两个次数共同计算的截点。
即使没有源的单值生成性，截点以下的有界子集、第二行查询和理论代表都已经确定。 -/
structure E1_projection_d (l : M.Models KP) (ω c X b Y U d P L J j Y₀ j₀ f σ ν τ : M.Domain)
    (hs : Spred_d (kp_pair_l l) c X B R) (sy : Spred_d (kp_pair_l l) b Y U S) : Prop where
  level : (∃ V, M.MemberSubset V Y ∧ Ra_level_d V Y) ∧ Ra_closed_d U Y
  source : Ra_pr1_d l ω c X σ
  target : Ra_pr1_d l ω b Y τ
  limit : M.IsLimitOrdinal ν
  image : Ra_image_union_d j σ ν
  same : ∀ i, M.mem i σ → ∀ y, Rd_entry_d i y j₀ ↔ Rd_entry_d i y j
  bound : ν = τ ∨ (M.mem ν τ ∧ ∀ p, M.mem p X → ¬ Rp_gen_d ω σ hs .one p)
  fixed : ∀ i, M.mem i ν → Rd_entry_d i i f
  powers : ∀ i, M.mem i ν → ∀ D, M.MemberSubset D i →
    (M.mem D Y₀ ↔ M.mem D Y) ∧ (M.mem D Y → Rd_entry_d D D f)
  tables : ∀ i, M.mem i ν → ∀ x, M.mem x Y → ∃ T₀ T, Rd_entry_d T₀ T f ∧ Ra_mc_d l ω b Y i x T
  names : ∀ p q, Rd_entry_d p q j → Rp_gen_d ω σ hs .one p → Rp_gen_d ω ν sy .one q
  parameters : ∃ θ β n A E, Ra_height_d θ X ∧ Ra_height_d β Y ∧ Num_d 0 n ∧
    Rth_level_d l ω c X θ n A σ ∧ Rth_level_d l ω b Y β n E τ ∧
    (∀ h, M.mem h X → Rp_gen_d ω σ hs .one h → Eu_successor_d l ω d P L J j θ n A σ β E τ h hs sy) ∧
    ∀ p h q p' h', Rp_param_d l ω θ σ p → Rp_solid_d A p h →
      Rd_entry_d p p' j → Rd_entry_d h h' j → KPair_d M q p h → Rp_gen_d ω σ hs .one q →
      Ra_image_union_d j σ τ ∧ Rp_std_d l ω β E τ p' h' ∧ Rp_solid_d E p' h'
  second : ∀ a a' p p' z z', Rd_entry_d a a' j → Rd_entry_d p p' j → Rd_entry_d z z' j →
    (Rth_cut_row_d l ω c X σ a p z ↔ Rth_cut_row_d l ω b Y ν a' p' z')

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (act : Eu_action_d k ω c X B R d H P L F G Q Y J b U S j .one)
include Z act

/-- 同名因子既逐点固定截点以下的序数，又把零次对角图送到一级对角图，
故两种次数在源投射以下已经逐值相同。 -/
theoremₛ Eu_factor_d.projection_l (low : Ew_raw_d ω d L X X F G₀ R₀)
    (col : Wc_map_d G₀ R₀ Y₀ J₀) (fn : M.IsSetFunctionFromTo I j₀ X Y₀)
    (fac : Eu_factor_d k X W Y₀ J₀ j₀ Y J j f) :
    ∃ σ ν τ, E1_projection_d k ω c X b Y U d P L J j Y₀ j₀ f σ ν τ act.quot.source.model act.quot.target := by
  have u1 := act.quot
  have hw := u1.source.omega
  haveₛ⟨⟨_,V,⟨_,_,lx⟩,_,vy,lev⟩,cl⟩ := u1.level_l Z
  have tr := ja_value_trans_l K lx
  have ty := u1.collapse.transitive
  haveₛ⟨σ,pr,sx⟩ := ra_pr1_exists_l Z hw u1.source.model tr
  haveₛ⟨τ,dst,_⟩ := ra_pr1_exists_l Z hw u1.target ty
  haveₛ⟨ν,lim,img,sub,step⟩ := act.bound_l Z pr dst
  haveₛ⟨θ,n,A,zero,top⟩ := act.one_l Z pr
  haveₛ⟨fixed,powers⟩ := fac.powers_l Z act low col top img
  haveₛ⟨β,ob,ht⟩ := KP.ordinal_part_l k ty
  haveₛ⟨E,δ,lev'⟩ := rth_level_exists_l Z hw ob b Y n top.layer.theory.unfold_l.1
  haveₛ⟨_,_,oa,la,old⟩ := u1.order
  haveₛ⟨_,_,og,ly,_,cut⟩ := act.construct_l Z oa la old
  haveₛ⟨_,_,_,_,_,height,sub'⟩ := top.layer.initial
  have ww := (act.bounded_l Z).omega_l k Z hw (sub' _ ((height _).mp top.layer.wide).1)
  have wt := sub _ (step _ _ top.layer.wide ww)
  obtain rfl := (lev'.first_eq_l Z hw og ly u1.target cl cut dst wt ht zero).symm
  have next h (hx : M.mem h X) (gen : Rp_gen_d ω σ u1.source.model .one h) :
      Eu_successor_d k ω d P L J j θ n A σ β E τ h u1.source.model u1.target := by
    have all := act.projectum_l Z pr dst hx gen
    have keep := u1.preserve_zero_l Z ht top.height top.prior.row (lev'.zero_l zero)
    have high : Rth_above_d k ω b Y β ω n := fun _ h => (zero _ h).elim
    have layer := lev'.layer_l Z hw og ly ht u1.target cl cut high wt
    have prior : Rk_prev_d k ω b Y β E .one := ⟨⟨τ,dst,wt⟩,lev'.zero_l zero⟩
    exact act.successor_l Z top ht layer prior keep all gen (fun _ hh => act.first_names_l Z top all hh gen)
  refine ⟨σ,ν,τ,⟨⟨V,vy,lev⟩,cl⟩,pr,dst,lim,img,?_,?_,fixed,powers,?_,
    (fun _ _ => act.first_names_l Z top img),
    ⟨θ,β,n,A,E,top.height,ht,zero,top.layer.theory,lev',next,
      fun _ _ _ _ _ => act.first_standard_l Z zero top ht lev'⟩,
    fun _ _ _ _ _ _ => act.second_l Z pr img⟩
  · intro i is' y
    haveₛ⟨x,_,z,_,ix,xz,iz⟩ := fac.commute.2 _ (sx _ is')
    obtain rfl := fac.map.inject.2 _ _ _ xz (fixed z (step _ _ is' iz))
    exact ⟨fun iy => fn.1.2 _ _ _ ix iy ▸ iz,
      fun iy => act.elementary.inject.1.1.2 _ _ _ iz iy ▸ ix⟩
  · rcases KP.ordinal_trichotomy_l k lim.1 dst.1 with eq | lt | gt
    · exact .inl eq
    · refine .inr ⟨lt,fun p px gen => ?_⟩
      have eq := act.projectum_l Z pr dst px gen
      exact KP.mem_irrefl_d k ν ((img ν).mpr ((eq ν).mp lt))
    exact (KP.mem_irrefl_d k τ (sub _ gt)).elim
  intro i low' x xy
  haveₛ⟨δ,ds,y,dy,iy⟩ := (img _).mp low'
  haveₛ⟨p,_,pi⟩ := u1.collapse.onto _ (ty _ (act.elementary.inject.1.output_mem_of_pairMember dy) _ iy)
  haveₛ⟨q,_,qx⟩ := u1.collapse.onto _ xy
  haveₛ⟨r,T,nr,rt,tab,_⟩ := act.bounded_table_l Z pr ds dy (.inl iy) pi qx
  haveₛ⟨T₀,_,rt₀⟩ := col.function.2.1 _ ((low.node _).mpr nr)
  exact ⟨T₀,T,(fac.names _ _).mpr ⟨r,rt₀,rt⟩,tab⟩

end YesMetaZFC.SetTheory.LargeCardinal
