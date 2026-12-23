import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.StageApproximation
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.StageExtraEntry
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.TopEntries
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateLocalEnumeration

/-! # 多余条目诱导临界点长的共尾列
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S j d f g P i x y a b r A V n z h : M.Domain}
variable {H D D' F p u β m E B J L Q s T U W G W' a' x' ρ τ : M.Domain}
variable {θ p' K : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable {kind : Ru_kind M}
variable (act : Eu_action_d k ω c X B R d H P L F G Q Y J b U S j kind)
include Z act
variable (top : Ru_top_d k ω c X θ d n A ρ kind)
include top
variable (dst : Rth_level_d k ω b Y β n E τ) (keep : Eu_preserve_d ω d L F J A θ E)
    (img : Ra_image_union_d j ρ τ)
    (aa : Rd_entry_d a a' j) (pp : Rd_entry_d p p' j)
    (src : Rth_positive_d k ω c X A ρ a p W) (tab : Rth_positive_d k ω b Y E τ a' p' T)
include dst keep img aa pp src tab

variable (hx : M.mem h X) (gen : Rp_gen_d ω ρ act.quot.source.model kind h)
include hx gen

/-- 一个多余条目的零次代表在源中给出按成功阶段严格共尾的值。
对每个真条目独立地取一个正条件上的点，不同时选择无穷多个点。 -/
theoremₛ Eu_action_d.extra_l (ar : M.mem a ρ) (ww : Rd_entry_d W W' j)
    (zw : M.mem z W') (out : ¬ M.mem z T) :
    ∃ m D f, M.mem m ω ∧ Ep_space_d d m D ∧ M.mem f X ∧ Fn0_d D X f ∧
      ∀ x, M.mem x W → ∃ i, M.mem i D ∧ ∃ y, M.mem y W ∧ Rd_entry_d i y f ∧
        Rst_lt_d k ω act.quot.source.model A ρ kind h a p x y := by
  have uq := act.quot
  have hw := uq.source.omega
  have fn := act.elementary.inject.1
  haveₛ⟨r,nr,rz⟩ := act.entry_name_l Z top ar src ww zw
  have value {e} (fe : Fn0_d L d e) := nr.value_l k fe
  haveₛ⟨m,u,f,tag,mw,_,fx,D,space,ff⟩ := nr
  have wx := fn.input_mem_of_pairMember ww
  haveₛ⟨_,_,_,lx,_⟩ := uq.order
  have tr := ja_value_trans_l K lx
  refine ⟨m,D,f,mw,space,fx,ff,fun x xw => ?_⟩
  haveₛ⟨x',_,xx⟩ := fn.2.2 _ (tr _ wx _ xw)
  have yes := (act.sup_entry_l Z top dst keep img aa pp xx).mp ⟨W,src,xw⟩
  haveₛ⟨V,tab',hit⟩ := yes
  obtain rfl := Rth_positive_d.unique_l tab tab'
  haveₛ⟨s,sx,cs⟩ := act.diagonal xx
  have lt := act.before_l Z top dst keep img hx gen aa pp tab sx rz hit out
  have mem := (act.member_l Z ww rz).mp zw
  haveₛ⟨e,fe,early,inside⟩ := Ew_big_d.compatible_l Z uq.measures hw lt mem
  haveₛ⟨y,_,ry,_⟩ := value fe
  haveₛ⟨i,_,iy⟩ := (Ew_value_d.read_l tag).mp ry
  exact ⟨i,(ff.bound_l iy).1,y,inside _ ry,iy,early x y (cs e fe) ry⟩

omit top dst keep img aa pp src tab hx gen in
/-- 实际低层已经给出临界点每个内部有限幂到临界点的单射。
不需要另加序数算术封闭性或内部选择公理。 -/
theoremₛ Eu_action_d.index_l (mw : M.mem m ω) (space : Ep_space_d d m D) :
    M.mem D X ∧ ∃ g, M.mem g X ∧ M.IsSetInjectionFromTo I g D d := by
  have hw := act.quot.source.omega
  haveₛ⟨_,_,_,lim,lh,height,dt,local',cut⟩ := act.quot.source.levels
  have dh := ((height _).mp dt).1
  haveₛ⟨D',in',sp⟩ := (ja_generated_source_l Z hw lim.1 lh dh).space _ mw
  obtain rfl := Z.1.eq_of_same_members D' D fun i => (sp _).trans (space i).symm
  haveₛ⟨T,f,_,tr,inside,fh,inj⟩ := ja_container_l Z hw lim lh height dt local' in'
  haveₛ⟨g,gh,ig⟩ := ja_restrict_injection_l Z lim.1 lh fh in' dh inj (tr _ inside)
  have sub := ja_value_mono_l K cut.above lh cut.level
  exact ⟨sub _ in',g,sub _ gh,ig⟩

end YesMetaZFC.SetTheory.LargeCardinal
