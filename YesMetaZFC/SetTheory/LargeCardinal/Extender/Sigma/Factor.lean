import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.Action

/-! # 零次商到正次数商的有界初等因子
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S d f P i x y a b z h H D F q p : M.Domain}
variable {B J L Q U G ξ τ Y₀ G₀ J₀ K R₀ : M.Domain}

variable {kind : Ru_kind M}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z

variable (u1 : Eu_quot_d k ω c X B R d H P L F G Q Y J b U S kind)
variable (low : Ew_raw_d ω d L X X F G₀ R₀)
include Z u1 low

/-- 零次名字的整张关系是正次数关系的诱导子图，故正次数商良基蕴涵零次良基。 -/
theoremₛ Eu_quot_d.zero_wf_l : Wf_rel_d G₀ R₀ := by
  haveₛ⟨sub,eq⟩ := low.inclusion_l (u1.source.internal_l Z) u1.raw
  intro D sg ne
  haveₛ⟨x,xd,least⟩ := u1.collapse.well_founded_l k D (fun _ h => sub _ (sg _ h)) ne
  exact ⟨x,xd,fun y yd h => least _ yd ((eq _ _ (sg _ yd) (sg _ xd)).mp h)⟩

variable (base : Ew_source_d k ω d L X F) (col : Wc_map_d G₀ R₀ Y₀ J₀)
include base col

/-- 同名对应。两商对一个固定的有界公式各有一个正条件。
取共同赋值，两个真值都还原为同一源赋值上的真值。 -/
theoremₛ Eu_quot_d.factor_l :
    ∃ f, Ra_delta_map_d k Y₀ Y f ∧
      ∀ x y, Rd_entry_d x y f ↔ ∃ p, Rd_entry_d p x J₀ ∧ Rd_entry_d p y J := by
  haveₛ⟨_,_,oa,lx,old⟩ := u1.order
  haveₛ⟨_,_,_,_,lh,ht,dt,_,cut⟩ := u1.source.levels
  have dx := ja_value_mono_l K cut.above lh cut.level d ((ht d).mp dt).1
  have hw := u1.source.omega
  have tr := ja_value_trans_l K lx
  have sub := (low.inclusion_l (u1.source.internal_l Z) u1.raw).1
  have sep₀ := ew_zero_separates_l Z hw oa lx dx base
  have sep := u1.source.separates_l Z u1.measures oa lx old
  obtainₛ f,fn,law := ⟪x ∈ Y₀ ↦ y ∈ Y | ∃ p, rd_entry0_sat_l(p,x,J₀) ∧ rd_entry0_sat_l(p,y,J)⟫ using I
  case total =>
    intro x xx
    haveₛ⟨p,pg,px⟩ := col.onto x xx
    haveₛ⟨y,_,py⟩ := u1.collapse.function.2.1 _ (sub _ pg)
    exact ⟨y,p,px,py⟩
  case bound =>
    rintro _ _ _ ⟨p,_,py⟩
    exact (u1.collapse.function.bound_l py).2
  case unique =>
    rintro _ _ _ _ ⟨p,px,py⟩ ⟨q,qx,qz⟩
    exact (u1.raw.equal_l Z hw u1.measures sep u1.collapse py qz).mpr
      ((low.equal_l Z hw base sep₀ col px qx).mp rfl)
  have read x y := (law x y).trans (and_iff_right_of_imp fun ⟨_,px,_⟩ => (col.function.bound_l px).2)
  refine ⟨f,⟨⟨fn,?_⟩,?_⟩,read⟩
  · intro x y z xz yz
    haveₛ⟨_,px,pz⟩ := (read _ _).mp xz
    haveₛ⟨_,qy,qz⟩ := (read _ _).mp yz
    exact (low.equal_l Z hw base sep₀ col px qy).mpr
      ((u1.raw.equal_l Z hw u1.measures sep u1.collapse pz qz).mp rfl)
  intro l φ hd hc ρ η val
  haveₛ⟨ps,names⟩ := ew_tuple_l fun i => (read _ _).mp (val i)
  have left := low.agree_l Z hw oa lx dx base col (ps := ps) (η := ρ) (fun i => (names i).1) hd hc
  haveₛ⟨y,yy⟩ := u1.target.1.2.1
  let ξ : Env (smdl_structure_l I (R := S) u1.target.1.2.1) l :=
    ⟨fun i => ⟨η.bound i,fn.output_mem_of_pairMember (val i)⟩,fun _ => ⟨y,yy⟩⟩
  have vals : ∀ i, Rd_entry_d (ps i) (ξ.bound i).val J := fun i => (names i).2
  have right := u1.pure_l Z vals hd hc
  haveₛ⟨e,fe,a,both⟩ := Ew_big_d.compatible_l Z base hw left right
  haveₛ⟨τ,env⟩ := u1.environment_l Z vals fe
  have eq := (pr_base_sat_l I k u1.target u1.collapse.transitive ξ φ hd).symm.trans
    ((both τ env).trans (pr_base_sat_l I k u1.source.model tr τ φ hd))
  exact (a _ env).trans (eq.symm.trans (Formula.closed_env_l _ hc rfl))

end YesMetaZFC.SetTheory.LargeCardinal
