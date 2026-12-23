import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateParameterGenerator
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.HigherSeed
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.Generators
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.OrdinalGenerators
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.Supremum
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.TargetLayer
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateParameterProgram

/-! # 指定生成参数在正次数商中生成所有目标元素
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c R S j d g P i y a b r A n z t h H D F : M.Domain}
variable {p u β m E B J L Q U G ρ σ τ ν θ p' K : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable {kind : Ru_kind M}
variable (act : Eu_action_d k ω c X B R d H P L F G Q Y J b U S j kind)
include Z act
variable (top : Ru_top_d k ω c X θ d n A ρ kind)
include top

/-- 先用原次数的单值定义读回图参数的常值像，再运行支撑程序。
两个见证可在目标中合并，全部序数实参都在逐点像上确界以下。 -/
theoremₛ Eu_action_d.parameter_names_l (img : Ra_image_union_d j ρ τ)
    (pp : Rd_entry_d p p' j) (gen : Rp_gen_d ω ρ act.quot.source.model kind p)
    {g : Ru_kind M} (low : g.low Y) (pres : Rp_map_d act.quot.source.model act.quot.target kind g j)
    (share : ∃ i, M.mem i ω ∧ Rp_joint_d Y g i)
    (seeds : M.MemberSubset L τ → ∀ y, M.mem y Y →
      ∃ t h a i u, Rd_entry_d t h j ∧ Rp_key_d k ω τ a i u ∧
        ∀ z, M.mem z Y → (Rp_compute_d act.quot.target g z h a i u ↔ z = y)) :
    Rp_gen_d ω τ act.quot.target g p' := by
  have uq := act.quot
  have hw := uq.source.omega
  haveₛ⟨ν,lim,other,step⟩ := act.sup_l Z top
  obtain rfl := Z.1.eq_of_same_members τ ν fun i => (img i).trans (other i).symm
  haveₛ⟨⟨_,_,⟨_,_,lx⟩,_,_,_,ob,ly⟩,_⟩ := uq.level_l Z
  have fn := act.elementary.inject.1
  have ty : M.MemberSubset τ Y := by
    intro i it
    haveₛ⟨_,_,_,du,iu⟩ := (img _).mp it
    exact uq.collapse.transitive _ (fn.output_mem_of_pairMember du) _ iu
  haveₛ⟨_,crit,ld⟩ := act.critical
  have dt := step _ _ top.low crit.image
  have lt : M.MemberSubset L τ := fun _ h => lim.1.transitive _ dt _ (ld _ h)
  haveₛ⟨r,rw,joint⟩ := share
  intro y yy
  haveₛ⟨t,h,a,i,u,th,key,last⟩ := seeds lt y yy
  have term := (gen t (fn.input_mem_of_pairMember th)).image_l Z hw uq.source.model uq.target
    (ja_value_trans_l K lx) uq.collapse.transitive uq.source.amenable.1 (act.elementary.s0_l I) pres step pp th
  exact term.apply_l Z hw ob ly uq.target low lim ty (fn.output_mem_of_pairMember pp)
    (fn.output_mem_of_pairMember th) rw joint key last

section
variable (one : Eu_action_d k ω c X B R d H P L F G Q Y J b U S j .one)
include one
omit act top in
theoremₛ Eu_action_d.first_names_l (src : Ru_top_d k ω c X θ d n A ρ .one) (img : Ra_image_union_d j ρ τ)
    (pp : Rd_entry_d p p' j) (gen : Rp_gen_d ω ρ one.quot.source.model .one p) :
    Rp_gen_d ω τ one.quot.target .one p' :=
  one.parameter_names_l Z src img pp gen (g := .one) trivial one.elementary.pure_l
    (rp_joint_one_l one.quot.source.omega) (fun lv _ yy => one.seed_program_l Z lv yy)
end

section
variable (high : Eu_action_d k ω c X B R d H P L F G Q Y J b U S j (.step θ m D σ))
include high
omit act top in
theoremₛ Eu_action_d.high_names_l (src : Ru_top_d k ω c X θ d n A ρ (.step θ m D σ))
    (ht : Ra_height_d β Y) (dst : Rth_level_d k ω b Y β m E ν)
    (named : Eu_named_d k ω θ D σ high.quot.source.model) (img : Ra_image_union_d j ρ τ)
    (pp : Rd_entry_d p p' j) (gen : Rp_gen_d ω ρ high.quot.source.model (.step θ m D σ) p) :
    Rp_gen_d ω τ high.quot.target (.step β m E ν) p' := by
  have cut := high.image_l Z ht high.quot.source.ready.2.layer.theory (fun _ h => h) dst
  haveₛ⟨⟨_,_,_,_,_,_,ob,ly⟩,cl⟩ := high.quot.level_l Z
  have layer := (high.target_layer_l Z ht (fun _ h => h) dst).1
  have pres := high.pure_map_l Z ht high.quot.source.ready.2.layer.theory (fun _ h => h) dst
  exact high.parameter_names_l Z src img pp gen (g := .step β m E ν) cut.sub pres
    (layer.joint_l Z high.quot.source.omega ob ly ht high.quot.target cl)
    (fun lv _ yy => high.high_seed_l Z ht dst named lv yy)
end

end YesMetaZFC.SetTheory.LargeCardinal
