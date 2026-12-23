import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.Generation
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateMasterImage
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.Action

/-! # 正次数商的完整理论表
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S d P i x y a b r z t h H D F q p : M.Domain}
variable {B J L Q s T U G K C : M.Domain}

variable {kind : Ru_kind M}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z

variable (u1 : Eu_quot_d k ω c X B R d H P L F G Q Y J b U S kind)
local_alias "M₁" => smdl_structure_l I (R := R) u1.source.model.1.2.1
local_alias "M₂" => smdl_structure_l I (R := S) u1.target.1.2.1
include Z u1

/-- 由逐点理论表辨认商中的整张表。要检验的条目 z 任取自商，
不要求它本身是常值像。格式条件保证表外也不会漏掉合法条目。 -/
theoremₛ Eu_quot_d.table_l (pa : Rd_entry_d p a J) (qx : Rd_entry_d q x J) (rt : Rd_entry_d r T J)
    (tables : Ew_big_d ω d L F (fun e => ∀ i y t,
      Ew_value_d d L p e i → Ew_value_d d L q e y → Ew_value_d d L r e t →
        Ra_mc_d k ω c X i y t)) : Ra_mc_d k ω b Y a x T := by
  have hw := u1.source.omega
  haveₛ⟨⟨_,_,⟨_,oa,lx⟩,_,_,_,ob,ly⟩,cl⟩ := u1.level_l Z
  haveₛ⟨φ,pr,hc,read⟩ := ra_mc_formula_l Z hw
  have ay := (u1.collapse.function.bound_l pa).2
  have xy := (u1.collapse.function.bound_l qx).2
  have ty := (u1.collapse.function.bound_l rt).2
  have inside z (zy : M.mem z Y) : M.mem z T ↔ Ra_mc_row_d k ω b Y a x z := by
    haveₛ⟨s,_,sz⟩ := u1.collapse.onto _ zy
    let ps : Fin 4 → M.Domain := Fin.cases s (Fin.cases p (Fin.cases q fun _ => r))
    let η : Env M₂ 4 := envₛ[⟨z,zy⟩, ⟨a,ay⟩, ⟨x,xy⟩, ⟨T,ty⟩]
    have vals : ∀ i, Rd_entry_d (ps i) (η.bound i).val J := by rowₛ
    let inc : Fin 3 → Fin 4 := Fin.castSucc
    have code := u1.agree_l Z vals (φ := φ.rename inc) (pr.bind_l fun i => .bound (inc i))
      ((Definitional.Formula.freeClosed_rename _ φ).mpr hc)
    have both := (u1.member_l Z vals 0 3).and_l Z u1.measures hw code
    haveₛ⟨e,fe,agree,tab⟩ := Ew_big_d.compatible_l Z u1.measures hw both tables
    haveₛ⟨ρ,env⟩ := u1.environment_l Z vals fe
    have mem := agree.1 ρ env
    rw [pr_mem_sat_l I k u1.target,pr_mem_sat_l I k u1.source.model] at mem
    have eq := agree.2 ρ env
    rw [Formula.satisfies_rename,Formula.satisfies_rename,
      read ob ly u1.target cl,read oa lx u1.source.model u1.source.amenable] at eq
    exact mem.trans ((tab _ _ _ (env 1) (env 2) (env 3) (ρ.bound 0).val).trans eq.symm)
  haveₛ⟨D,tab⟩ := ra_mc_exists_l Z (c := b) (C := Y) (ρ := a) (p := x) hw
  haveₛ⟨i,zero,_⟩ := hw.1.1
  have row : Rth_table_d k ω b Y a i a x D := .inl ⟨zero,tab⟩
  have sub := row.bounded_l Z hw cl.1 (ja_nat_subset_l Z hw ly ay) (u1.collapse.transitive _ ay)
  intro z
  exact ⟨fun h => (inside _ (u1.collapse.transitive _ ty _ h)).mp h,
    fun h => (inside _ (sub _ ((tab _).mpr h))).mpr h⟩

end YesMetaZFC.SetTheory.LargeCardinal
