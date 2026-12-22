import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaReflection
import YesMetaZFC.SetTheory.FunctionRetraction

/-! # 可数闭传递集上的有界嵌入

可数集的像恰是逐点像。对遗传可数集用隶属极小反例消去逐点像。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω N W H σ f X V F B G μ A P D c c' π j' t' R S T ν : M.Domain}
variable {Y Y' κ ξ θ χ ζ d x y a b α β U E h t u g p q r s i j X' N' D' W' H' T' R' E' L Q γ γ' τ ρ : M.Domain}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

variable (hw : M.IsOmega ω) (tn : M.TransitiveSet N) (cl : Rd_closed_d N)
    (wn : M.mem ω N) (map : Ra_delta_map_d k N W σ)
    (closed : ∀ f, Fn0_d ω N f → M.mem f N)
include hw tn cl wn map closed

theoremₛ Ra_delta_map_d.countable_image_l (sub : M.MemberSubset A N)
    (size : M.CardinalLessOrEqual I A ω) :
    ∃ B, Rd_entry_d A B σ ∧ ∀ y, M.mem y B ↔ ∃ x, M.mem x A ∧ Rd_entry_d x y σ := by
  by_cases ne : ∃ a, M.mem a A
  · obtain_dep ⟨a,aa⟩ := ne
    obtain_dep ⟨i,inj⟩ := size
    obtain_dep ⟨f,ff,back⟩ := ZF.injection_retract_l I Z inj (fun _ h => h) aa
    have fn := closed f ((fn0_of_function_l k ff).mono_target_l sub)
    have ran : Rd_fun_d .range f f f A := by
      refine fun x => ⟨fun xa => ?_,fun ⟨_,h⟩ => ff.output_mem_of_pairMember h⟩
      obtain_dep ⟨m,_,xm⟩ := inj.1.2.2 x xa
      exact ⟨m,back x m xm⟩
    have an := cl .range f f f fn fn fn A ran
    obtain_dep ⟨B,_,ab⟩ := map.inject.1.2.2 A an
    obtain_dep ⟨g,_,fg⟩ := map.inject.1.2.2 f fn
    have out : Rd_fun_d .range g g g B := by
      transferₛ from ran via map.delta using [fg,fg,fg,ab,k,rd_graph_delta_l,rd_graph_closed_l] reading rd_graph_sat_l
    have gg : Fn0_d ω B g := by
      transferₛ from (fn0_of_function_l k ff) via map.delta using [map.omega_l k Z hw wn,ab,fg,fn0_delta_l] reading fn0_sat_l
    refine ⟨B,ab,fun y => ⟨fun yb => ?_,?_⟩⟩
    · obtain_dep ⟨m,my⟩ := (out y).mp yb
      have mw := (gg.bound_l my).1
      obtain_dep ⟨x,xa,mx⟩ := ff.2.2 m mw
      obtain_dep ⟨v,_,xv⟩ := map.inject.1.2.2 x (sub _ xa)
      have ii := map.natural_l Z hw tn mw (tn _ wn _ mw)
      have mv : Rd_entry_d m v g := by
        transferₛ from mx via map.delta using [ii,xv,fg,rd_entry0_delta_l] reading rd_entry0_sat_l
      exact ⟨x,xa,(fn0_function_l k gg).1.2 _ _ _ mv my ▸ xv⟩
    · rintro ⟨x,xa,xy⟩
      transferₛ from xa via map.delta using [xy,ab] reading Formula.satisfies_mem_iff
  · obtain_dep ⟨z,zero,zw⟩ := hw.1.1
    have eq := Z.1.eq_of_same_members A z fun x =>
      iff_of_false (fun h => ne ⟨x,h⟩) (zero x)
    obtain rfl := eq
    exact ⟨A,map.natural_l Z hw tn zw (tn _ wn _ zw),
      fun y => iff_of_false (zero y) (fun ⟨x,h,_⟩ => zero x h)⟩

theoremₛ Ra_delta_map_d.fixed_countable_l (size : M.CardinalLessOrEqual I A ω)
    (all : ∀ x, M.mem x A → Rd_entry_d x x σ) : Rd_entry_d A A σ := by
  have sub x hx := map.inject.1.input_mem_of_pairMember (all x hx)
  obtain_dep ⟨B,ab,im⟩ := map.countable_image_l Z hw tn cl wn closed sub size
  have eq := Z.1.eq_of_same_members B A fun y => (im y).trans
    ⟨fun ⟨x,xa,xy⟩ => map.inject.1.1.2 _ _ _ (all x xa) xy ▸ xa,fun ya => ⟨y,ya,all y ya⟩⟩
  exact eq ▸ ab

theoremₛ Ra_delta_map_d.fixed_transitive_l (tr : M.TransitiveSet A)
    (size : M.CardinalLessOrEqual I A ω) :
    Rd_entry_d A A σ ∧ ∀ x, M.mem x A → Rd_entry_d x x σ := by
  suffices fixed : ∀ x, M.mem x A → Rd_entry_d x x σ from
    ⟨map.fixed_countable_l Z hw tn cl wn closed size fixed,fixed⟩
  obtainₛ P,read := ⟪x ∈ A | ¬ rd_entry0_sat_l(x,x,σ)⟫
  intro x xa
  apply Classical.byContradiction
  intro bad
  obtain_dep ⟨u,up,min⟩ := KP.mem_minimal_exists_d k ⟨x,(read x).mpr ⟨xa,bad⟩⟩
  obtain ⟨ua,out⟩ := (read u).mp up
  obtain_dep ⟨f,inj⟩ := size
  obtainₛ g,inc := ⟪u ↪ A⟫ using I via (tr u ua)
  exact out (map.fixed_countable_l Z hw tn cl wn closed (ZF.exists_compositionInjection Z I inc inj)
    (fun y yu => Classical.byContradiction fun h => min y ((read y).mpr ⟨tr u ua y yu,h⟩) yu))

end YesMetaZFC.SetTheory.InnerModel
