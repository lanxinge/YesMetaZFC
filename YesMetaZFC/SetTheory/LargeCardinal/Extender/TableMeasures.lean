import YesMetaZFC.SetTheory.LargeCardinal.Extender.TableComposition

/-! # 把有限元反射表的各个支撑读作测度族
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y S d P a V n t h F μ E B Q U W K m : M.Domain}

/-- a 对同元数测试的回答。使用表的实际输出作见证。 -/
set_predicate Ek_fiber_d / ek_fiber_m (d n E a U) in M :=
  ⟪∀ X, X ∈ U ↔ Eg_arity_d(d,n,X) ∧ Eg_test_d(E,a,X)⟫

set_predicate Ek_measure_d / ek_measure_m (ω d μ E a U) in M :=
  ⟪∃ n ∈ ω, Fn0_d(n,μ,a) ∧ Ek_fiber_d(d,n,E,a,U)⟫

structure Ek_family_d (ω d μ E F : M.Domain) : Prop where
  total : ∀ n a, M.mem n ω → Fn0_d n μ a → ∃ U, Rd_entry_d a U F
  unique : ∀ a U V, Rd_entry_d a U F → Rd_entry_d a V F → U = V
  read : ∀ a U, Rd_entry_d a U F → Ek_measure_d ω d μ E a U

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
include Z

/-- 不需要从每个支撑中选取一个测度，所有纤维都由同一公式唯一刻画。 -/
theoremₛ ek_family_l (hw : M.IsOmega ω) (d μ E : M.Domain) :
    ∃ F, M.IsSetFunction I F ∧ Ek_family_d ω d μ E F := by
  haveₛ⟨K,space⟩ := ZF.fseq_space_exists_l I Z hw d
  haveₛ⟨S,seq⟩ := ZF.fseq_space_exists_l I Z hw μ
  obtainₛ P,pow := ⟪𝒫(K)⟫
  obtainₛ Q,top := ⟪𝒫(P)⟫
  obtainₛ (point) F,fn,read := ⟪a ∈ S ↦ U ∈ Q | Ek_measure_d(ω,d,μ,E,a,U)⟫ using I
  case value =>
    intro a as'
    haveₛ⟨n,nw,fa⟩ := (seq _).mp as'
    have low X (h : Eg_arity_d d n X) := (pow X).mpr fun t ht =>
      (space _).mpr ⟨n,nw,fn0_function_l k (h t ht)⟩
    obtainₛ U,spec := ⟪X ∈ P | Eg_arity_d(d,n,X) ∧ Eg_test_d(E,a,X)⟫
    have fiber : Ek_fiber_d d n E a U := fun X => (spec _).trans
      (and_iff_right_of_imp fun h => low _ h.1)
    refine ⟨U,(top _).mpr fun X xu => ((spec _).mp xu).1,⟨n,nw,fn0_of_function_l k fa,fiber⟩,?_⟩
    rintro V ⟨m,_,fb,other⟩
    obtain rfl := (fn0_of_function_l k fa).domain_eq_l Z.1 fb
    exact Z.1.eq_of_same_members U V fun X => (fiber X).trans (other X).symm
  exact ⟨F,fn.1,fun n a nw fa => ((fn.2.1 a).mp
    ((seq a).mpr ⟨n,nw,fn0_function_l k fa⟩)),fn.1.2,fun _ _ h => ((read _ _).mp h).2⟩

theoremₛ Ek_family_d.at_l (fam : Ek_family_d ω d μ E F)
    (au : Rd_entry_d a U F) (fa : Fn0_d n μ a) : Ek_fiber_d d n E a U := by
  haveₛ⟨m,_,fm,fiber⟩ := fam.read _ _ au
  exact fm.domain_eq_l Z.1 fa ▸ fiber

theoremₛ Ek_fiber_d.test_l (table : Ek_table_d ω d μ V W E)
    (fiber : Ek_fiber_d d n E a U) (ar : Eg_arity_d d n X) (xy : Rd_entry_d X Y E) :
    M.mem X U ↔ M.mem a Y := by
  refine (fiber _).trans ⟨?_,fun h => ⟨ar,Y,xy,h⟩⟩
  rintro ⟨_,B,xb,ab⟩
  exact table.unique_l k xb xy ▸ ab

end YesMetaZFC.SetTheory.LargeCardinal
