import YesMetaZFC.SetTheory.LargeCardinal.Extender.TableNormal

/-! # 由坐标代入和原子测试恢复测度协调律
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y d P i a b r A V n t h H D F q p u α β μ : M.Domain}
variable {E B J s T U m : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (full : Ek_full_d ω d X) (row : Ek_reflect_d ω P d μ X Y E)
    (fam : Ek_family_d ω d μ E F)
include Z full row fam

/-- 表的坐标代入律同时确定测度族中各个支撑之间的推前。 -/
theoremₛ Ek_family_d.coherent_l : Es_coherent_d I ω d μ F := by
  intro m n q a b U V A mw nw fq fa cp av bu ar
  haveₛ⟨_,_,table,_,_,subst,_⟩ := row
  obtainₛ D,space := ⟪n ⟶ d⟫ using I
  obtainₛ B,read := ⟪s ∈ D | ∃ t ∈ A, Cp0_d(m,n,d,q,s,t)⟫
  have pull : Es_pull_d m n d q A B := fun s => (read _).trans
    (and_congr ((space _).trans ⟨fn0_of_function_l k,fn0_function_l k⟩) Iff.rfl)
  have law : Ek_preimage_d m n d q A B := by
    intro s t fs comp
    rw [pull,and_iff_right fs]
    exact ⟨fun ⟨u,ua,cu⟩ => cp0_unique_l Z.1 fq fs cu comp ▸ ua,fun ta => ⟨t,ta,comp⟩⟩
  have low : Eg_arity_d d n B := fun s h => ((pull s).mp h).1
  haveₛ⟨H,ah⟩ := table.total_l (full.test_l mw ar)
  haveₛ⟨J,bj⟩ := table.total_l (full.test_l nw low)
  have eq := subst _ mw _ nw _ _ _ _ _ fq ah bj law a b fa cp
  exact ⟨B,pull,((fam.at_l Z av fa).test_l Z table low bj).trans
    (eq.trans ((fam.at_l Z bu cp.1).test_l Z table ar ah).symm)⟩

/-- 序与等号两种原子测试只在指定元数上分离一次。 -/
theoremₛ Ek_family_d.atoms_l : Ea_atoms_d ω d μ F := by
  intro p n a U i r α β nw fa au ia rb
  haveₛ⟨_,_,table,_,_,_,_,lt,eq,_⟩ := row
  have atom : Ek_atom_d p ω d μ E := by cases p; exact lt; exact eq
  obtainₛ D,space := ⟪n ⟶ d⟫ using I
  obtainₛ T,read := ⟪s ∈ D | ea_test_sat_l[p] (d,i,r,s)⟫
  have test s : M.mem s T ↔ Fn0_d n d s ∧ Ea_test_d p d i r s :=
    (read s).trans (and_congr ((space _).trans ⟨fn0_of_function_l k,fn0_function_l k⟩) Iff.rfl)
  have ar : Eg_arity_d d n T := fun _ h => ((test _).mp h).1
  haveₛ⟨B,tb⟩ := table.total_l (full.test_l nw ar)
  have onSeed := atom _ nw _ (fa.bound_l ia).1 _ (fa.bound_l rb).1 _ _ tb
    (fun s fs => (test _).trans (and_iff_right fs)) a fa
  exact ⟨T,test,((fam.at_l Z au fa).test_l Z table ar tb).trans
    (onSeed.trans (ea_test_read_l p fa ia rb))⟩

end YesMetaZFC.SetTheory.LargeCardinal
