import YesMetaZFC.SetTheory.LargeCardinal.Extender.TableCoherence
import YesMetaZFC.SetTheory.LargeCardinal.Extender.CriticalPoint
import YesMetaZFC.SetTheory.Filter.Finite

/-! # 低支撑测度的主性
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y d g P i x y a n t h H D F μ E B C s T U : M.Domain}
variable {T' : M.Domain}

open FilterZF

set_predicate Ek_fixed_d / ek_fixed_m (D a i B) in M :=
  ⟪∀ s, s ∈ B ↔ s ∈ D ∧ ∃ x, rd_entry0_sat_l(i,x,a) ∧ rd_entry0_sat_l(i,x,s)⟫

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (full : Ek_full_d ω d X) (row : Ek_reflect_d ω P d μ X Y E)
    (fam : Ek_family_d ω d μ E F)
include Z full row fam

/-- 对每个 i 取柱集 s(i)=a(i)。其像在 a 处为真，所以原柱集属于对应测度。
用内部有限交取得同时固定全部坐标的集合。 -/
theoremₛ Ek_family_d.positive_l (hw : M.IsOmega ω) : Ep_positive_d ω d X F := by
  intro n a U D B nw fa sp au _ bd ab
  have all := row
  haveₛ⟨dm,om,table,_,_,_,_,_,_,constant,_⟩ := all
  have big := fa.mono_target_l (om.transitive _ dm)
  have fiber := fam.at_l Z au big
  have filter := (fiber.maximal_l Z hw full row nw big sp).1
  obtainₛ (point) g,fg,gs := ⟪i ∈ n ↦ T ∈ U | Ek_fixed_d(D,a,i,T)⟫ using I
  case value =>
    intro i hi
    haveₛ⟨x,xd,ix⟩ := fa.2.1 _ hi
    obtainₛ T,read := ⟪s ∈ D | rd_entry0_sat_l(i,x,s)⟫
    have ar : Eg_arity_d d n T := fun t h => (sp _).mp ((read _).mp h).1
    haveₛ⟨H,th⟩ := table.total_l (full.test_l nw ar)
    have hit := (constant _ nw _ hi _ xd _ _ th (fun t ft =>
      (read _).trans (and_iff_right ((sp _).mpr ft))) a big).mpr ix
    have law : Ek_fixed_d D a i T := by
      intro s
      refine (read s).trans (and_congr_right fun _ => ⟨fun sx => ⟨x,ix,sx⟩,?_⟩)
      rintro ⟨y,iy,sy⟩
      exact (fn0_function_l k fa).1.2 _ _ _ iy ix ▸ sy
    exact ⟨T,(fiber.test_l Z table ar th).mpr hit,law,
      fun T' h => Z.1.eq_of_same_members T T' fun t => (law t).trans (h t).symm⟩
  haveₛ⟨C,cu,meet⟩ := finite_meet_l Z hw filter.base_l n nw g (fn0_of_function_l k fg)
  refine filter.2.2.1 C B cu ?_ bd
  intro s sc
  have fs := (sp _).mp (filter.1 _ cu _ sc)
  suffices a = s from this ▸ ab
  apply fa.ext_l Z.1 fs
  intro i hi
  haveₛ⟨T,_,it⟩ := fg.2.2 _ hi
  exact ((((gs _ _).mp it).2 s).mp (meet i T hi it _ sc)).2

end YesMetaZFC.SetTheory.LargeCardinal
