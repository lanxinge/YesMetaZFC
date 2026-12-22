import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateTermBuild
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateChoice

/-! # 从一元操作与序数叶生成的闭壳编号

项的零号指令读取 J。给定包含 J 及载体 X 的 Jensen 层，
在其中从每个成功项的编号中选择一个，便得到整壳的实际单射。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable {ω A a X b Y θ κ V Q h L i x y : M.Domain}

variable {J p B : M.Domain}

/-- 编号图和求值操作可以不属于被编号的旧层。 -/
theoremₛ ja_term_number_l (ob : M.IsOrdinal b) (lb : Ja_value_d A b B)
    (xb : M.mem X B) (kb : M.mem κ B) (jb : M.mem J B) (pb : M.mem p B)
    (qb : M.mem Q B) (hb : M.mem h B) (pair : Ra_pairing_d k κ Q h)
    (fn : M.IsSetFunction I J)
    (total : ∀ x, M.mem x X → ∃ i, Ra_term_d κ J p Q h X i x) :
    ∃ f, M.mem f B ∧ M.IsSetInjectionFromTo I f X κ := by
  let φ : Delta0BinarySchema 6 := {
    code := closedₛ ra_term_m (.bound 2) (.bound 3) (.bound 4) (.bound 5)
      (.bound 6) (.bound 7) (.bound 1) .newest
    delta0 := deltaₛ ra_term_delta_l .. }
  let ρ : Env M 6 := ⟨fun i => [κ,J,p,Q,h,X].get i,fun _ => X⟩
  have sat i y : φ.toBinarySchema.denote ρ i y ↔ Ra_term_d κ J p Q h X i y := readₛ ra_term_sat_l k ..
  obtain_dep ⟨f,fb,hf,choose⟩ := ja_uniform_l Z ob lb xb kb φ ρ
    (Fin.cases kb (Fin.cases jb (Fin.cases pb (Fin.cases qb (Fin.cases hb (Fin.cases xb (fun i => i.elim0)))))))
    (fun y yx => (total y yx).imp fun i hit => ⟨hit.1,(sat i y).mpr hit⟩)
  exact ⟨f,fb,fn0_function_l k hf,fun x y i xi yi =>
    ((sat i x).mp (choose x i xi)).unique_l Z pair fn ((sat i y).mp (choose y i yi))⟩

end YesMetaZFC.SetTheory.InnerModel
