import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicatePureQuery
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaTuple
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateGradePairBlock
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFixedSyntax

/-! # 任意元数的一级公式共用一条理论列
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {X c R i n v η χ B N ξ K l : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
include Z

/-- 将任意元数的一级公式压到两槽。第一槽为查询点，第二槽存它与全部实参的记录。
将查询点置于记录开头，空实参列也可按相同方式处理。 -/
theoremₛ rgi_tuple_formula_l {l : Nat} {φ : Formula 1 l} (pr : Pr_sigma1_d φ) (hc : φ.FreeClosed) :
    ∃ ψ : Formula 1 2, Pr_sigma1_d ψ ∧ ψ.FreeClosed ∧
      ∀ {c X B R} (hs : Spred_d I c X B R), M.TransitiveSet X →
      ∀ η : Env (smdl_structure_l I (R := R) hs.1.2.1) 2,
        Formula.satisfies η ψ ↔ ∃ v : Fin l → M.Domain, (∀ i, M.mem (v i) X) ∧
          Rt_tuple_d (Fin.cases (η.bound 0).val v) (η.bound 1).val ∧ Rs_sat_d hs φ v := by
  let arg (i : Fin l) : Fin (2+l) := ⟨i.val,by omega⟩
  let idx (i : Fin 2) : Fin (2+l) := ⟨l+i.val,by omega⟩
  let cols : Fin (l+1) → Term (2+l) := Fin.cases (.bound (idx 0)) fun i => .bound (arg i)
  let tag := rt_tuple0_m cols (.bound (idx 1))
  have dt : tag.IsDelta0 := rt_tuple0_delta_l ..
  have ct : tag.FreeClosed := rt_tuple0_closed_l _ _ (Fin.cases rfl fun _ => rfl) rfl
  haveₛ⟨χ,s1,cl,law⟩ := pr_s1_guard_l (.pure dt) (pr_base_closed_l _ ct)
    (pr.bind_l fun i => .bound (arg i)) ((Definitional.Formula.freeClosed_rename arg φ).mpr hc)
  refine ⟨rt_exists_m l χ,s1.rt_exists_l (n := l),(rt_exists_closed_l _).mpr cl,?_⟩
  intro c X B R hs tr η
  let N := smdl_structure_l I (R := R) hs.1.2.1
  have read (v : Fin l → N.Domain) :
      Formula.satisfies (rt_push_d η l v) χ ↔
      Rt_tuple_d (Fin.cases (η.bound 0).val (fun i => (v i).val)) (η.bound 1).val ∧
        Rs_sat_d hs φ (fun i => (v i).val) := by
    let ξ := rt_push_d η l v
    have old (i : Fin 2) : (ξ.bound (idx i)).val = (η.bound i).val := congrArg Subtype.val (rt_push_old_l η v i)
    have new (i : Fin l) : (ξ.bound (arg i)).val = (v i).val := congrArg Subtype.val (rt_push_new_l η v i)
    refine (law ξ).trans (and_congr ((pr_base_sat_l I k hs tr ξ _ dt).trans ?_) ?_)
    · refine (rt_tuple0_sat_l Z.1 ..).trans (iff_of_eq ?_)
      have same : (fun i => (cols i).eval (pr_env_l I (hs := hs) ξ)) =
          Fin.cases (η.bound 0).val (fun i => (v i).val) :=
        funext (Fin.cases (old 0) new)
      rw [same]
      exact congrArg (Rt_tuple_d _) (old 1)
    change Formula.satisfies ξ (φ.rename arg) ↔ _
    rw [Formula.satisfies_rename]
    exact (rs_sat_iff_l hs hc _).symm.trans (iff_of_eq (congrArg (Rs_sat_d hs φ) (funext new)))
  rw [rt_exists_sat_l]
  constructor
  · rintro ⟨v,ok⟩
    exact ⟨fun i => (v i).val,fun i => (v i).property,(read v).mp ok⟩
  rintro ⟨v,inside,tag,ok⟩
  exact ⟨fun i => ⟨v i,inside i⟩,(read _).mpr ⟨tag,ok⟩⟩

end YesMetaZFC.SetTheory.InnerModel
