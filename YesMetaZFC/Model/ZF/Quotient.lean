import YesMetaZFC.Model.ZF
import YesMetaZFC.Model.SetTheory.ProjectBounded
import YesMetaZFC.Model.SetTheory.ClosedFormula

/-! # 秩模型的外延商

同一集合的各棵树按双模拟取商。隶属关系按双模拟同余下降，
原语言闭句由成员满射传递到商上。
-/
namespace YesMetaZFC.Model.RankModel
open Zermelo SetTheory SetTheory.Definitional Project
universe u

noncomputable def rk_setoid : Setoid rk_structure.{u}.Domain where
  r a b := V.eq a.val b.val
  iseqv := ⟨fun a => V.eq_refl a.val, V.eq_symm, V.eq_trans⟩

noncomputable abbrev rk_class (a : rk_structure.{u}.Domain) : Quotient rk_setoid.{u} :=
  Quotient.mk rk_setoid a

/-- 从树代表的隶属关系直接定义商上的 ZF 地模型。 -/
noncomputable def rk_ground : SetTheory.Structure.{u+1} where
  Domain := Quotient rk_setoid.{u}
  nonempty := ⟨rk_class ⟨V.empty, rk_domain_empty⟩⟩
  mem := Quotient.lift₂ (fun a b : rk_structure.{u}.Domain => a.val ∈ b.val)
    (fun _ _ _ _ h k => propext (V.mem_congr h k))

theorem rk_ground_ext : Extensional rk_ground.{u} := by
  constructor
  intro x y h
  obtain ⟨a, rfl⟩ := Quotient.exists_rep x
  obtain ⟨b, rfl⟩ := Quotient.exists_rep y
  apply Quotient.sound
  apply V.ext
  intro z
  exact ⟨fun hz => (h (rk_class ⟨z, rk_domain_mem Classical.em a.property hz⟩)).mp hz,
    fun hz => (h (rk_class ⟨z, rk_domain_mem Classical.em b.property hz⟩)).mpr hz⟩

/-- 商映射满射且保持、反映隶属。闭句无自由参数，任意赋值都给出相同真值。 -/
theorem rk_ground_zf : rk_ground.{u}.Models ZF := by
  refine ⟨rk_ground_ext, fun s hs f => ?_⟩
  let ρ : SetTheory.Env rk_structure.{u} 0 := ⟨Fin.elim0, fun _ => ⟨V.empty, rk_domain_empty⟩⟩
  let π : rk_structure.{u}.Domain → rk_ground.{u}.Domain := rk_class
  have onto : Function.Surjective π := fun x => Quotient.exists_rep x
  have read := (formula_image_l (M := rk_structure) (N := rk_ground) π onto
    (fun _ _ => Iff.rfl) s.formula ρ).mp (rk_project_zf hs ρ.free)
  let τ : SetTheory.Env rk_ground.{u} 0 := ⟨Fin.elim0, f⟩
  have hb : (image_env_l π ρ).bound = τ.bound := funext fun i => i.elim0
  apply (ClosedFormula.denote_of_open s.formula s.freeClosed τ).mp
  rw [← hb]
  exact (ClosedFormula.denote_of_open s.formula s.freeClosed (image_env_l π ρ)).mpr read

end YesMetaZFC.Model.RankModel
