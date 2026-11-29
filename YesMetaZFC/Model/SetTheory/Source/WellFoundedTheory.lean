import YesMetaZFC.Model.SetTheory.Internal.WellFoundedSyntax
import YesMetaZFC.Model.SetTheory.Source.Theory

/-! # 良基背景中原生分离实现全部实际公式码 -/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local notation "I" => kp_pair_l (ZF.modelsKP Z)

/-- 用真实程序的有限坐标选择原生赋值，再把被分离的变量送到同一程序的更新槽位。
    分离结论覆盖背景中的全部完整赋值图。 -/
theorem sc_separation_of_schema_l (wf : WellFounded M.mem) {ω c X R : M.Domain} (hw : M.IsOmega ω)
    (src : Smem_d I c X R) (tr : M.TransitiveSet X)
    (sep : Sep_schema_d (smdl_structure_l I (R := R) src.1.2.1))
    {E F n r i f D : M.Domain} (space : M.IsFunctionSpace I E ω X) (program : Sfm_d I ω n F)
    (hr : M.mem r n) (hi : M.mem i ω) (hf : M.mem f E) (hD : M.mem D X) :
    ∃ A, M.mem A X ∧ Sr_sep_d I X R E F n r i f D A := by
  classical
  let L := smdl_structure_l I (R := R) src.1.2.1
  let D₀ : L.Domain := ⟨D,hD⟩
  obtain ⟨m,v,φ,_,vw,closed,read⟩ := sfm_decompile_l Z wf hw program hr
  have fn := (space f).mp hf
  obtain ⟨a,values⟩ := Classical.axiomOfChoice (fun k : Fin m => fn.2.2 (v k) (vw k))
  let ρ : Env L m := ⟨fun k => ⟨a k,(values k).1⟩,fun _ => D₀⟩
  let s (k : Fin m) : Term (m+1) := if v k = i then .newest else .bound k.succ
  let ψ : UnarySchema m := {
    body := φ.bind s
    freeClosed := (Definitional.Formula.freeClosed_bind_iff_of_closed s
      (fun k => by simp [s,apply_ite]) φ).mpr closed }
  have ext := rf_ext_mem_l I Z.1 tr src
  have test (x : L.Domain) {g : M.Domain} (u : Senv_update_d I f i x.val g) :
      Ssat_d I X R E F n r g ↔ ψ.denote ρ x := by
    change Ssat_d I X R E F n r g ↔ Formula.satisfies (ρ.push x) (φ.bind s)
    rw [Formula.satisfies_bind]
    apply read X R E c g src.1 ext space ((space g).mpr (u.function_l I fn hi x.property))
    intro k
    by_cases eq : v k = i
    · simp only [Definitional.Env.substitute,s,if_pos eq]
      exact (u.2 _ _).mpr (Or.inl ⟨eq,rfl⟩)
    · simp only [Definitional.Env.substitute,s,if_neg eq]
      exact (u.2 _ _).mpr (Or.inr ⟨eq,(values k).2⟩)
  obtain ⟨A,spec⟩ := sep ψ ρ D₀
  refine ⟨A.val,A.property,(ssep_relation_l I tr src hD A.property).mpr ?_⟩
  intro x
  have mem (a b : L.Domain) := smem_member_l I src.1 src.2 a b
  constructor
  · intro xA
    let y : L.Domain := ⟨x,tr A.val A.property x xA⟩
    obtain ⟨yd,truth⟩ := (spec y).mp ((mem y A).mpr xA)
    obtain ⟨g,u,_⟩ := senv_update_exists_l I Z fn hi y.property
    exact ⟨(mem y D₀).mp yd,g,u,(test y u).mpr truth⟩
  · rintro ⟨xd,g,u,truth⟩
    let y : L.Domain := ⟨x,tr D hD x xd⟩
    exact (mem y A).mp ((spec y).mpr ⟨(mem y D₀).mpr xd,(test y u).mp truth⟩)

theorem sc_theory_of_schema_l (wf : WellFounded M.mem) {ω c X R : M.Domain} (hw : M.IsOmega ω)
    (src : Smem_d I c X R) (tr : M.TransitiveSet X)
    (sep : Sep_schema_d (smdl_structure_l I (R := R) src.1.2.1)) (alg : Sc_algebra_d X) : Sc_theory_d I ω X R :=
  ⟨fun _ _ _ _ _ _ _ => sc_separation_of_schema_l Z wf hw src tr sep,
    (sc_algebra_mem_l I (ZF.modelsKP Z) src tr).mpr alg⟩

end YesMetaZFC.SetTheory.Internal
