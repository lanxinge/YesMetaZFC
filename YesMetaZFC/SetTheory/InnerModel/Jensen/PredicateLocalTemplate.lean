import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateTraceSigma
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateTestTemplates
import YesMetaZFC.SetTheory.InnerModel.Jensen.RelationLocal

/-! # 传递层内的 Σ₁ 模板在大层上是有界公式

显式给定载体 W 和谓词迹 A 后，将每个存在量词限制到 W。
即使外层只含 W 和 A 而不含 W 的所有元素，仍可取得整张二元表。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

variable {W C A c R : M.Domain} (k : M.Models KP)

include k in
theoremₛ Rd_local_d.sigma_l (h : Rd_local_d W C) (ac : M.mem A C) (hs : Spred_d I c W A R)
    {φ : Formula 1 2} (pr : Pr_sigma1_d φ) (cl : φ.FreeClosed)
    {D : M.Domain → M.Domain → Prop}
    (read : ∀ ρ : Env (smdl_structure_l I (R := R) hs.1.2.1) 2, Formula.satisfies ρ φ ↔
      D (ρ.bound 0).val (ρ.bound 1).val) : ∃ F, M.mem F C ∧ Rw_rel_d D W F := by
  obtain_dep ⟨q,dq,cq,sat⟩ := pr_trace_sigma_l I pr cl (m := 4) (Fin.cases 1 (fun _ => 0))
    (.bound 2) (.bound 3) rfl rfl
  let ψ : Delta0BinarySchema 2 := { code := closedₛ[cq] q, delta0 := deltaₛ dq }
  let ρ : Env M 2 := ⟨Fin.cases W (fun _ => A),fun _ => W⟩
  obtain_dep ⟨F,fc,rel⟩ := h.table_l k ψ ρ (Fin.cases (h.self_l k) (fun _ => h.subset_l k ac hs.2.1))
  refine ⟨F,fc,fun p => (rel p).trans (exists_congr fun x => and_congr_right fun xw =>
    exists_congr fun y => and_congr_right fun yw => and_congr_right fun _ => ?_)⟩
  let σ : Env (smdl_structure_l I (R := R) hs.1.2.1) 2 :=
    ⟨Fin.cases ⟨x,xw⟩ (fun _ => ⟨y,yw⟩),fun _ => ⟨x,xw⟩⟩
  simp only [ψ,schema_read]
  let η := (ρ.push x).push y
  have env : Pr_trace_env_d I (hs := hs) (Fin.cases 1 (fun _ => 0)) (.bound 2) (.bound 3) σ η :=
    ⟨h.trans,fun _ u => u,Fin.cases ⟨rfl,xw⟩ (fun _ => ⟨rfl,yw⟩),fun _ _ => Iff.rfl⟩
  obtain ⟨sound,complete⟩ := sat k hs h.trans σ
  refine Iff.trans ⟨sound η env,?_⟩ (read σ)
  intro yes
  obtain_dep ⟨_,cover⟩ := complete yes
  exact cover η env fun z _ => z.property

end YesMetaZFC.SetTheory.InnerModel
