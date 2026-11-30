import YesMetaZFC.SetTheory.Pmax.Condition.PreparationBadCatalogueRecipe

/-! # 原初段坏壳集合的实际名称 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Model.Forcing.Internal
universe u
variable {M : Structure.{u}}

/-- 用壳层的规范名称和该行的实际名称，回收已分离的同一个坏壳集。 -/
theorem co_bad_catalog_values_l (CM : M.Models ZFC) {ω κ V B R z b : M.Domain}
    (O : Cond_order_d M B R z) {G : M.Domain → Prop} (g : Generic_d M B R z G) (bg : G b)
    (e : M.Domain → (extension_l M (ZFC.models_zf_l CM) B R z G).Domain)
    (ev : ∀ a s, Check_d M b a s → Qval_d M B R z G s (e a))
    {H A D : (extension_l M (ZFC.models_zf_l CM) B R z G).Domain} {ν : M.Domain}
    (vν : Qval_d M B R z G ν A)
    (get : ∀ x, (extension_l M (ZFC.models_zf_l CM) B R z G).mem x H ↔ Ng_mem_d M B R z G V x)
    (d : Co_bad_catalog_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l (preserves_zfc_l O CM g)))) (e ω) (e κ) H A D) :
    ∃ w k μ s,
      Check_d M b ω w ∧ Check_d M b κ k ∧ Ng_name_d M B V μ ∧ Qval_d M B R z G μ H ∧
      Qval_d M B R z G s D ∧
      Forces_d M B R z co_bad_catalog_s.code.erase ((co_bad_catalog_env_l w k μ ν).push s) b ∧
      Co_bad_recipe_d B R z w k μ ν s := by
  let Z := ZFC.models_zf_l CM
  let E := extension_l M Z B R z G
  let CE := preserves_zfc_l O CM g
  let IE := kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CE))
  obtain ⟨bB,bz⟩ := g.proper b bg
  obtain ⟨w,cw,nw,_⟩ := zf_check_l M Z bB ω
  obtain ⟨k,ck,nk,_⟩ := zf_check_l M Z bB κ
  obtain ⟨μ,nμ⟩ := ng_name_exists_l M Z B V
  obtain ⟨H',vH'⟩ := name_value_l (R := R) (z := z) (U := G) nμ.1
  have eH : H' = H := CE.1.eq_of_same_members _ _ (fun x => (ng_value_l O Z g nμ vH' x).trans (get x).symm)
  have vH : Qval_d M B R z G μ H := eH ▸ vH'
  have nν := qval_name_l vν
  obtain ⟨s,ns,recipe⟩ := co_bad_recipe_exists_l Z (R := R) (z := z) (w := w) (k := k) (A := ν) nμ.1
  have hn : ∀ i, Name_d M B (((co_bad_catalog_env_l w k μ ν).push s).bound i) :=
    Fin.cases ns (Fin.cases nw (Fin.cases nk (Fin.cases nμ.1 (fun _ => nν))))
  have fs := co_bad_recipe_force_l Z O nμ recipe hn bB bz
  obtain ⟨D',vD'⟩ := name_value_l (R := R) (z := z) (U := G) ns
  have d' : Co_bad_catalog_d IE (e ω) (e κ) H A D' :=
    co_bad_recipe_value_l Z O g nμ recipe (ev _ _ cw) (ev _ _ ck) vH vν vD'
  have eq : D' = D := CE.1.eq_of_same_members _ _ (fun x => (d' x).trans (d x).symm)
  exact ⟨w,k,μ,s,cw,ck,nμ,vH,eq ▸ vD',fs,recipe⟩

end YesMetaZFC.SetTheory.Pmax
