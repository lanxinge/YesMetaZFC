import YesMetaZFC.SetTheory.LargeCardinal.Iteration.System

/-! # 带标号投影的实际函数列

一个共同的代表图决定各阶段的去标号投影。每个投影由其入口唯一决定，
因而用替代收集整列，不需要对阶段作选择。
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}

set_predicate It_project_d / it_project_m (r i f) in M :=
  ⟪(∀ p ∈ f, ∃ x y, kpair_sat_l(p, x, y)) ∧
    (∀ x y, rd_entry_sat_l(x, y, f) ↔ ∃ a, kpair_sat_l(a, i, x) ∧ rd_entry_sat_l(a, y, r))⟫

theorem It_project_d.unique_l (hE : Extensional M) {r i f g : M.Domain}
    (hf : It_project_d r i f) (hg : It_project_d r i g) : f = g := by
  have sub f g (hf : It_project_d r i f) (hg : It_project_d r i g) p (hp : M.mem p f) : M.mem p g := by
    obtain_dep ⟨x, y, hx⟩ := hf.1 p hp
    obtain_dep ⟨q, hq, hqg⟩ := (hg.2 x y).mpr ((hf.2 x y).mp ⟨p, hx, hp⟩)
    exact kpair_unique_l M hE hq hx ▸ hqg
  exact hE.eq_of_same_members f g fun p => ⟨sub f g hf hg p, sub g f hg hf p⟩

theorem it_projects_l (hZF : M.Models ZF) {B r : M.Domain} (total : ∀ i, M.mem i B → ∃ f, It_project_d r i f) :
    ∃ P, M.IsSetFunction (kp_pair_l (ZF.modelsKP hZF)) P ∧ M.IsDomainOf (kp_pair_l (ZF.modelsKP hZF)) B P ∧
      ∀ i f, Rd_entry_d i f P ↔ M.mem i B ∧ It_project_d r i f := by
  let I := kp_pair_l (ZF.modelsKP hZF)
  let φ : BinarySchema 1 := { code := closedₛ it_project_m (.bound 2) (.bound 1) .newest }
  let ρ : Env M 1 := ⟨fun _ => r, fun _ => r⟩
  have sat i f : φ.denote ρ i f ↔ It_project_d r i f := readₛ it_project_sat_l hZF.1 ..
  have ht i hi := (total i hi).imp (fun f hf => (sat i f).mpr hf)
  have unique i f g (hf : φ.denote ρ i f) (hg : φ.denote ρ i g) : f = g :=
    ((sat i f).mp hf).unique_l hZF.1 ((sat i g).mp hg)
  obtain_dep ⟨D, hd⟩ := ZF.exists_functionalImage hZF φ ρ B ht unique
  obtain_dep ⟨P, hp, ps⟩ := ZF.exists_setFunctionFromTo_of_denote hZF I φ ρ ht (fun i _ => unique i)
    (fun i f hi hf => (hd f).mpr ⟨i, hi, hf⟩)
  exact ⟨P, hp.1, hp.2.1, fun i f => (ps i f).trans (and_congr_right fun _ => sat i f)⟩

end YesMetaZFC.SetTheory.LargeCardinal
