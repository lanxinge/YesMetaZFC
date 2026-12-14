import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MouseHull
import YesMetaZFC.SetTheory.Ord.FiniteParameterOrder

/-! # 单测度鼠模型的最小生成数据

先在临界点以下取最小生成界，再在该界的有限序数参数中取降序字典序最小元。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}}

variable (k : M.Models KP) in
set_predicate Dj_std1_d / dj_std1_m (ω D X U ρ p) in M using k, k.1 :=
  ⟪Dj_gen1_d(ω,D,X,U,ρ,p) ∧
    (∀ σ q, Dj_gen1_d(ω,D,X,U,σ,q) → (esp_eq(ρ,σ) ∨ ρ ∈ σ)) ∧
    ∀ q, Dj_gen1_d(ω,D,X,U,ρ,q) → (esp_eq(p,q) ∨ Op_lt_d(p,q))⟫

theoremₛ Dj_mouse1_d.standard_l (Z : M.Models ZF) {ω D X U}
    (hw : M.IsOmega ω) (m : Dj_mouse1_d (ZF.modelsKP Z) ω D X U) :
    ∃ ρ p, Dj_std1_d (ZF.modelsKP Z) ω D X U ρ p := by
  let k := ZF.modelsKP Z
  let K := ZF.models_kpi_l Z
  have st := dj_stage0_iff_l.mp m.1
  obtain_dep ⟨ρ₀,p₀,h₀⟩ := m.2.2.2
  obtainₛ C, hC := ⟪σ ∈ D | ∃ q, Dj_gen1_d(ω, D, X, U, σ, q)⟫
  have memC σ : M.mem σ C ↔ ∃ q, Dj_gen1_d k ω D X U σ q :=
    (hC σ).trans
      ⟨And.right,fun h => ⟨h.elim fun _ g => g.1,h⟩⟩
  obtain_dep ⟨ρ,ρC,min⟩ := KP.mem_minimal_exists_d k ⟨ρ₀,(memC ρ₀).mpr ⟨p₀,h₀⟩⟩
  obtain_dep ⟨p,hp⟩ := (memC ρ).mp ρC
  obtain_dep ⟨_,_,hX⟩ := st.level
  have tr := ja_value_trans_l K hX
  obtain_dep ⟨δ,oδ,memδ⟩ := KP.ordinal_part_l k tr
  obtainₛ P, hP := ⟪q ∈ X | Dj_gen1_d(ω, D, X, U, ρ, q)⟫
  have memP q : M.mem q P ↔ Dj_gen1_d k ω D X U ρ q :=
    (hP q).trans ⟨And.right,fun g => ⟨g.parameter_mem_l,g⟩⟩
  obtain_dep ⟨q,hq,least⟩ := op_least_l Z (kp_pair_l k) hw oδ ⟨p,(memP p).mpr hp⟩ (fun u hu => by
    have g := (memP u).mp hu
    exact ⟨g.2.1,fun x hx => (memδ x).mpr ⟨tr u g.parameter_mem_l x hx,g.2.2.1 x hx⟩⟩)
  refine ⟨ρ,q,(memP q).mp hq,?_,fun u hu => least u ((memP u).mpr hu)⟩
  intro σ u h
  rcases st.ordinal.compare_eq_l Z.1 hp.1 h.1 with e | lt | gt
  · exact .inl e
  · exact .inr lt
  · exact (min σ ((memC σ).mpr ⟨u,h⟩) gt).elim

theoremₛ Dj_std1_d.unique_l {k} {ω D X U ρ σ p q} (od : M.IsOrdinal D)
    (h : Dj_std1_d k ω D X U ρ p) (g : Dj_std1_d k ω D X U σ q) : ρ = σ ∧ p = q := by
  have eq : ρ = σ := by
    rcases h.2.1 σ q g.1 with e | lt
    · exact e
    rcases g.2.1 ρ p h.1 with e | gt
    · exact e.symm
    exact (KP.mem_irrefl_d k σ ((od.mem g.1.1).transitive ρ lt σ gt)).elim
  subst σ
  refine ⟨rfl,?_⟩
  rcases h.2.2 q g.1 with e | lt
  · exact e
  rcases g.2.2 p h.1 with e | gt
  · exact e.symm
  exact (lt.asymm_l k g.1.2.2.1 gt).elim

end YesMetaZFC.SetTheory.InnerModel
