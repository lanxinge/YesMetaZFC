import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverStageMoveChain
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureRegularity
import YesMetaZFC.SetTheory.InnerModel.Recursion.Injection
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateAcceptability
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFinite

/-! # 同一移位上短单射的无界性

若源层逐点含有 ξ 到 v 的单射（ξ<κ），目标层的 κ² 码又都回到
κ 上的原测度层，则单个源层元素不但不能收齐这些单射，甚至不能对
共尾多个 ξ 含有这样的单射。这里只用有界公式搬运；目标层没有
对源层全称存在断言的额外保真假设。 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {κ v δ X W H T m V : M.Domain}
variable (k : M.Models KP) in
set_predicate Dj_scale_cut_d / dj_scale_cut_m (κ v H) in M using (kp_pair_l k), k, k.1 :=
  ⟪(∀ ξ ∈ κ, ∃ f ∈ H, Formula.satisfies_isInjectionFromTo_iff(f,ξ,v)) ∧
    ∀ D ∈ H, ∃ i ∈ κ, ∀ ξ ∈ κ, i ∈ ξ → ∀ f ∈ D,
      ¬ Formula.satisfies_isInjectionFromTo_iff(f,ξ,v)⟫

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z

include Z in
theoremₛ Dj_bounded_map_d.scale_cut_l
    (s : Dj_bounded_map_d H T m) (src : Dj_stage_d κ X W)
    (vk : M.mem v κ) (kd : M.mem κ δ)
    (move : Rd_entry_d κ δ m) (fix : Rd_entry_d v v m)
    (od : M.IsOrdinal δ) (level : Ra_level_d V T)
    (low : ∀ u, M.mem u T → Ra_bounded_d κ u → M.mem u X)
    (num : ∀ ξ, M.mem ξ κ → ∃ f, M.mem f H ∧ M.IsSetInjectionFromTo I f ξ v) :
    Dj_scale_cut_d k κ v H := by
  refine ⟨num,?_⟩
  intro D dh
  apply Classical.byContradiction
  intro h
  have sup (i) (ik : M.mem i κ) :
      ∃ ξ, M.mem ξ κ ∧ M.mem i ξ ∧ ∃ f, M.mem f D ∧ M.IsSetInjectionFromTo I f ξ v := by
    apply Classical.byContradiction
    intro none
    exact h ⟨i,ik,fun ξ a b f c d => none ⟨ξ,a,b,f,c,d⟩⟩
  obtain_dep ⟨E,et,de⟩ := s.graph.2.1 D dh
  let φ : Formula 1 3 := Formula.forallMem .newest
    (Formula.existsMem (.bound 1) (.conj (.mem (.bound 1) .newest)
      (Formula.existsMem (.bound 3) (co_inj0_m (.bound 1) (.bound 5) .newest))))
  let ρ (a b c : M.Domain) : Env M 3 :=
    ⟨Fin.cases a (Fin.cases b (fun _ => c)),fun _ => a⟩
  have read a b c : Formula.satisfies (ρ a b c) φ ↔
      ∀ i, M.mem i a → ∃ ξ, M.mem ξ a ∧ M.mem i ξ ∧
        ∃ f, M.mem f b ∧ M.IsSetInjectionFromTo I f ξ c := by
    simp only [φ,Formula.satisfies_forallMem_iff,Formula.satisfies_existsMem_iff,
      Formula.satisfies_conj_iff,Formula.satisfies_mem_iff,co_inj0_sat_l Z.1,co_inj0_iff_l k]
    rfl
  have tr := s.delta (φ := φ)
    (.forallMem _ (.existsMem _ (.conj (.mem ..) (.existsMem _ (co_inj0_delta_l ..)))))
    (by simp -implicitDefEqProofs [φ,Definitional.Formula.FreeClosed]) (ρ κ D v) (ρ δ E v)
    (Fin.cases move (Fin.cases de (fun _ => fix)))
  obtain_dep ⟨ξ,xd,kx,f,fe,inj⟩ := (read δ E v).mp (tr.mp ((read κ D v).mpr sup)) κ kd
  obtain_dep ⟨a,oa,lt⟩ := level
  obtain_dep ⟨g,gt,gi⟩ := ja_restrict_injection_l Z oa lt (s.target _ et _ fe)
    (s.target δ (s.graph.bound_l move).2 κ kd) (s.graph.bound_l fix).2 inj ((od.mem xd).transitive κ kx)
  refine src.no_injection_l Z vk (low g gt (.inr ?_)) gi
  intro p pg
  obtain_dep ⟨i,ik,j,jv,ij⟩ := (fn0_of_function_l k gi.1).1 p pg
  exact ⟨i,ik,j,src.ordinal.transitive v vk j jv,ij⟩

end YesMetaZFC.SetTheory.InnerModel
