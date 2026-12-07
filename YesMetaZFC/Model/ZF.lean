import YesMetaZFC.Model.ZF.Axioms

/-! # 集合树秩模型上的全收集

把同一个量词域作为实际子类型，直接接到 Project 的标准隶属结构。
纯公式的等号及 Project 的外延等同都由模型内的全部成员决定。
-/
namespace YesMetaZFC.Model.RankModel
open Zermelo Logic Logic.FirstOrder SetTheory SetTheory.Definitional
universe u
attribute [local implicit_reducible] SetTheory.signature

noncomputable def rk_structure : SetTheory.Structure.{u+1} where
  Domain := {x : V.{u} // rk_domain x}
  nonempty := ⟨⟨V.empty, rk_domain_empty⟩⟩
  mem x y := x.val ∈ y.val

private theorem term_read {n} (t : Project.Term n) (hc : t.freeSupport = [])
    (ρ : Zermelo.Env.{u} (Project.fo_bound_context n) []) (τ : SetTheory.Env rk_structure.{u} n)
    (h : ∀ i, ρ.boundVal (Project.fo_bound_variable i) = (τ.bound i).val) :
    (Project.fo_term t hc).eval ρ = (t.eval τ).val := by
  cases t with
  | bound i => exact h i
  | free _ => cases hc

/-- 开放公式的逐点对应，含所有外部参数与任意量词交替。 -/
theorem rk_project_read (em : EM) {s n} (φ : Project.Formula s n) (hc : φ.FreeClosed)
    (ρ : Zermelo.Env.{u} (Project.fo_bound_context n) []) (τ : SetTheory.Env rk_structure.{u} n)
    (h : ∀ i, ρ.boundVal (Project.fo_bound_variable i) = (τ.bound i).val) :
    rk_sat rk_domain (Project.fo_formula φ hc) ρ ↔
      Definitional.Semantics.satisfies Project.Semantics.interpretation τ φ := by
  induction φ with
  | falsum | truth => exact Iff.rfl
  | mem t s =>
    apply (rk_read_mem _ _ _ ρ).trans
    rw [term_read t hc.1 ρ τ h, term_read s hc.2 ρ τ h]
    exact Iff.rfl
  | atom r _ ts =>
    have e i := term_read (ts i) (hc i) ρ τ h
    cases r with
    | extensionalEq =>
      apply (rk_read_eq _ _ _ ρ).trans
      rw [e 0, e 1]
      constructor
      · exact fun k x => V.mem_right k
      · intro k
        apply V.ext
        intro x
        exact ⟨fun hx => (k ⟨x,rk_domain_mem em ((ts 0).eval τ).property hx⟩).mp hx,
          fun hx => (k ⟨x,rk_domain_mem em ((ts 1).eval τ).property hx⟩).mpr hx⟩
    | subset =>
      have mem (x : V.{u}) (i : Fin 2) : rk_sat rk_domain (Project.fo_mem (.bvar .here)
          ((Project.fo_term (ts i) (hc i)).weakenBound SetSort.set)) (ρ.pushBound x) ↔
          x ∈ ((ts i).eval τ).val := by
        apply (rk_read_mem _ _ _ (ρ.pushBound x)).trans
        rw [tm_weaken, e i]
        exact Iff.rfl
      exact ⟨fun k x hx => (mem x.val 1).mp (k x.val x.property ((mem x.val 0).mpr hx)),
        fun k x hx p => (mem x 1).mpr (k ⟨x,hx⟩ ((mem x 0).mp p))⟩
  | neg _ ih => exact not_congr (ih hc _ _ h)
  | conj _ _ ih ik => exact and_congr (ih hc.1 _ _ h) (ik hc.2 _ _ h)
  | disj _ _ ih ik => exact or_congr (ih hc.1 _ _ h) (ik hc.2 _ _ h)
  | imp _ _ ih ik => exact imp_congr (ih hc.1 _ _ h) (ik hc.2 _ _ h)
  | iff _ _ ih ik => exact st_iff_congr (ih hc.1 _ _ h) (ik hc.2 _ _ h)
  | forallE φ ih | existsE φ ih =>
    have e (x : rk_structure.{u}.Domain) := ih hc (ρ.pushBound x.val) (τ.push x)
      (fun i => fin_cases rfl (fun i => h i) i)
    first
    | exact ⟨fun k x => (e x).mp (k x.val x.property), fun k x hx => (e ⟨x,hx⟩).mpr (k ⟨x,hx⟩)⟩
    | exact ⟨fun ⟨x,hx,p⟩ => ⟨⟨x,hx⟩,(e ⟨x,hx⟩).mp p⟩, fun ⟨x,p⟩ => ⟨x.val,x.property,(e x).mpr p⟩⟩

/-- 原秩结构逐句满足 ZF，外延等同由模型成员刻画。 -/
theorem rk_project_zf_of_em (em : EM) {s : Project.Sentence} (hs : SetTheory.ZF s) :
    rk_structure.{u}.SatisfiesSentence s := by
  intro f
  exact (rk_project_read em s.formula s.freeClosed FirstOrder.Env.empty
    ⟨Fin.elim0, f⟩ (fun i => i.elim0)).mp
    (rk_models_zf_of_em em _ ⟨s, hs, rfl⟩ FirstOrder.Env.empty (fun i => nomatch i))

theorem rk_project_zf {s : Project.Sentence} (hs : SetTheory.ZF s) :
    rk_structure.{u}.SatisfiesSentence s :=
  rk_project_zf_of_em Classical.em hs

/-- 在仓库的标准句子满足关系中，对每个有限参数数目和每个二元正文成立。 -/
theorem rk_project_collection_of_em (em : EM) {n} (φ : Project.BinarySchema n) :
    rk_structure.{u}.SatisfiesSentence (Axioms.Schema.collection φ) :=
  rk_project_zf_of_em em (.collection φ)

theorem rk_project_collection {n} (φ : Project.BinarySchema n) :
    rk_structure.{u}.SatisfiesSentence (Axioms.Schema.collection φ) :=
  rk_project_collection_of_em Classical.em φ

end YesMetaZFC.Model.RankModel
