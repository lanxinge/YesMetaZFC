import YesMetaZFC.Model.ZF.Materialize

section _merged_0_Witnesses
/-! # 任意纯公式族的收集

若每个高度都可达，给输入树的每条分支计算最小见证秩的上界；
否则在第一个不可达高度处，用同一个有限参数界一次限制全部输入的最小见证秩。
两种情形解释的是同一个类 rk_domain。
-/
namespace YesMetaZFC.Model.RankModel
open Zermelo Logic Logic.FirstOrder SetTheory
universe u
attribute [local implicit_reducible] SetTheory.signature

theorem rk_witnesses (em : EM) {b : SortContext ℒ} (φ : FirstOrder.Formula ℒ (.set :: .set :: b) [])
    (ρ : Zermelo.Env.{u} b []) (hp : ∀ {s} (i : Variable b s), rk_domain (ρ.boundVal i))
    (a : V.{u}) (ha : rk_domain a)
    (h : ∀ x, x ∈ a → ∃ y, rk_domain y ∧ rk_sat rk_domain φ ((ρ.pushBound x).pushBound y)) :
    ∃ c, rk_domain c ∧ ∀ x, x ∈ a → ∃ y, y ∈ c ∧ rk_sat rk_domain φ ((ρ.pushBound x).pushBound y) := by
  let D := rk_domain.{u}
  rcases em (∃ r : V.{u}, ¬ rk_good r) with bad | none
  · obtain_dep ⟨r, hr⟩ := rk_min_exists em bad
    have cut := rk_domain_cut em hr
    obtain_dep ⟨g, hg, hag, hpg⟩ := Query.finite_bound em ρ.boundVal ((cut a).mp ha) (fun i => (cut _).mp (hp i))
    obtain_dep ⟨t, ht, limit⟩ := rk_cut_bound em (r := r) (b := g) (fun reach => hr.1 (fun _ => ⟨g, hg, reach⟩))
    refine ⟨rk_level t, (cut _).mpr (rk_le_lt (rk_level_le em t) ht), fun x hx => ?_⟩
    let q : Query V.{u} := ⟨.set :: b, φ, (ρ.pushBound x).boundVal⟩
    have qb : q.bounded g := fun i => match i with
      | .here => rk_trans (rk_weaken (rk_mem em hx)) hag
      | .there j => hpg j
    have read (y : V.{u}) : q.holds (· ≺ r) y ↔ rk_sat D φ ((ρ.pushBound x).pushBound y) := by
      apply rk_sat_congr (fun z => (cut z).symm)
      apply env_push (x := y) (y := y) _ (V.eq_refl y)
      exact ⟨fun _ => V.eq_refl _, fun i => nomatch i⟩
    obtain_dep ⟨z, hz, hs⟩ := h x hx
    obtain_dep ⟨y, hy⟩ := rk_min_exists em (P := fun y => y ≺ r ∧ q.holds (· ≺ r) y)
      ⟨z, (cut z).mp hz, (read z).mpr hs⟩
    exact ⟨y, (rk_level_mem em t y).mpr (limit q y qb hy), (read y).mp hy.1.2⟩
  · have all (r : V.{u}) : rk_good r := em_dn em (fun hn => none ⟨r, hn⟩)
    let P (i : a.idx) (y : V.{u}) := rk_sat D φ ((ρ.pushBound (a.elem i)).pushBound y)
    obtain_dep ⟨t, ht⟩ := rk_family_bound em P fun i => h _ (V.elem_mem a i)
    refine ⟨rk_level t, fun r _ => all r, fun x hx => ?_⟩
    obtain_dep ⟨i, ei⟩ := em_dn em hx
    obtain_dep ⟨y, hy, he⟩ := ht i
    exact ⟨y, (rk_level_mem em t y).mpr he, (rk_sat_congr (fun _ => Iff.rfl) φ
      (env_push (env_push (env_refl ρ) (V.eq_symm ei)) (V.eq_refl y))).mp hy⟩

end YesMetaZFC.Model.RankModel
end _merged_0_Witnesses

section _merged_1_Collection
/-! # 原纯隶属语言的全收集模式

同一个模型解释参数、输入、见证及收集集合。参数闭合和公理中的两次重命名
都读取原公式树，等号使用仓库集合树模型的外延等同。
-/
namespace YesMetaZFC.Model.RankModel
open Zermelo Logic Logic.FirstOrder SetTheory SetTheory.Definitional
universe u
attribute [local implicit_reducible] SetTheory.signature

theorem rk_read_mem (D : V.{u} → Prop) {b} (t s : FirstOrder.Term ℒ b [] SetSort.set)
    (ρ : Zermelo.Env.{u} b []) : rk_sat D (Project.fo_mem t s) ρ ↔ t.eval ρ ∈ s.eval ρ := by
  change (rk_alg D).tm t ρ ∈ (rk_alg D).tm s ρ ↔ _
  rw [rk_tm, rk_tm]

theorem rk_read_eq (D : V.{u} → Prop) {b} (t s : FirstOrder.Term ℒ b [] SetSort.set)
    (ρ : Zermelo.Env.{u} b []) : rk_sat D (.equal t s) ρ ↔ V.eq (t.eval ρ) (s.eval ρ) := by
  change V.eq ((rk_alg D).tm t ρ) ((rk_alg D).tm s ρ) ↔ _
  rw [rk_tm, rk_tm]

/-- 通用于任意量词域的代入律；环境的相等性仅按变量逐点使用。 -/
theorem rk_formula_bind (D : V.{u} → Prop) {s n m} (φ : Project.Formula s n) (hc : φ.FreeClosed)
    (θ : Fin n → Project.Term m) (ht : ∀ i, (θ i).freeSupport = [])
    (ρ : Zermelo.Env.{u} (Project.fo_bound_context m) []) (τ : Zermelo.Env.{u} (Project.fo_bound_context n) [])
    (h : ∀ i, (Project.fo_term (θ i) (ht i)).eval ρ = τ.boundVal (Project.fo_bound_variable i)) :
    rk_sat D (Project.fo_formula (φ.bind θ)
      ((Definitional.Formula.freeClosed_bind_iff_of_closed θ ht φ).mpr hc)) ρ ↔
      rk_sat D (Project.fo_formula φ hc) τ := by
  induction φ generalizing m with
  | falsum | truth => exact Iff.rfl
  | mem t s =>
    apply (rk_read_mem D _ _ ρ).trans
    rw [ptm_substitute t hc.1 θ ht ρ τ h, ptm_substitute s hc.2 θ ht ρ τ h]
    exact (rk_read_mem D _ _ τ).symm
  | atom r _ ts =>
    have kc := (TermVector.freeClosed_bind_iff_of_closed θ ht ts).mpr hc
    have e i : (Project.fo_term ((ts.bind θ) i) (kc i)).eval ρ =
        (Project.fo_term (ts i) (hc i)).eval τ := by
      simpa only [TermVector.get_bind] using ptm_substitute (ts i) (hc i) θ ht ρ τ h
    cases r with
    | extensionalEq =>
      apply (rk_read_eq D _ _ ρ).trans
      rw [e 0, e 1]
      exact (rk_read_eq D _ _ τ).symm
    | subset =>
      have same x i : rk_sat D (Project.fo_mem (.bvar .here)
          ((Project.fo_term ((ts.bind θ) i) (kc i)).weakenBound SetSort.set)) (ρ.pushBound x) ↔
          rk_sat D (Project.fo_mem (.bvar .here)
          ((Project.fo_term (ts i) (hc i)).weakenBound SetSort.set)) (τ.pushBound x) := by
        apply (rk_read_mem D _ _ _).trans
        rw [tm_weaken, e i, ← tm_weaken (s := .set) _ τ x]
        exact (rk_read_mem D (.bvar .here) _ (τ.pushBound x)).symm
      exact ⟨fun p x hx h => (same x 1).mp (p x hx ((same x 0).mpr h)),
        fun p x hx h => (same x 1).mpr (p x hx ((same x 0).mp h))⟩
  | neg _ ih => exact not_congr (ih hc θ ht _ _ h)
  | conj _ _ ih ik => exact and_congr (ih hc.1 θ ht _ _ h) (ik hc.2 θ ht _ _ h)
  | disj _ _ ih ik => exact or_congr (ih hc.1 θ ht _ _ h) (ik hc.2 θ ht _ _ h)
  | imp _ _ ih ik => exact imp_congr (ih hc.1 θ ht _ _ h) (ik hc.2 θ ht _ _ h)
  | iff _ _ ih ik => exact st_iff_congr (ih hc.1 θ ht _ _ h) (ik hc.2 θ ht _ _ h)
  | forallE φ ih | existsE φ ih =>
    have e x := ih hc (Term.liftSubstitution θ) (Term.liftSubstitution_closed θ ht)
      (ρ.pushBound x) (τ.pushBound x) (fun i =>
        fin_cases rfl (fun i => (ptm_weaken (θ i) (ht i) ρ x).trans (h i)) i)
    first
    | exact ⟨fun p x hx => (e x).mp (p x hx), fun p x hx => (e x).mpr (p x hx)⟩
    | exact ⟨fun ⟨x, hx, h⟩ => ⟨x, hx, (e x).mp h⟩, fun ⟨x, hx, h⟩ => ⟨x, hx, (e x).mpr h⟩⟩

/-- 保留全部参数的原收集核心。 -/
theorem rk_collection_core (em : EM) {n} (φ : Project.BinarySchema n)
    (ρ : Zermelo.Env.{u} (Project.fo_bound_context n) [])
    (hp : ∀ {s} (i : Variable (Project.fo_bound_context n) s), rk_domain (ρ.boundVal i)) :
    rk_sat rk_domain (Project.fo_formula (Axioms.Schema.collectionCore φ)
      (Axioms.Schema.collection_core_closed φ)) ρ := by
  intro a ha h
  let ψ := Project.fo_formula φ.code.erase φ.code.closed
  have pre x y := rk_formula_bind rk_domain φ.code.erase φ.code.closed (.bound ∘ BoundEmbedding.binaryUnderOne)
    (fun _ => rfl) (((ρ.pushBound a).pushBound x).pushBound y) ((ρ.pushBound x).pushBound y)
    (fun i => fin_cases rfl (fun i => fin_cases rfl (fun _ => rfl) i) i)
  obtain_dep ⟨c, hc, H⟩ := rk_witnesses em ψ ρ hp a ha fun x hx => by
    obtain_dep ⟨y, hy, hxy⟩ := h x (rk_domain_mem em ha hx) hx
    exact ⟨y, hy, (pre x y).mp hxy⟩
  refine ⟨c, hc, fun x _ hx => ?_⟩
  obtain_dep ⟨y, hy, hxy⟩ := H x hx
  have post := rk_formula_bind rk_domain φ.code.erase φ.code.closed (.bound ∘ BoundEmbedding.binaryUnderTwo)
    (fun _ => rfl) ((((ρ.pushBound a).pushBound c).pushBound x).pushBound y) ((ρ.pushBound x).pushBound y)
    (fun i => fin_cases rfl (fun i => fin_cases rfl (fun _ => rfl) i) i)
  exact ⟨y, rk_domain_mem em hc hy, hy, post.mpr hxy⟩

theorem rk_close {n} (φ : Project.Formula 1 n) (hc : φ.FreeClosed) (ρ : Zermelo.Env.{u} [] [])
    (h : ∀ τ : Zermelo.Env.{u} (Project.fo_bound_context n) [],
      (∀ {s} (i : Variable (Project.fo_bound_context n) s), rk_domain (τ.boundVal i)) →
        rk_sat rk_domain (Project.fo_formula φ hc) τ) :
    rk_sat rk_domain (Project.fo_sentence (Project.Sentence.forallClosure φ hc)) ρ := by
  induction n with
  | zero => exact h ρ (fun i => nomatch i)
  | succ n ih =>
    apply ih (.forallE φ) hc
    intro τ ht x hx
    exact h (τ.pushBound x) (fun i => match i with | .here => hx | .there j => ht j)

/-- 原相对模型接口中，自由赋值也取自同一个模型域。 -/
noncomputable abbrev rk_background : Sem_background.{0,0,0, u+1, u+1} ℒ where
  context := (rk_alg rk_domain).toSem_context
  valid p := ∀ ρ, (∀ {s} (i : Variable _ s), rk_domain (ρ.freeVal i)) → p ρ

noncomputable abbrev rk_model : Sem_model rk_background.{u} where
  app := (rk_alg rk_domain).app
  rel := (rk_alg rk_domain).rel

/-- 排中律下，同一具体模型满足原纯隶属语言的每一个带参收集闭句。 -/
theorem rk_collection_of_em (em : EM) {n} (φ : Project.BinarySchema n) :
    rk_model.{u}.holds (Project.fo_sentence (Axioms.Schema.collection φ)) :=
  fun ρ _ => rk_close (Axioms.Schema.collectionCore φ) (Axioms.Schema.collection_core_closed φ) ρ
    (rk_collection_core em φ)

/-- 标准经典逻辑下的无参数收集入口。 -/
theorem rk_collection {n} (φ : Project.BinarySchema n) :
    rk_model.{u}.holds (Project.fo_sentence (Axioms.Schema.collection φ)) :=
  rk_collection_of_em Classical.em φ

end YesMetaZFC.Model.RankModel
end _merged_1_Collection
