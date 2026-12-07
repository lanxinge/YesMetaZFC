import YesMetaZFC.SetTheory.Pmax.Condition.FamilyBudget
import YesMetaZFC.SetTheory.Pmax.Condition.PreparationArchive

/-! # 指定原参数预算的有限模型内检验 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Ideal Relative Descriptive LargeCardinal
universe u v
variable {M : Structure.{u}} {N : Structure.{v}}

private set_predicate Co_w_pool_d / co_w_pool_m (ω P β U) in M using (Extensional M) :=
  ⟪∀ V ∈ U, ∃ n X, n ∈ ω ∧ Rq_words_d(n,P,X) ∧ FilterZF.maximal_sat_d(X,V) ∧ Ed_complete_d(β,X,V)⟫

private set_predicate Co_w_coherent_d / co_w_coherent_m (P F) in M using (Extensional M) :=
  ⟪∀ n m U V, rd_entry0_sat_l(n,U,F) → rd_entry0_sat_l(m,V,F) → n ⊆ m →
    ∃ X Y, Rq_words_d(n,P,X) ∧ Rq_words_d(m,P,Y) ∧ ∀ D, D ⊆ X → ∃ E,
      (∀ y, y ∈ E ↔ y ∈ Y ∧ ∃ r ∈ D, r ⊆ y) ∧ (D ∈ U ↔ E ∈ V)⟫

private set_predicate Co_w_measured_d / co_w_measured_m (ω P Q T U x) in M using (Extensional M) :=
  ⟪∃ N, Fn0_d(ω,U,N) ∧ (∀ n ∈ ω, ∃ E, Td_section_test_d(ω,P,Q,T,x,N,n,E)) ∧
    Co_w_coherent_d(P,N) ∧ ∀ C E, Fn0_d(ω,C,E) →
      (∀ n B, rd_entry0_sat_l(n,B,E) → ∃ U₀, rd_entry0_sat_l(n,U₀,N) ∧ B ∈ U₀) →
      ∃ b, Fn0_d(ω,P,b) ∧ ∀ n B, rd_entry0_sat_l(n,B,E) → ∃ r ∈ B, Fn0_d(n,P,r) ∧ r ⊆ b⟫

variable (K : M.Models KP) in
/-- 同一有限行记录预算的几何、池和正负树。全模板条款另按固定公式读取。 -/
set_predicate Co_w_budget0_d / co_w_budget0_m (ω Ω Λ A v:20) in M using K, K.1, (kp_pair_l K) :=
  ⟪woodin_sat_l(v[0] ) ∧ ω ∈ v[1] ∧ Ω ∈ v[1] ∧ v[0] ∈ v[1] ∧ v[1] ∈ v[2] ∧ v[2] ∈ Λ ∧
    Formula.satisfies_isRegularCardinal_iff(v[1] ) ∧ Formula.satisfies_isStrongLimitCardinal_iff(v[1] ) ∧
    H_d(v[1] ,v[3] ) ∧ A ∈ v[3] ∧ v[17] ∈ v[3] ∧ Co_member0_d(v[4] ,v[3] ,v[5] ) ∧
    Formula.satisfies_cardinalLessOrEqual_iff(v[3] ,v[1] ) ∧ Formula.satisfies_isInfiniteCardinal_iff(ω,v[1] ) ∧
    Formula.satisfies_isPowerSet_iff(v[6] ,v[0] ) ∧ Formula.satisfies_cardinalLess_iff(v[6] ,v[1] ) ∧
    Baire_d(ω,v[7] ) ∧ Formula.satisfies_cardinalLessOrEqual_iff(v[7] ,v[1] ) ∧
    Formula.satisfies_isCartesianProduct_iff(v[9] ,ω,v[8] ) ∧ Fseq_space_d(ω,v[9] ,v[10] ) ∧
    Fseq_space_d(ω,ω,v[18] ) ∧ Formula.satisfies_cardinalLessOrEqual_iff(v[18] ,ω) ∧ Npair_d(ω,v[19] ) ∧
    ¬ An_d(ω,v[18] ,v[7] ,v[19] ,v[17] ) ∧
    Formula.satisfies_cardinalLessOrEqual_iff(v[11] ,ω) ∧ Formula.satisfies_cardinalLessOrEqual_iff(v[12] ,ω) ∧
    Co_w_pool_d(ω,v[8] ,v[2] ,v[12] ) ∧
    (∀ T ∈ v[11] , Tree_d(v[10] ,T)) ∧
    (∀ T ∈ v[11] , ∀ x, Tp_projection_d(ω,ω,v[9] ,v[10] ,T,x) → Co_w_measured_d(ω,v[8] ,v[9] ,T,v[12] ,x)) ∧
    v[13] ∈ v[11] ∧ v[14] ∈ v[11] ∧ v[15] ∈ v[11] ∧ v[16] ∈ v[11] ∧
    (∀ x, x ∈ A ↔ Tp_projection_d(ω,ω,v[9] ,v[10] ,v[13] ,x)) ∧
    (∀ x, x ∈ v[17] ↔ Tp_projection_d(ω,ω,v[9] ,v[10] ,v[15] ,x)) ∧
    (∀ x, Fn0_d(ω,ω,x) → (Tp_projection_d(ω,ω,v[9] ,v[10] ,v[13] ,x) ↔ ¬ Tp_projection_d(ω,ω,v[9] ,v[10] ,v[14] ,x))) ∧
    (∀ x, Fn0_d(ω,ω,x) → (Tp_projection_d(ω,ω,v[9] ,v[10] ,v[15] ,x) ↔ ¬ Tp_projection_d(ω,ω,v[9] ,v[10] ,v[16] ,x)))⟫

variable (n : Nat) in
private set_predicate Co_w_seq0_d[n] / co_w_seq0_m[n] (v:n s) in M using (Extensional M) :=
  ⟪(∀ p ∈ s, ∃ i x, kpair0_sat_l(p,i,x)) ∧
    ∀ i x, rd_entry0_sat_l(i,x,s) ↔ ⋁ˡ j ∈ List.finRange n, num0_sat_l[j.val] (i) ∧
      Formula.satisfies_extensionalEq_iff_eq(v[j] ,x)⟫

private theorem co_w_seq0_iff_l (K : M.Models KP) {n} {v : Fin n → M.Domain} {s : M.Domain} :
    Co_w_seq0_d n v s ↔ Wt_seq_d (kp_pair_l K) v s := by
  refine ⟨fun h => ⟨h.1,fun i x => (h.2 i x).trans ?_⟩,fun h => ⟨h.pairs,fun i x => (h.entries i x).trans ?_⟩⟩
  all_goals simp only [List.mem_finRange, true_and]

attribute [local simp] rt_lower_closed_l
set_predicate_rule co_w_rt := rt_lower_sat_l

variable (K : M.Models KP) {n : Nat} (φ : Rt_form_m n) in
/-- 一条固定模板的见证、打包及投影方程均可沿同一个初等子结构读取。 -/
set_predicate Co_w_template0_d[φ] / co_w_template0_m[φ] (ω A B P F T) in M using K, K.1, (kp_pair_l K) :=
  ⟪∀ v : n, (⋀ᶠ i : n, v[i] ∈ B) → ∃ s b, Co_w_seq0_d(v,s) ∧ b ∈ B ∧ Rs_pack_d(ω,s,b) ∧
    (Tp_projection_d(ω,ω,P,F,T,b) ↔ co_w_rt[φ] (A,B,v))⟫

theorem co_w_template0_iff_l (K : M.Models KP) {n} (φ : Rt_form_m n) {ω A B P F T : M.Domain} :
    Co_w_template0_d K φ ω A B P F T ↔ Kq_template_d (kp_pair_l K) ω A B P F T φ := by
  constructor
  · intro h v hv
    obtain_dep ⟨s,b,seq,bB,pack,test⟩ := h v hv
    exact_pack ⟨s,b,(co_w_seq0_iff_l K).mp seq,bB,pack,test⟩
  · intro h v hv
    obtain_dep ⟨s,b,seq,bB,pack,test⟩ := h v hv
    exact_pack ⟨s,b,(co_w_seq0_iff_l K).mpr seq,bB,pack,test⟩

attribute [local simp] co_w_template0_m_freeClosed

variable (K : M.Models KP) {n : Nat} (ψ : Rt_form_m n) in
private set_predicate Co_w_template_pair_d[ψ] / co_w_template_pair_m[ψ] (ω A B Q F W) in M
    using K, K.1, (kp_pair_l K) :=
  ⟪∃ T ∈ W, ∃ S ∈ W,
    (∀ x, Fn0_d(ω,ω,x) → (Tp_projection_d(ω,ω,Q,F,T,x) ↔ ¬ Tp_projection_d(ω,ω,Q,F,S,x))) ∧
    Co_w_template0_d[n,ψ] (ω,A,B,Q,F,T)⟫

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

noncomputable def Co_family_budget_d.fields_l {ω Ω Λ A : M.Domain} (d : Co_family_budget_d CM ω Ω Λ A) : Fin 20 → M.Domain :=
  fun i => [d.η,d.χ,d.β,d.C,d.c,d.R,d.power,d.B,d.P,d.Q,d.F,d.W,d.U,d.Tpos,d.Tneg,d.Te,d.Se,d.E,d.Fω,d.Jω].get i

theorem Co_family_budget_d.core_l {ω Ω Λ A : M.Domain} (d : Co_family_budget_d CM ω Ω Λ A) :
    Co_w_budget0_d K ω Ω Λ A (d.fields_l CM) := by
  exact_pack ⟨d.woodin,d.omega_lt,d.first_lt,d.prepare_lt,d.measure_lt,d.bound,d.regular,d.strong,d.layer,
    d.parameter_mem,d.test_mem,(co_member0_iff_l K).mpr ⟨ZF.h_transitive_l I Z d.layer,d.source⟩,
    d.enumerate,d.infinite,d.pow,d.pow_size,d.baire,d.real_size,d.pair,d.words,d.real_words,d.count_words,
    d.n_pair,d.nonanalytic,d.count_trees,d.count_measures,d.pool,d.tree,d.represent,d.pos,d.neg,d.test,
    d.test_neg,d.pos_eq,d.test_eq,d.complement,d.test_complement⟩

/-- 同一预算的几何、测度池和每一条模板都拉回初等子结构，正树仍是原指定坐标。 -/
theorem co_family_budget_pull_l (CN : N.Models ZFC)
    (e : N.Domain → M.Domain)
    (elem : ∀ {n} (φ : Formula 1 n), φ.FreeClosed → ∀ ρ : Env N n,
      Formula.satisfies ρ φ ↔ Formula.satisfies (image_env_l e ρ) φ)
    {ω Ω Λ A : N.Domain} (d : Co_family_budget_d CM (e ω) (e Ω) (e Λ) (e A))
    (v : Fin 20 → N.Domain) (ev : ∀ i, e (v i) = d.fields_l CM i) :
    ∃ d' : Co_family_budget_d CN ω Ω Λ A, d'.fields_l CN = v := by
  let KN := ZF.modelsKP (ZFC.models_zf_l CN)
  let t (i : Fin 20) : Term 24 := .bound (i.natAdd 4)
  let ρ : Env N 24 := ⟨Fin.addCases (m := 4) (n := 20) (motive := fun _ => N.Domain) (fun i => [ω,Ω,Λ,A].get i) v,fun _ => ω⟩
  let φ := co_w_budget0_m (.bound 0) (.bound 1) (.bound 2) (.bound 3) t
  have close : φ.FreeClosed := co_w_budget0_m_freeClosed _ _ _ _ _ rfl rfl rfl rfl (fun _ => rfl)
  have sm : (fun i => (t i).eval ρ) = v := by
    funext i
    change Fin.addCases (motive := fun _ => N.Domain) (fun j : Fin 4 => [ω,Ω,Λ,A].get j) v (i.natAdd 4) = v i
    exact Fin.addCases_right i
  have lm : (fun i => (t i).eval (image_env_l e ρ)) = d.fields_l CM :=
    funext fun i => (congrArg e (congrFun sm i)).trans (ev i)
  have old := (co_w_budget0_sat_l K (image_env_l e ρ) (.bound 0) (.bound 1) (.bound 2) (.bound 3) t).mpr
    (lm.symm ▸ d.core_l CM)
  have read : Co_w_budget0_d KN ω Ω Λ A v := sm ▸ (co_w_budget0_sat_l KN ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3) t).mp
    ((elem φ close ρ).mpr old)
  have template {n} (ψ : Rt_form_m n) {a : N.Domain}
      (old : ∃ T S, M.mem T (e (v 11)) ∧ M.mem S (e (v 11)) ∧
        (∀ x, Fn0_d (e ω) (e ω) x → (Tp_projection_d I (e ω) (e ω) (e (v 9)) (e (v 10)) T x ↔
          ¬ Tp_projection_d I (e ω) (e ω) (e (v 9)) (e (v 10)) S x)) ∧
          Kq_template_d I (e ω) (e a) (e (v 7)) (e (v 9)) (e (v 10)) T ψ) :
        ∃ T S, N.mem T (v 11) ∧ N.mem S (v 11) ∧
          (∀ x, Fn0_d ω ω x → (Tp_projection_d (kp_pair_l KN) ω ω (v 9) (v 10) T x ↔
            ¬ Tp_projection_d (kp_pair_l KN) ω ω (v 9) (v 10) S x)) ∧
            Kq_template_d (kp_pair_l KN) ω a (v 7) (v 9) (v 10) T ψ := by
    let σ : Env N 6 := ⟨fun i => [ω,a,v 7,v 9,v 10,v 11].get i,fun _ => a⟩
    let θ : Formula 1 6 := co_w_template_pair_m ψ (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5)
    obtain_dep ⟨T,S,tW,sW,dis,kq⟩ := old
    have inM := (co_w_template_pair_sat_l K ψ (image_env_l e σ)
      (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5)).mpr
      ⟨T,tW,S,sW,dis,(co_w_template0_iff_l K ψ).mpr kq⟩
    obtain_dep ⟨T,tW,S,sW,dis,kq⟩ := (co_w_template_pair_sat_l KN ψ σ
      (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5)).mp
      ((elem θ (co_w_template_pair_m_freeClosed ψ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl) σ).mpr inM)
    exact_pack ⟨T,S,tW,sW,dis,(co_w_template0_iff_l KN ψ).mp kq⟩
  obtain_dep ⟨wd,wχ,kχ,eχ,χβ,βΛ,reg,strong,hC,aC,eC,src,small,inf,pow,psz,ba,bsz,pair,word,wordω,smallω,
    np,na,wsz,usz,pool,tree,rep,pos,neg,test,test_neg,pa,pe,dis,dis'⟩ := read
  refine ⟨{
    η := v 0, χ := v 1, β := v 2, C := v 3, c := v 4, R := v 5, power := v 6, B := v 7,
    P := v 8, Q := v 9, F := v 10, W := v 11, U := v 12, Tpos := v 13, Tneg := v 14,
    Te := v 15, Se := v 16, E := v 17, Fω := v 18, Jω := v 19,
    woodin := wd, omega_lt := wχ, first_lt := kχ, prepare_lt := eχ, measure_lt := χβ, bound := βΛ,
    regular := reg, strong := strong, layer := hC, parameter_mem := aC, test_mem := eC,
    source := ((co_member0_iff_l KN).mp src).2, enumerate := small, infinite := inf, pow := pow,
    pow_size := psz, baire := ba, real_size := bsz, pair := pair, words := word, real_words := wordω,
    count_words := smallω, n_pair := np, nonanalytic := na, count_trees := wsz, count_measures := usz,
    pool := pool, tree := tree, represent := rep, pos := pos, neg := neg, test := test, test_neg := test_neg,
    pos_eq := pa, test_eq := pe, complement := dis, test_complement := dis', templates := ?_, test_templates := ?_ },?_⟩
  · intro n ψ
    apply template ψ
    rw [ev 11,ev 9,ev 10,ev 7]
    exact d.templates n ψ
  · intro n ψ
    apply template ψ
    rw [ev 11,ev 9,ev 10,ev 7,ev 17]
    exact d.test_templates n ψ
  · funext i
    exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
      (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
        (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
          (Fin.cases rfl (Fin.cases rfl fun i => i.elim0))))))))))))))))))) i

end YesMetaZFC.SetTheory.Pmax
