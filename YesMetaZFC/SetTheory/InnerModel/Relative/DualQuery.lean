import YesMetaZFC.Model.SetTheory.Reflection.LarWitness
import YesMetaZFC.Model.Forcing.Collapse.ProductTruthPrefix
open scoped YesMetaZFC.Tactic.Slim

/-! # 正负传递见证的共同层界

每个实数至少有一侧见证即可，不要求两侧的真值在任意新扩张中互斥。
收集后把所有见证放入一个相对层，得到可由 B1 传递的单个断言。
-/
namespace YesMetaZFC.SetTheory.InnerModel.Relative
open Definitional.Project Internal Descriptive Model.Forcing.Internal
universe u
variable {M : Structure.{u}}

/-- 同一实数参数 a 与输入 x，分别查询两条公式。 -/
noncomputable def Du_hit_d (ψ : Bool → Formula 1 4) (A B a x Q : M.Domain) : Prop :=
  M.TransitiveSet Q ∧
    (St_d Q (ψ true) [A,B,a,x].get ∨ St_d Q (ψ false) [A,B,a,x].get)

noncomputable def du_hit_m {d} (ψ : Bool → Formula 1 4) (A B a x Q : Term d) : Formula 1 d :=
  .conj (Formula.isTransitive Q)
    (.disj (st_m (ψ true) Q [A,B,a,x].get) (st_m (ψ false) Q [A,B,a,x].get))

@[simp] theoremₛ du_hit_closed_l {d} {ψ : Bool → Formula 1 4} (hc : ∀ p, (ψ p).FreeClosed)
    (A B a x Q : Term d) (ha : A.freeSupport = []) (hb : B.freeSupport = [])
    (hp : a.freeSupport = []) (hx : x.freeSupport = []) (hq : Q.freeSupport = []) :
    (du_hit_m ψ A B a x Q).FreeClosed := by
  have row : ∀ i : Fin 4, ([A,B,a,x].get i).freeSupport = [] := by rowₛ
  exact ⟨by closedₛ [hq],st_closed_l _ (hc true) _ _ hq row,st_closed_l _ (hc false) _ _ hq row⟩

theoremₛ du_hit_delta_l {d} (ψ : Bool → Formula 1 4) (A B a x Q : Term d) :
    (du_hit_m ψ A B a x Q).IsDelta0 :=
  .conj (Formula.isTransitive_delta0 _) (.disj (st_formula_delta_l ..) (st_formula_delta_l ..))

theoremₛ du_hit_sat_l {d} {ψ : Bool → Formula 1 4} (hc : ∀ p, (ψ p).FreeClosed)
    (ρ : Env M d) (A B a x Q : Term d) :
    Formula.satisfies ρ (du_hit_m ψ A B a x Q) ↔
      Du_hit_d ψ (A.eval ρ) (B.eval ρ) (a.eval ρ) (x.eval ρ) (Q.eval ρ) := by
  have eq : (fun i : Fin 4 => ([A,B,a,x].get i).eval ρ) =
      [A.eval ρ,B.eval ρ,a.eval ρ,x.eval ρ].get := by rowₛ
  simp only [du_hit_m,Du_hit_d,Formula.satisfies_conj_iff,Formula.satisfies_isTransitive_iff,
    Formula.satisfies_disj_iff,st_sat_l _ (hc true),st_sat_l _ (hc false),eq]

/-- C 是收集后的见证界。末槽留给配对力迫的第二个地参数。 -/
noncomputable def du_rows_m (ψ : Bool → Formula 1 4) : Formula 1 5 :=
  .forallMem (.bound 2) (.existsMem (.bound 1)
    (du_hit_m ψ (.bound 3) (.bound 4) (.bound 5) (.bound 1) .newest))

@[simp] theoremₛ du_rows_closed_l {ψ : Bool → Formula 1 4} (hc : ∀ p, (ψ p).FreeClosed) :
    (du_rows_m ψ).FreeClosed := by
  exact ⟨⟨rfl,rfl⟩,⟨⟨rfl,rfl⟩,du_hit_closed_l hc _ _ _ _ _ rfl rfl rfl rfl rfl⟩⟩

theoremₛ du_rows_delta_l (ψ : Bool → Formula 1 4) :
    (du_rows_m ψ).IsDelta0 :=
  .forallMem _ (.existsMem _ (du_hit_delta_l ..))

theoremₛ du_rows_sat_l {ψ : Bool → Formula 1 4} (hc : ∀ p, (ψ p).FreeClosed) (ρ : Env M 5) :
    Formula.satisfies ρ (du_rows_m ψ) ↔ ∀ x, M.mem x (ρ.bound 2) →
      ∃ Q, M.mem Q (ρ.bound 0) ∧ Du_hit_d ψ (ρ.bound 1) (ρ.bound 2) (ρ.bound 3) x Q := by
  simp only [du_rows_m,Formula.satisfies_forallMem_iff,Formula.satisfies_existsMem_iff,du_hit_sat_l hc]
  rfl

noncomputable def du_all_m (ψ : Bool → Formula 1 4) : Formula 1 4 :=
  rb_exists_m (n := 1) (du_rows_m ψ)

@[simp] theoremₛ du_all_closed_l {ψ : Bool → Formula 1 4} (hc : ∀ p, (ψ p).FreeClosed) :
    (du_all_m ψ).FreeClosed :=
  (rb_exists_closed_l _).mpr (du_rows_closed_l hc)

variable (hZF : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)

noncomputable def Du_total_d (ψ : Bool → Formula 1 4) (A B a : M.Domain) : Prop :=
  ∀ x, M.mem x B →
    Dr_lar_truth_d A B (ψ true) (Fin.cases a (fun _ => x)) ∨
    Dr_lar_truth_d A B (ψ false) (Fin.cases a (fun _ => x))

include hZF
/-- 上方模型中从统一见证提取逐点的正负查询。 -/
theoremₛ du_split_l {ψ : Bool → Formula 1 4} (hc : ∀ p, (ψ p).FreeClosed)
    {A B a b : M.Domain}
    (truth : Dr_lar_truth_d A B (du_all_m ψ) (Fin.cases a (fun _ => b))) :
    Du_total_d ψ A B a := by
  obtain ⟨real,sub,S,seed,W,win,tw,sat⟩ := truth
  let z : Fin 4 → M.Domain := Fin.cases A (Fin.cases B (Fin.cases a (fun _ => b)))
  obtain ⟨v,block⟩ := (st_exists_block_l (n := 1) (du_rows_m ψ) z).mp sat
  let ρ : Env M 5 := ⟨Fin.addCases (m := 1) (n := 4) (motive := fun _ => M.Domain) v z,fun _ => a⟩
  have inside i : M.mem (ρ.bound i) W := by
    obtain ⟨_,η,h,_⟩ := block
    exact (congrArg (fun y => M.mem y W) (h i)).mp (η.bound i).property
  have raw := (st_delta_l tw ⟨_,inside 0⟩ _ (du_rows_closed_l hc) (du_rows_delta_l ψ) ρ inside).mp block
  intro x hx
  obtain ⟨Q,hQ,tQ,side⟩ := (du_rows_sat_l hc ρ).mp raw x hx
  have fq := la_transitive_l S (ZF.models_kpi_l hZF) seed.1 win (tw _ (inside 0) _ hQ)
  have hit (p : Bool) (good : St_d Q (ψ p) [A,B,a,x].get) :
      Dr_lar_truth_d A B (ψ p) (Fin.cases a (fun _ => x)) := by
    refine ⟨Fin.cases (real 0) (Fin.cases hx (fun i => i.elim0)),sub,S,seed,Q,fq,tQ,?_⟩
    refine Eq.mp (congrArg (St_d Q (ψ p)) ?_) good
    rowₛ
  exact side.imp (hit true) (hit false)

end YesMetaZFC.SetTheory.InnerModel.Relative

namespace YesMetaZFC.SetTheory.InnerModel.Relative
open Definitional.Project Internal Descriptive Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)
include hZF

/-- 先在背景收集，再用并类的迹和层界取一个自身属于相对模型的见证池。 -/
theoremₛ Du_total_d.collect_l {ψ : Bool → Formula 1 4} (hc : ∀ p, (ψ p).FreeClosed)
    {A B a b : M.Domain} (sub : M.MemberSubset A B) (ha : M.mem a B) (hb : M.mem b B)
    (total : Du_total_d ψ A B a) :
    Dr_lar_truth_d A B (du_all_m ψ) (Fin.cases a (fun _ => b)) := by
  let L := ZF.models_kpi_l hZF
  obtain ⟨S,seed⟩ := lar_tc_exists_l hZF A B
  let θ : BinarySchema 4 := {
    code := closedₛ[And.intro (la_m_freeClosed _ _ rfl rfl)
      (du_hit_closed_l hc _ _ _ _ _ rfl rfl rfl rfl rfl)]
      .conj (la_m (.bound 2) .newest) (du_hit_m ψ (.bound 3) (.bound 4) (.bound 5) (.bound 1) .newest) }
  let η : Env M 4 := envₛ[S,A,B,a]
  have hit x Q : θ.denote η x Q ↔ La_d S Q ∧ Du_hit_d ψ A B a x Q := by
    simp only [θ,schema_eval,Formula.satisfies_conj_iff,la_sat_l (ZF.modelsKP hZF),du_hit_sat_l hc]
    rfl
  obtainₛ D from ZF.collection_exists_d hZF θ η B (fun x hx => by
    have make (p : Bool) (input : Dr_lar_truth_d A B (ψ p) (Fin.cases a (fun _ => x))) :
        ∃ Q, θ.denote η x Q := by
      obtain ⟨_,_,S',tc,Q,q,t,sat⟩ := input
      have eq := lar_tc_unique_l hZF.1 tc seed
      subst S'
      have yes : St_d Q (ψ p) [A,B,a,x].get := by
        refine Eq.mp (congrArg (St_d Q (ψ p)) ?_) sat
        rowₛ
      refine ⟨Q,(hit x Q).mpr ⟨q,t,?_⟩⟩
      cases p
      · exact .inr yes
      · exact .inl yes
    exact (total x hx).elim (make true) (make false))
  obtain ⟨D',trace⟩ := la_trace_l S hZF D
  obtain ⟨α,C,level,inC⟩ := la_bound_l S L (fun x hx => ((trace x).mp hx).2)
  have rows x (hx : M.mem x B) : ∃ Q, M.mem Q C ∧ Du_hit_d ψ A B a x Q := by
    obtain ⟨Q,qd,hq⟩ := hD x hx
    obtain ⟨inside,good⟩ := (hit x Q).mp hq
    exact ⟨Q,inC Q ((trace Q).mpr ⟨qd,inside⟩),good⟩
  have part {y} (hy : M.mem y S) := la_transitive_l S L seed.1 (la_seed_l S L) hy
  have bL := part seed.2.2.1
  let z : Fin 4 → M.Domain := Fin.cases A (Fin.cases B (Fin.cases a (fun _ => b)))
  let v : Fin 1 → M.Domain := fun _ => C
  let ρ : Env M 5 := ⟨Fin.addCases (m := 1) (n := 4) (motive := fun _ => M.Domain) v z,fun _ => a⟩
  have covered : ∀ i, La_d S (ρ.bound i) := by
    have hc' := la_layer_l S L level
    have ha' := part seed.2.1
    have hr := la_transitive_l S L seed.1 bL ha
    have hs := la_transitive_l S L seed.1 bL hb
    exact Fin.cases hc' (Fin.cases ha' (Fin.cases bL (Fin.cases hr (Fin.cases hs (fun i => i.elim0)))))
  obtain ⟨β,W,hW,inside⟩ := la_finite_bound_l S L ρ.bound covered
  have tr := ja_transitive_l S L seed.1 hW.2
  refine ⟨Fin.cases ha (Fin.cases hb (fun i => i.elim0)),sub,S,seed,W,la_layer_l S L hW,tr,?_⟩
  exact (st_exists_block_l (n := 1) (du_rows_m ψ) z).mpr ⟨v,
    (st_delta_l tr ⟨_,inside 0⟩ _ (du_rows_closed_l hc) (du_rows_delta_l ψ) ρ inside).mpr
      ((du_rows_sat_l hc ρ).mpr rows)⟩

end YesMetaZFC.SetTheory.InnerModel.Relative
