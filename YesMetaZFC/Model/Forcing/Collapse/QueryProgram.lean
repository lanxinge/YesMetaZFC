import YesMetaZFC.SetTheory.InnerModel.Relative.DualQuery
open scoped YesMetaZFC.Tactic.Slim

/-! # 原最小收益与一般双向查询共用的力迫入口

主条件迫使的三元断言和查询树逐点读取的四元断言成对给出。
两种输入都在此证明逐点穷尽，不把真值或可提升性附加给反射证书。
-/
namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project SetTheory.InnerModel SetTheory.InnerModel.Relative
  SetTheory.Internal SetTheory.Descriptive
universe u
variable {M : Structure.{u}}

inductive Qs_program_l where
  | minimum (φ : Formula 1 4)
  | dual (ψ : Bool → Formula 1 4)

def Qs_program_l.Closed : Qs_program_l → Prop
  | .minimum φ => φ.FreeClosed
  | .dual ψ => ∀ s, (ψ s).FreeClosed

noncomputable def qs_goal_m : Qs_program_l → Formula 1 3
  | .minimum φ => dm_min_m φ
  | .dual ψ => fp_pair_truth_m (du_all_m ψ)

noncomputable def qs_point_m : Qs_program_l → Bool → Formula 1 4
  | .minimum φ => jp_signed_m φ
  | .dual ψ => ψ

theoremₛ qs_goal_closed_l {q : Qs_program_l} (hc : q.Closed) : (qs_goal_m q).FreeClosed := by
  cases q with
  | minimum φ => exact dm_min_closed_l (φ := φ) hc
  | dual ψ => exact fp_pair_truth_closed_l (du_all_closed_l (ψ := ψ) hc)

theoremₛ qs_point_closed_l {q : Qs_program_l} (hc : q.Closed) (p : Bool) :
    (qs_point_m q p).FreeClosed := by
  cases q with
  | minimum φ => exact jp_signed_closed_l (φ := φ) hc p
  | dual ψ => exact (show ∀ i, (ψ i).FreeClosed from hc) p

variable (hKP : M.Models KP) (φ : Formula 1 4) (hc : φ.FreeClosed) in
set_predicate Dq_point_d / dq_point_m (K ω a x) bound in M
    using hKP,hKP.1,φ,hc satisfies dq_point_read_l :=
  ⟪∃ A B, kpair_sat_l(K, A, B) ∧ Fn0_d(ω, ω, a) ∧ Fn0_d(ω, ω, x) ∧
    dr_lar_sat_l(A, B, rowₛ[a,x])⟫

noncomputable def Lq_answer_d (hZF : M.Models ZF) (q : Qs_program_l) (p : Bool) (ω A a x : M.Domain) : Prop :=
  ∃ B, Baire_d (kp_pair_l (ZF.modelsKP hZF)) ω B ∧
    Dr_lar_truth_d A B (qs_point_m q p) (Fin.cases a (fun _ => x))

noncomputable def qs_answer_m (q : Qs_program_l) (p : Bool) := dq_point_m (qs_point_m q p)
noncomputable abbrev Qs_answer_d (q : Qs_program_l) (p : Bool) (K ω a x : M.Domain) :=
  Dq_point_d (qs_point_m q p) K ω a x

theoremₛ qs_answer_closed_l {q : Qs_program_l} (hc : q.Closed) (p : Bool) :
    (qs_answer_m q p).FreeClosed := by
  exact dq_point_m_freeClosed _ (qs_point_closed_l hc p)

theoremₛ qs_answer_sat_l (hKP : M.Models KP) {q : Qs_program_l} (hc : q.Closed) (p : Bool) (ρ : Env M 4) :
    Formula.satisfies ρ (qs_answer_m q p) ↔
      Qs_answer_d q p (ρ.bound 0) (ρ.bound 1) (ρ.bound 2) (ρ.bound 3) :=
  dq_point_read_l hKP _ (qs_point_closed_l hc p) ρ

private theoremₛ fp_pair_two_l (kp : M.Models KP) {φ : Formula 1 4} (hc : φ.FreeClosed)
    {K A B : M.Domain} (pair : KPair_d M K A B) (a b : M.Domain) :
    Formula.satisfies (envₛ[K,a,b] : Env M 3) (fp_pair_truth_m φ) ↔
    Dr_lar_truth_d A B φ (Fin.cases a (fun _ => b)) := by
  let x : Fin 2 → M.Domain := Fin.cases a (fun _ => b)
  have eq : (envₛ[K,a,b] : Env M 3) = ⟨Fin.cases K x,fun _ => K⟩ := by
    rw [Env.mk.injEq]
    exact ⟨by rowₛ,rfl⟩
  rw [eq]
  exact fp_pair_truth_l kp (n := 2) (φ := φ) hc pair x

/-- 在配对名的实际值上读出一侧。两侧互斥只需在地面核验。 -/
theoremₛ qs_goal_answer_l (hZF : M.Models ZF) {q : Qs_program_l} (hc : q.Closed)
    {ω K A B a b x} (hw : M.IsOmega ω) (pair : KPair_d M K A B)
    (reals : ∀ r, M.mem r B → Fn0_d ω ω r)
    (truth : Formula.satisfies (envₛ[K,a,b] : Env M 3) (qs_goal_m q)) (hx : M.mem x B) :
    Qs_answer_d q true K ω a x ∨ Qs_answer_d q false K ω a x := by
  cases q with
  | minimum φ =>
    have hf : φ.FreeClosed := hc
    have least : Dm_min_d hZF φ K a b := (dm_min_sat_l hZF φ hf envₛ[K,a,b]).mp truth
    obtain ⟨A',B',pair',either⟩ := least.signed_queries_l hZF hf hw
    obtain ⟨_,rfl⟩ := kpair_injective_l M pair pair'
    exact either x hx
  | dual ψ =>
    have hf : ∀ p, (ψ p).FreeClosed := hc
    rw [qs_goal_m] at truth
    have raw := (fp_pair_two_l (ZF.modelsKP hZF) (du_all_closed_l hf) pair a b).mp truth
    have fa : Fn0_d ω ω a := reals a (raw.1 0)
    have give (p : Bool) (h : Dr_lar_truth_d A B (ψ p) (Fin.cases a (fun _ => x))) :
        Qs_answer_d (.dual ψ) p K ω a x := by
      refine ⟨A,B,pair,fa,reals x hx,?_⟩
      rw [qs_point_m]
      refine Eq.mp (congrArg (Dr_lar_truth_d A B (ψ p)) ?_) h
      rowₛ
    exact (du_split_l hZF hf raw x hx).imp (give true) (give false)

end YesMetaZFC.Model.Forcing.Internal
