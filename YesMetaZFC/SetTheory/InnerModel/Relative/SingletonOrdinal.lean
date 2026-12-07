import YesMetaZFC.SetTheory.InnerModel.Relative.OrdinalDefinition
import YesMetaZFC.SetTheory.Ord.DefinableMinimum
import YesMetaZFC.SetTheory.Choice

/-! # 单点实数种子的最小序数见证 -/
namespace YesMetaZFC.SetTheory.InnerModel.Relative
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

/-- 原语言的重复配对公式在单点集合处给出唯一值。 -/
theorem ja_singleton_parameter_l (he : Extensional M) {x B : M.Domain}
    (single : ∀ y, M.mem y B ↔ y = x) (f : FreeVarId → M.Domain) (y : M.Domain) :
    Formula.satisfies ((⟨fun _ => x,f⟩ : Env M 1).push y) (pair0_m .newest (.bound 1) (.bound 1)) ↔ y = B := by
  refine (pair0_sat_l he _ .newest (.bound 1) (.bound 1)).trans ?_
  change Pair_d M y x x ↔ y = B
  exact ⟨fun h => he.eq_of_same_members y B (fun a => (h a).trans (or_self_iff.trans (single a).symm)),
    fun e => e.symm ▸ fun a => (single a).trans or_self_iff.symm⟩

/-- 单点种子的相对构造类中，每个对象都由同一个固定参数和序数定义。 -/
theorem ja_singleton_ob_l (z : M.Models ZF) {ω x B S : M.Domain} (hw : M.IsOmega ω)
    (real : Fn0_d ω ω x) (single : ∀ y, M.mem y B ↔ y = x) (tc : Tc_d B S)
    (all : ∀ t, La_d S t) : ∀ t, Ob_d B t := by
  let φ : UnarySchema 1 := { code := .mem 0 1 }
  let ρ : Env M 1 := ⟨fun _ => B,fun _ => B⟩
  have xB := ob_closed_l z B φ ρ (fun _ => ob_parameter_l z B) single
  have ⟨seed,base⟩ := tc_real_oa_l z false hw (fun y hy => (single y).mp hy ▸ real) tc
    (fun y hy => (single y).mp hy ▸ oa_bracket_l.mpr xB)
  intro t
  obtain_dep ⟨a,Y,⟨oa,lev⟩,ht⟩ := all t
  exact oa_bracket_l.mp (ja_oa_l z false oa seed base lev t ht)

/-- 真实传递层重新读取原单点实数和原传递种子，内部不需要构造完整实数空间。 -/
theorem ja_rt_singleton_ob_l (z : M.Models ZF) {ω x B S X : M.Domain} (hw : M.IsOmega ω)
    (real : Fn0_d ω ω x) (single : ∀ y, M.mem y B ↔ y = x) (tc : Tc_d B S)
    (tr : M.TransitiveSet X) {nx : Nonempty {x // M.mem x X}} (native : (rt_model_l X nx).Models ZF)
    (ωX : M.mem ω X) (BX : M.mem B X) (s : (rt_model_l X nx).Domain) (sS : s.val = S)
    (all : ∀ y : (rt_model_l X nx).Domain, La_d s y) :
    ∀ y : (rt_model_l X nx).Domain, Ob_d (⟨B,BX⟩ : (rt_model_l X nx).Domain) y := by
  let N := rt_model_l X nx
  let b : N.Domain := ⟨B,BX⟩
  let w : N.Domain := ⟨ω,ωX⟩
  let a : N.Domain := ⟨x,tr B BX x ((single x).mpr rfl)⟩
  have realN : Fn0_d (M := N) w w a := (rt_fn_l tr nx z.1 w w a).mpr real
  have tcN : Tc_d b s := by
    refine ⟨fun a ha c hc => show M.mem c.val s.val from sS.symm ▸ tc.1 a.val (sS ▸ ha) c.val hc,
      show M.mem B s.val from sS.symm ▸ tc.2.1,?_⟩
    intro T trT rT y hy
    have t : M.TransitiveSet T.val := fun a ha b hb =>
      trT ⟨a,tr T.val T.property a ha⟩ ha ⟨b,tr a (tr T.val T.property a ha) b hb⟩ hb
    exact tc.2.2 T.val t rT y.val (sS ▸ hy)
  exact ja_singleton_ob_l native (rt_omega_l tr nx z.1 w hw) realN
    (fun y => (single y.val).trans ⟨fun e => Subtype.ext e,fun e => congrArg Subtype.val e⟩) tcN all

section
variable (I : kpair_convention_l.Interpretation M) {n : Nat} (φ : UnarySchema n)

set_predicate Ja_ob_search_d / ja_ob_search_m (p:assign[n] B q) in M using I, φ :=
  ⟪∃ x, Ob_eval_d(q, B, x) ∧ pred_sat_l(p, x)⟫

set_predicate Ja_ob_pick_d / ja_ob_pick_m (p:assign[n] B x) in M using I, φ :=
  ⟪pred_sat_l(p, x) ∧ (∃ q, Ob_eval_d(q, B, x) ∧ (∀ r ∈ q, ¬ Ja_ob_search_d(p, B, r)))⟫

end

/-- 一次原序数分离就从任意给定谓词取出唯一见证。 -/
theorem ja_ob_pick_l (z : M.Models ZF) {B : M.Domain} {n} (φ : UnarySchema n) (ρ : Env M n)
    (yes : ∃ x, Ob_d B x ∧ φ.denote ρ x) :
    ∃ x, φ.denote ρ x ∧ ∀ y, Ja_ob_pick_d (kp_pair_l (ZF.modelsKP z)) φ ρ B y ↔ y = x := by
  let kp := ZF.modelsKP z
  let I := kp_pair_l kp
  obtain_dep ⟨t,tB,ht⟩ := yes
  obtain_dep ⟨r,hr⟩ := (ob_code_l I z).mp tB
  have ord {r t} (h : Ob_eval_d I r B t) : M.IsOrdinal r := h.elim fun _ g => od_eval_ordinal_l I z g.1
  let p (i : Fin n) : Term (n+1+1) := .bound ⟨i.val+2,by omega⟩
  let ψ : UnarySchema (n+1) := {
    code := closedₛ[ja_ob_search_m_freeClosed φ p _ _ (fun _ => rfl) rfl rfl] ja_ob_search_m φ p (.bound 1) .newest }
  have sat r : ψ.denote (ρ.push B) r ↔ Ja_ob_search_d I φ ρ B r :=
    readₛ ja_ob_search_sat_l I φ z.1 ((ρ.push B).push r) p (.bound 1) .newest
  obtain_dep ⟨q,oq,hq,hmin⟩ := ZF.ordinal_min_l z ψ (ρ.push B) (ord hr) ((sat r).mpr ⟨t,hr,ht⟩)
  obtain_dep ⟨x,qx,hx⟩ := (sat q).mp hq
  refine ⟨x,hx,fun y => ⟨?_,fun e => e.symm ▸ ⟨hx,q,qx,fun s sq hs => hmin s sq ((sat s).mpr hs)⟩⟩⟩
  rintro ⟨hy,s,sy,sm⟩
  rcases (ord sy).trichotomy z.1 oq (KP.difference_exists_d kp) (KP.intersection_exists_d kp s q) with eq | sq | qs
  · exact ob_eval_unique_l I z ((z.1.eq_of_same_members s q eq) ▸ sy) qx
  · exact (hmin s sq ((sat s).mpr ⟨y,sy,hy⟩)).elim
  · exact (sm q qs ⟨x,qx,hx⟩).elim

/-- 固定参数的同一最小见证公式在并集上分离出原选择公理所需的集合。 -/
theorem ja_ob_zfc_l (z : M.Models ZF) (B : M.Domain) (all : ∀ x, Ob_d B x) : M.Models ZFC := by
  refine ⟨z.1,fun s hs => ?_⟩
  cases hs with
  | zf hs => exact z.2 s hs
  | choice =>
    rw [Structure.satisfiesSentence_iff]
    intro f
    simp only [Axioms.choice,Sentence.ofFormula,Formula.satisfies_forall_iff,
      Formula.satisfies_exists_iff,Formula.satisfies_forallMem_iff,Formula.satisfies_imp_iff,
      Formula.satisfies_conj_iff,Formula.extensionalNe,Formula.satisfies_neg_iff,Formula.satisfies_mem_iff,
      Formula.satisfies_extensionalEq_iff_eq z.1,Definitional.Term.eval_newest,Definitional.Term.eval_weaken]
    intro A hA
    let I := kp_pair_l (ZF.modelsKP z)
    let φ : UnarySchema 1 := { code := .mem 0 1 }
    let ρ : Env M 2 := ⟨Fin.cases A (fun _ => B),f⟩
    let ψ : UnarySchema 2 := {
      code := closedₛ Formula.existsMem (.bound 1) (ja_ob_pick_m φ (fun _ => .newest) (.bound 3) (.bound 1)) }
    have sat x : ψ.denote ρ x ↔ ∃ a, M.mem a A ∧ Ja_ob_pick_d I φ ⟨fun _ => a,f⟩ B x := by
      simp only [ψ,schema_eval,Formula.satisfies_existsMem_iff,ja_ob_pick_sat_l I φ z.1]
      rfl
    obtain_dep ⟨U,hU⟩ := KP.exists_union (ZF.modelsKP z) A
    obtain_dep ⟨C,hC⟩ := ZF.separation_exists_d z ψ ρ U
    refine ⟨C,fun a ha => ?_⟩
    obtain_dep ⟨x,xa,pick⟩ := ja_ob_pick_l z (B := B) φ ⟨fun _ => a,f⟩
      ((hA.1 a ha).elim fun t ht => ⟨t,all t,ht⟩)
    refine ⟨x,⟨(hC x).mpr ⟨(hU x).mpr ⟨a,ha,xa⟩,(sat x).mpr ⟨a,ha,(pick x).mpr rfl⟩⟩,xa⟩,?_⟩
    intro y hy
    obtain_dep ⟨b,hb,py⟩ := (sat y).mp ((hC y).mp hy.1).2
    by_cases e : a = b
    · exact (pick y).mp (e.symm ▸ py)
    · exact (hA.2 a ha b hb e ⟨y,hy.2,py.1⟩).elim

end YesMetaZFC.SetTheory.InnerModel.Relative
