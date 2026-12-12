import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaSyntax
import YesMetaZFC.Model.SetTheory.Internal.BoundedProgramSource

/-! # 相对有界语法的正规化

把原成员语言和带谓词语言的有界式化为同一套有界指令源码。子集原子
展开为有界全称式，外延等同使用背景外延性，两个语言的量词都保留原界。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

private theorem pr_term_bound_l {d} (s : Term d) (hs : s.freeSupport = []) :
    ∃ i, s = .bound i := by
  cases s with
  | bound i => exact ⟨i, rfl⟩
  | free i => simp only [Definitional.Term.freeSupport_free, List.cons_ne_nil] at hs

theorem pr_base_closed_inv_l {d} (p : Formula 1 d) (h : (pr_base_m p).FreeClosed) : p.FreeClosed := by
  induction p <;> simp only [pr_base_m, source_core_l, spred_core_l, Definitional.Formula.FreeClosed] at h ⊢
  case mem s t => exact h.1
  case atom r hr ts =>
    have close (j : Fin 2) : (ts j).freeSupport = [] := by
      refine Fin.cases ?_ (Fin.cases ?_ (fun i => Fin.elim0 i)) j
      · have h₀ : (ts 0).weaken.freeSupport = [] := by cases r <;> exact h.1.1.2
        simpa only [Definitional.Term.freeSupport_weaken] using h₀
      · have h₁ : (ts 1).weaken.freeSupport = [] := by cases r <;> exact h.2.1.2
        change (ts 1).freeSupport = []
        simpa only [Definitional.Term.freeSupport_weaken] using h₁
    exact close
  case neg p ih | forallE p ih | existsE p ih => exact ih h
  case conj p q ih jh | disj p q ih jh | imp p q ih jh | iff p q ih jh =>
    exact ⟨ih h.1, jh h.2⟩

private theorem pr_push_bound_l {S : Structure.{u}} {d} (ρ : Env S d) (x : S.Domain) (f : S.Domain → M.Domain) :
    (fun i => f ((ρ.push x).bound i)) = Fin.cases (f x) (fun i => f (ρ.bound i)) :=
  funext (Fin.cases rfl (fun _ => rfl))

private theorem pr_pure_src_l (K : M.Models KP) {d} {p : Formula 1 d}
    (hp : p.IsDelta0) (hc : p.FreeClosed) :
    ∃ q : Sb_src d, ∀ (A : M.Domain) (ρ : Env M d), q.read A ρ.bound ↔ Formula.satisfies ρ p := by
  induction hp with
  | falsum => exact ⟨.neg .top, fun _ _ => ⟨fun h => h trivial, False.elim⟩⟩
  | truth => exact ⟨.top, fun _ _ => Iff.rfl⟩
  | mem s t =>
    obtain ⟨i, rfl⟩ := pr_term_bound_l s hc.1
    obtain ⟨j, rfl⟩ := pr_term_bound_l t hc.2
    exact ⟨.mem i j, fun _ _ => Iff.rfl⟩
  | atom r hr ts =>
    obtain ⟨i, hi⟩ := pr_term_bound_l (ts 0) (hc 0)
    obtain ⟨j, hj⟩ := pr_term_bound_l (ts 1) (hc 1)
    cases r with
    | extensionalEq =>
      refine ⟨.eq i j, fun _ ρ => ?_⟩
      rw [Formula.satisfies_atom_extensionalEq_iff, hi, hj]
      change ρ.bound i = ρ.bound j ↔ ∀ x, M.mem x (ρ.bound i) ↔ M.mem x (ρ.bound j)
      exact ⟨fun h => h ▸ fun _ => Iff.rfl, K.1.eq_of_same_members _ _⟩
    | subset =>
      refine ⟨.all i (.mem 0 j.succ), fun A ρ => ?_⟩
      rw [Sb_src.all_read_l, Formula.satisfies_atom_subset_iff, hi, hj]
      rfl
  | neg _ ih =>
    obtain ⟨q, hq⟩ := ih hc
    exact ⟨.neg q, fun A ρ => not_congr (hq A ρ)⟩
  | conj _ _ ih jh =>
    obtain ⟨q, hq⟩ := ih hc.1
    obtain ⟨r, hr⟩ := jh hc.2
    exact ⟨q.conj r, fun A ρ => (q.conj_read_l r A ρ.bound).trans (and_congr (hq A ρ) (hr A ρ))⟩
  | disj _ _ ih jh =>
    obtain ⟨q, hq⟩ := ih hc.1
    obtain ⟨r, hr⟩ := jh hc.2
    exact ⟨q.disj r, fun A ρ => (q.disj_read_l r A ρ.bound).trans (or_congr (hq A ρ) (hr A ρ))⟩
  | imp _ _ ih jh =>
    obtain ⟨q, hq⟩ := ih hc.1
    obtain ⟨r, hr⟩ := jh hc.2
    exact ⟨q.imp r, fun A ρ => (q.imp_read_l r A ρ.bound).trans (imp_congr (hq A ρ) (hr A ρ))⟩
  | iff _ _ ih jh =>
    obtain ⟨q, hq⟩ := ih hc.1
    obtain ⟨r, hr⟩ := jh hc.2
    exact ⟨q.iff r, fun A ρ => (q.iff_read_l r A ρ.bound).trans (iff_congr (hq A ρ) (hr A ρ))⟩
  | forallMem s p ih =>
    obtain ⟨hs, hp⟩ := (Formula.forallMem_freeClosed s _).mp hc
    obtain ⟨i, rfl⟩ := pr_term_bound_l s hs
    obtain ⟨q, hq⟩ := ih hp
    refine ⟨.all i q, fun A ρ => ?_⟩
    rw [Sb_src.all_read_l, Formula.satisfies_forallMem_iff]
    refine forall_congr' (fun x => imp_congr Iff.rfl ?_)
    have eq : (ρ.push x).bound = Fin.cases x ρ.bound := pr_push_bound_l ρ x id
    rw [← eq]
    exact hq A (ρ.push x)
  | existsMem s p ih =>
    obtain ⟨hs, hp⟩ := (Formula.existsMem_freeClosed s _).mp hc
    obtain ⟨i, rfl⟩ := pr_term_bound_l s hs
    obtain ⟨q, hq⟩ := ih hp
    refine ⟨.ex i q, fun A ρ => ?_⟩
    rw [Sb_src.read, Formula.satisfies_existsMem_iff]
    refine exists_congr (fun x => and_congr Iff.rfl ?_)
    have eq : (ρ.push x).bound = Fin.cases x ρ.bound := pr_push_bound_l ρ x id
    rw [← eq]
    exact hq A (ρ.push x)

/-- 原有界谓词式在全部传递谓词结构上保留其真值。 -/
theorem pr_delta_src_l (K : M.Models KP) {d} {p : Formula 1 d} (hp : Pr_delta_d p) (hc : p.FreeClosed) :
    ∃ q : Sb_src d, ∀ {c X A R} (hs : Spred_d I c X A R), M.TransitiveSet X →
      ∀ ρ : Env (smdl_structure_l I (R := R) hs.1.2.1) d,
        q.read A (fun i => (ρ.bound i).val) ↔ Formula.satisfies ρ p := by
  induction hp with
  | pure hp =>
    obtain ⟨q, hq⟩ := pr_pure_src_l K hp (pr_base_closed_inv_l _ hc)
    exact ⟨q, fun hs tr ρ => (hq _ (pr_env_l I (hs := hs) ρ)).trans (pr_base_sat_l I K hs tr ρ _ hp).symm⟩
  | predicate s =>
    obtain ⟨i, rfl⟩ := pr_term_bound_l s hc.1
    refine ⟨.pred i, fun hs _ ρ => ?_⟩
    rw [Formula.satisfies_mem_iff]
    exact (spred_read_l I K hs (ρ.bound i).val (ρ.bound i).val).1.symm
  | member s t =>
    obtain ⟨i, rfl⟩ := pr_term_bound_l s hc.1.1
    obtain ⟨j, rfl⟩ := pr_term_bound_l t hc.1.2
    exact ⟨.mem i j, fun hs _ ρ => (pr_mem_sat_l I K hs ρ (.bound i) (.bound j)).symm⟩
  | neg _ ih =>
    obtain ⟨q, hq⟩ := ih hc
    exact ⟨.neg q, fun hs tr ρ => not_congr (hq hs tr ρ)⟩
  | conj _ _ ih jh =>
    obtain ⟨q, hq⟩ := ih hc.1
    obtain ⟨r, hr⟩ := jh hc.2
    exact ⟨q.conj r, fun hs tr ρ => (q.conj_read_l r _ _).trans (and_congr (hq hs tr ρ) (hr hs tr ρ))⟩
  | disj _ _ ih jh =>
    obtain ⟨q, hq⟩ := ih hc.1
    obtain ⟨r, hr⟩ := jh hc.2
    exact ⟨q.disj r, fun hs tr ρ => (q.disj_read_l r _ _).trans (or_congr (hq hs tr ρ) (hr hs tr ρ))⟩
  | imp _ _ ih jh =>
    obtain ⟨q, hq⟩ := ih hc.1
    obtain ⟨r, hr⟩ := jh hc.2
    exact ⟨q.imp r, fun hs tr ρ => (q.imp_read_l r _ _).trans (imp_congr (hq hs tr ρ) (hr hs tr ρ))⟩
  | iff _ _ ih jh =>
    obtain ⟨q, hq⟩ := ih hc.1
    obtain ⟨r, hr⟩ := jh hc.2
    exact ⟨q.iff r, fun hs tr ρ => (q.iff_read_l r _ _).trans (iff_congr (hq hs tr ρ) (hr hs tr ρ))⟩
  | all s _ ih =>
    have hs : s.weaken.freeSupport = [] := hc.1.1.2
    obtain ⟨i, rfl⟩ := pr_term_bound_l s (by simpa only [Definitional.Term.freeSupport_weaken] using hs)
    obtain ⟨q, hq⟩ := ih hc.2
    refine ⟨.all i q, fun hm tr ρ => ?_⟩
    rw [Sb_src.all_read_l, pr_all_sat_l I K hm]
    constructor
    · intro h x hx
      apply (hq hm tr (ρ.push x)).mp
      rw [pr_push_bound_l ρ x Subtype.val]
      exact h x.val hx
    · intro h x hx
      let y : {x // M.mem x _} := ⟨x, tr _ (ρ.bound i).property x hx⟩
      have sat := (hq hm tr (ρ.push y)).mpr (h y hx)
      rw [pr_push_bound_l ρ y Subtype.val] at sat
      exact sat
  | some s _ ih =>
    have hs : s.weaken.freeSupport = [] := hc.1.1.2
    obtain ⟨i, rfl⟩ := pr_term_bound_l s (by simpa only [Definitional.Term.freeSupport_weaken] using hs)
    obtain ⟨q, hq⟩ := ih hc.2
    refine ⟨.ex i q, fun hm tr ρ => ?_⟩
    simp only [Sb_src.read, pr_some_m, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
      pr_mem_sat_l I K hm, Definitional.Term.eval_newest, Definitional.Term.eval_weaken]
    constructor
    · rintro ⟨x, hx, hp⟩
      let y : {x // M.mem x _} := ⟨x, tr _ (ρ.bound i).property x hx⟩
      refine ⟨y, hx, (hq hm tr (ρ.push y)).mp ?_⟩
      rw [pr_push_bound_l ρ y Subtype.val]
      exact hp
    · rintro ⟨x, hx, hp⟩
      refine ⟨x.val, hx, ?_⟩
      rw [← pr_push_bound_l ρ x Subtype.val]
      balance [Iff.mpr _ hp, hq]

end YesMetaZFC.SetTheory.InnerModel
