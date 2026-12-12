import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaCompile
import YesMetaZFC.SetTheory.Combinatorics.SequenceTree
import YesMetaZFC.Model.SetTheory.Internal.BoundedProgramFinite
import YesMetaZFC.Model.SetTheory.Internal.SeparationHull

/-! # 把有限集合参数展开为序数实参列

先编译有界公式，核验一个集合恰是有限赋值列的值集。把它放进原 Σ₁ 式的
有界矩阵，再绑定该集合的变量。见证量词使用支撑之外的槽，因此不改动核验式。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

private theorem pr_s1_guard_build_l (Z : M.Models ZF) {ω} (hw : M.IsOmega ω) {d}
    {p : Formula 1 d} (hp : Pr_sigma1_d p) (cp : p.FreeClosed) {σ n F T q}
    (v : Fin d → M.Domain) (hσ : M.mem σ ω) (hv : ∀ i, M.mem (v i) σ)
    (hF : Sfm_d I ω n F) (hT : Sb_roots_d I F n T) (hq : M.mem q T) (bd : Sbound_d I F σ) :
    ∃ m G r U V, Sbuild_d I ω n F m G r ∧ Ss1_roots_d I G m U V ∧ M.mem r V ∧
      ∀ {c X A R E f} (hs : Spred_d I c X A R), M.TransitiveSet X → M.IsFunctionSpace I E ω X →
        M.mem f E → ∀ ρ : Env (smdl_structure_l I (R := R) hs.1.2.1) d,
        (∀ i, M.PairMember I (v i) (ρ.bound i).val f) →
        (Ssat_d I X R E G m r f ↔ Ssat_d I X R E F n q f ∧ Formula.satisfies ρ p) := by
  let k := ZF.modelsKP Z
  induction hp generalizing σ n F T q with
  | bounded hp =>
    obtain ⟨s, read⟩ := pr_delta_src_l I k hp cp
    obtain_dep ⟨m, G, r, U, a, hU, sub, hr, body⟩ := sb_src_build_l I Z hw s v hσ hv hF hT
    obtain_dep ⟨l, H, t, V, b, hV, _, ht, both⟩ := sb_and_l I Z hw a.program hU (sub q hq) hr
    refine ⟨l, H, t, V, V, a.comp I b, ⟨hV, hV.1, fun _ h => .inl h⟩, ht,
      fun {c X A R E f} hs tr hE hf ρ hρ => ?_⟩
    exact (both X R E f hf).trans (and_congr (a.sat_l I Z hF (hT.1 q hq) X R E f).symm
      ((body hs tr hE hf _ hρ).trans (read hs tr ρ)))
  | @existsE d p hp ih =>
    obtain_dep ⟨τ, hτ, hτω⟩ := hw.1.2 σ hσ
    have hV : ∀ i, M.mem (Fin.cases σ v i) τ :=
      Fin.cases hτ.predecessor_mem (fun i => (hτ (v i)).mpr (.inl (hv i)))
    have bd' : Sbound_d I F τ := fun j i l h => ⟨(hτ i).mpr (.inl (bd j i l h).1),
      (hτ l).mpr (.inl (bd j i l h).2)⟩
    obtain_dep ⟨m, G, r, U, V, a, hUV, hr, read⟩ := ih cp (Fin.cases σ v) hτω hV hF hT hq bd'
    obtain_dep ⟨l, H, W, b, hUW, hm, edge⟩ := ss1_ex_build_l I Z hw a.program hUV hσ hr
    refine ⟨l, H, m, U, W, a.comp I b, hUW, hm, fun {c X A R E f} hs tr hE hf ρ hρ => ?_⟩
    obtain_dep ⟨J, hJ⟩ := seval_exists_l I Z X R E H b.program.2.1.1
    obtain_dep ⟨o, ho, op⟩ := edge
    rw [ssat_exists_l I Z b.program hJ ho op hf, Formula.satisfies_exists_iff]
    have ir := KP.mem_irrefl_d k σ
    have val {x g} (hx : M.mem x X) (hg : Senv_update_d I f σ x g) :
        Ssat_d I X R E H l r g ↔ Ssat_d I X R E F n q f ∧ Formula.satisfies (ρ.push ⟨x, hx⟩) p := by
      have gE := (hE g).mpr (hg.function_l I ((hE f).mp hf) hσ hx)
      have args : ∀ i, M.PairMember I (Fin.cases σ v i) ((ρ.push ⟨x, hx⟩).bound i).val g :=
        Fin.cases ((hg.2 σ x).mpr (.inl ⟨rfl, rfl⟩))
          (fun i => (hg.agree_l I ir _ _ (hv i)).mp (hρ i))
      exact (b.sat_l I Z a.program a.root X R E g).symm.trans
        ((read hs tr hE gE _ args).trans (and_congr
          (ssat_agree_l I Z hF bd hE (hT.1 q hq) hf gE (hg.agree_l I ir)).symm Iff.rfl))
    constructor
    · rintro ⟨x, g, hx, hg, sat⟩
      obtain ⟨hq, hp⟩ := (val hx hg).mp sat
      exact ⟨hq, ⟨x, hx⟩, hp⟩
    · rintro ⟨hq, ⟨x, hx⟩, hp⟩
      obtain_dep ⟨g, hg, _⟩ := senv_update_exists_l I Z ((hE f).mp hf) hσ hx
      exact ⟨x, g, hx, hg, (val hx hg).mpr ⟨hq, hp⟩⟩

/-- 新公式用有限赋值列恢复集合参数。见证槽取共同界，原参数取默认值。 -/
theorem pr_s1_finite_param_l (Z : M.Models ZF) {ω P b n s} (hw : M.IsOmega ω) (nw : M.mem n ω)
    (fn : M.IsSetFunctionFromTo I s n P) (onto : M.IsSetSurjectiveOnto I s n P) (sub : M.MemberSubset P b)
    {φ : Formula 1 2} (hp : Pr_sigma1_d φ) (cp : φ.FreeClosed) :
    ∃ a l H r, Ss1_formula_d I ω a l H r ∧
      ∀ {c C A R u} (hs : Spred_d I c C A R) (_tr : M.TransitiveSet C)
        (hu : M.mem u C) (hP : M.mem P C) (_hb : M.mem b C),
        Ssk_wit_d I ω c C u a n s b ↔ Formula.satisfies
          (⟨Fin.cases ⟨P, hP⟩ (fun _ => ⟨u, hu⟩), fun _ => ⟨u, hu⟩⟩ :
            Env (smdl_structure_l I (R := R) hs.1.2.1) 2) φ := by
  let k := ZF.modelsKP Z
  obtain_dep ⟨j, jn, jw⟩ := hw.1.2 n nw
  obtain_dep ⟨t, tj, tw⟩ := hw.1.2 j jw
  have nj := jn.predecessor_mem
  have jt := tj.predecessor_mem
  have nt := (tj n).mpr (.inl nj)
  have nsub := (hw.members_areOrdinals k t tw).transitive n nt
  obtain_dep ⟨m, G, q, T, hG, hT, hq, guard⟩ := sg_set_bounded_l I Z (e := n) hw nw tw jt nt nsub
  obtain_dep ⟨σ, σw, bd, jσ, tσ⟩ := sbound_above_l I Z hw hG jw tw
  obtain_dep ⟨v, V, r, U, W, a, roots, hr, test⟩ := pr_s1_guard_build_l I Z hw hp cp
    (Fin.cases j (fun _ => t)) σw (Fin.cases jσ (fun _ => tσ)) hG hT hq bd
  obtain_dep ⟨l, H, Q, d, valid, rv, edge⟩ := ss1_ex_build_l I Z hw a.program roots jw hr
  obtain_dep ⟨a', code⟩ := I.total H v
  have form : Sformula_d I ω a' l H v := ⟨code, d.program, d.root⟩
  refine ⟨a', l, H, v, ⟨form, U, Q, valid, rv⟩, ?_⟩
  intro c C A R u hs tr hu hP hb
  have fC := fn.mono_target_l I (tr P hP)
  obtain_dep ⟨f, fill, ff⟩ := senv_fill_exists_l I Z fC hu (ω := ω)
  obtain_dep ⟨g, upd, gg⟩ := senv_update_exists_l I Z ff nw hb
  obtain_dep ⟨E, hE⟩ := ZF.exists_functionSpace Z I ω C
  obtain_dep ⟨J, hJ⟩ := seval_exists_l I Z C R E H d.program.2.1.1
  obtain_dep ⟨o, ho, op⟩ := edge
  rw [ssk_wit_decode_l I Z.1 nw fC fill upd, satisfies_decode_l I Z.1 hs.1 form hE,
    ssat_exists_l I Z d.program hJ ho op ((hE g).mpr gg)]
  have tw' : M.PairMember I t u f := (fill.2 t u).mpr
    ⟨tw, .inr ⟨fun ht => KP.mem_irrefl_d k t (nsub t ht), rfl⟩⟩
  have tu := (upd.2 t u).mpr (.inr ⟨fun h => KP.mem_irrefl_d k t (h.symm ▸ nt), tw'⟩)
  have gb := (upd.2 n b).mpr (.inl ⟨rfl, rfl⟩)
  have jn' : ¬ M.mem j n := fun h => KP.mem_irrefl_d k j ((hw.members_areOrdinals k j jw).transitive n nj j h)
  have val {P' h} (pC : M.mem P' C) (upd' : Senv_update_d I g j P' h) :
      Ssat_d I C R E H l r h ↔ P' = P ∧ Formula.satisfies
        (⟨Fin.cases ⟨P', pC⟩ (fun _ => ⟨u, hu⟩), fun _ => ⟨u, hu⟩⟩ :
          Env (smdl_structure_l I (R := R) hs.1.2.1) 2) φ := by
    let η : Env (smdl_structure_l I (R := R) hs.1.2.1) 2 :=
      ⟨Fin.cases ⟨P', pC⟩ (fun _ => ⟨u, hu⟩), fun _ => ⟨u, hu⟩⟩
    have hE' := (hE h).mpr (upd'.function_l I gg jw pC)
    have hP' := (upd'.2 j P').mpr (.inl ⟨rfl, rfl⟩)
    have hu' := (upd'.2 t u).mpr (.inr ⟨fun h => KP.mem_irrefl_d k t (h.symm ▸ jt), tu⟩)
    have hb' := (upd'.2 n b).mpr (.inr ⟨fun h => KP.mem_irrefl_d k j (h ▸ nj), gb⟩)
    have values x : (∃ i, M.mem i n ∧ i ≠ n ∧ M.PairMember I i x h) ↔ M.mem x P := by
      have cell i (hi : M.mem i n) : M.PairMember I i x h ↔ M.PairMember I i x s :=
        ((upd'.agree_l I jn' i x hi).symm.trans (upd.agree_l I (KP.mem_irrefl_d k n) i x hi).symm).trans
          ((fill.2 i x).trans ⟨fun h => h.2.elim And.right (fun h => (h.1 hi).elim),
            fun h => ⟨hw.transitive k n nw i hi, .inl ⟨hi, h⟩⟩⟩)
      exact ⟨fun ⟨i, hi, _, h⟩ => fn.output_mem_of_pairMember ((cell i hi).mp h),
        fun hx => (onto x hx).imp fun i h => ⟨h.1, fun e => by
          subst i
          exact KP.mem_irrefl_d k n h.1, (cell i h.1).mpr h.2⟩⟩
    have set : Ssat_d I C R E G m q h ↔ P' = P := by
      refine (guard hs tr hE hE' hP' hb').trans ⟨?_, ?_⟩
      · intro he
        exact Z.1.eq_of_same_members P' P fun x =>
          ⟨fun hx => (values x).mp ((he.2 x (he.1 x hx)).mp hx),
            fun hx => (he.2 x (sub x hx)).mpr ((values x).mpr hx)⟩
      · intro he
        subst P'
        exact ⟨sub, fun x _ => (values x).symm⟩
    exact (d.sat_l I Z a.program a.root C R E h).symm.trans
      ((test hs tr hE hE' η (Fin.cases hP' (fun _ => hu'))).trans (and_congr_left fun _ => set))
  constructor
  · rintro ⟨P', h, pC, upd', sat⟩
    obtain ⟨e, proof⟩ := (val pC upd').mp sat
    subst P'
    exact proof
  · intro proof
    obtain_dep ⟨h, upd', _⟩ := senv_update_exists_l I Z gg jw hP
    exact ⟨P, h, hP, upd', (val hP upd').mpr ⟨rfl, proof⟩⟩

/-- 程序只依赖枚举长度。同一程序从任意该长度的实参列恢复参数集，并核验返回值。 -/
theorem pr_s1_finite_value_l (Z : M.Models ZF) {ω n} (hw : M.IsOmega ω) (nw : M.mem n ω)
    {φ : Formula 1 3} (hp : Pr_sigma1_d φ) (cp : φ.FreeClosed) :
    ∃ a l H r i j, Ss1_formula_d I ω a l H r ∧ M.mem i ω ∧ M.mem j ω ∧ M.SuccessorOf j n ∧
      ∀ {P b s S c C A R u} (_fn : M.IsSetFunctionFromTo I s n P) (_onto : M.IsSetSurjectiveOnto I s n P)
        (_sub : M.MemberSubset P b) (_fs : M.IsSetFunctionFromTo I S j C)
        (_app : ∀ k y, M.PairMember I k y S ↔ M.PairMember I k y s ∨ (k = n ∧ y = b))
        (hs : Spred_d I c C A R) (_tr : M.TransitiveSet C) (hu : M.mem u C) (hP : M.mem P C) (x : {z // M.mem z C}),
        Ssk_wit_d I ω c C u a i S x.val ↔ Formula.satisfies
          (⟨fun j => [x, ⟨P, hP⟩, ⟨u, hu⟩].get j, fun _ => ⟨u, hu⟩⟩ :
            Env (smdl_structure_l I (R := R) hs.1.2.1) 3) φ := by
  let k := ZF.modelsKP Z
  let ow := hw.isOrdinal k
  obtain_dep ⟨j, jn, jw⟩ := hw.1.2 n nw
  obtain_dep ⟨t, tj, tw⟩ := hw.1.2 j jw
  obtain_dep ⟨d, dt, dw⟩ := hw.1.2 t tw
  have nj := jn.predecessor_mem
  have jt := tj.predecessor_mem
  have td := dt.predecessor_mem
  have nt := (ow.mem tw).transitive j jt n nj
  have oj := ow.mem jw
  have ot := ow.mem tw
  have od := ow.mem dw
  have jd := od.transitive t td j jt
  obtain_dep ⟨m, G, q, T, hG, hT, hq, guard⟩ := sg_set_bounded_l I Z (e := n) hw nw tw jt nt (ot.transitive n nt)
  obtain_dep ⟨σ, σw, bd, tσ, dσ⟩ := sbound_above_l I Z hw hG tw dw
  let v : Fin 3 → M.Domain := fun z => [t, j, d].get z
  have hv : ∀ i, M.mem (v i) σ := Fin.cases tσ (Fin.cases ((ow.mem σw).transitive t tσ j jt)
    (Fin.cases dσ (fun i => i.elim0)))
  obtain_dep ⟨v₁, F, r, U, W, a, roots, hr, test⟩ := pr_s1_guard_build_l I Z hw hp cp v σw hv hG hT hq bd
  obtain_dep ⟨l, H, Q, g, valid, rv, edge⟩ := ss1_ex_build_l I Z hw a.program roots jw hr
  obtain_dep ⟨a', code⟩ := I.total H v₁
  have form : Sformula_d I ω a' l H v₁ := ⟨code, g.program, g.root⟩
  refine ⟨a', l, H, v₁, t, j, ⟨form, U, Q, valid, rv⟩, tw, jw, jn, ?_⟩
  intro P b s S c C A R u fn onto sub fs app hs tr hu hP x
  obtain_dep ⟨f, fill, ff⟩ := senv_fill_exists_l I Z fs hu (ω := ω)
  obtain_dep ⟨h, out, hh⟩ := senv_update_exists_l I Z ff tw x.property
  obtain_dep ⟨E, hE⟩ := ZF.exists_functionSpace Z I ω C
  obtain_dep ⟨J, hJ⟩ := seval_exists_l I Z C R E H g.program.2.1.1
  obtain_dep ⟨o, ho, op⟩ := edge
  rw [ssk_wit_decode_l I Z.1 jw fs fill out, satisfies_decode_l I Z.1 hs.1 form hE,
    ssat_exists_l I Z g.program hJ ho op ((hE h).mpr hh)]
  have bd := (app n b).mpr (.inr ⟨rfl, rfl⟩)
  have fb := (fill.2 n b).mpr ⟨nw, .inl ⟨nj, bd⟩⟩
  have hd := (fill.2 d u).mpr ⟨dw, .inr ⟨fun h => KP.mem_irrefl_d k d (od.transitive j jd d h), rfl⟩⟩
  have arg {P' z} (pc : M.mem P' C) (upd : Senv_update_d I h j P' z) :
      Ssat_d I C R E H l r z ↔ P' = P ∧ Formula.satisfies
        (⟨fun j => [x, ⟨P', pc⟩, ⟨u, hu⟩].get j, fun _ => ⟨u, hu⟩⟩ :
          Env (smdl_structure_l I (R := R) hs.1.2.1) 3) φ := by
    have distinct {i l} (h : M.mem i l) : i ≠ l := fun eq => KP.mem_irrefl_d k l (eq ▸ h)
    have pz := (upd.2 j P').mpr (.inl ⟨rfl, rfl⟩)
    have bz := (upd.2 n b).mpr (.inr ⟨distinct nj, (out.2 n b).mpr (.inr ⟨distinct nt, fb⟩)⟩)
    have xz := (upd.2 t x.val).mpr (.inr ⟨(distinct jt).symm, (out.2 t x.val).mpr (.inl ⟨rfl, rfl⟩)⟩)
    have uz := (upd.2 d u).mpr (.inr ⟨(distinct jd).symm, (out.2 d u).mpr (.inr ⟨(distinct td).symm, hd⟩)⟩)
    have zE := (hE z).mpr (upd.function_l I hh jw pc)
    have val y : (∃ i, M.mem i n ∧ i ≠ n ∧ M.PairMember I i y z) ↔ M.mem y P := by
      have cell i (in' : M.mem i n) : M.PairMember I i y z ↔ M.PairMember I i y s := by
        have ij := oj.transitive n nj i in'
        have it := ot.transitive n nt i in'
        have eq : M.PairMember I i y S ↔ M.PairMember I i y s :=
          (app i y).trans ⟨fun h => h.elim id (fun h => (distinct in' h.1).elim), .inl⟩
        exact ((upd.agree_l I (KP.mem_irrefl_d k j) i y ij).symm.trans
          ((out.agree_l I (KP.mem_irrefl_d k t) i y it).symm.trans
            ((fill.2 i y).trans ⟨fun h => h.2.elim And.right (fun h => (h.1 ij).elim),
              fun h => ⟨ow.transitive n nw i in', .inl ⟨ij, h⟩⟩⟩))).trans eq
      exact ⟨fun ⟨i, hi, _, h⟩ => fn.output_mem_of_pairMember ((cell i hi).mp h),
        fun h => (onto y h).imp (fun i hi => ⟨hi.1, distinct hi.1, (cell i hi.1).mpr hi.2⟩)⟩
    have set : Ssat_d I C R E G m q z ↔ P' = P := (guard hs tr hE zE pz bz).trans ⟨fun h =>
      Z.1.eq_of_same_members P' P fun y => ⟨fun hy => (val y).mp ((h.2 y (h.1 y hy)).mp hy),
        fun hy => (h.2 y (sub y hy)).mpr ((val y).mpr hy)⟩,
      fun e => e.symm ▸ ⟨sub, fun y _ => (val y).symm⟩⟩
    let η : Env (smdl_structure_l I (R := R) hs.1.2.1) 3 :=
      ⟨fun j => [x, ⟨P', pc⟩, ⟨u, hu⟩].get j, fun _ => ⟨u, hu⟩⟩
    have read := test hs tr hE zE η (Fin.cases xz (Fin.cases pz (Fin.cases uz (fun i => i.elim0))))
    exact (g.sat_l I Z a.program a.root C R E z).symm.trans (read.trans (and_congr_left fun _ => set))
  constructor
  · rintro ⟨P', z, pc, upd, hv⟩
    obtain ⟨e, pr⟩ := (arg pc upd).mp hv
    subst P'
    exact pr
  · intro pr
    obtain_dep ⟨z, upd, _⟩ := senv_update_exists_l I Z hh jw hP
    exact ⟨P, z, hP, upd, (arg hP upd).mpr ⟨rfl, pr⟩⟩

end YesMetaZFC.SetTheory.InnerModel
