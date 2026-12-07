import YesMetaZFC.SetTheory.Pmax.Parameter.HCSourceFormula
import YesMetaZFC.SetTheory.Pmax.Parameter.HCFormulaTruth
import YesMetaZFC.SetTheory.Pmax.Parameter.TemplateNormalizeStep
import YesMetaZFC.SetTheory.CumulativeFinite
import YesMetaZFC.SetTheory.CumulativeOmega
import YesMetaZFC.SetTheory.Descriptive.Analytic.Suslin

/-! # 解析性是实际带谓词 HC 的一个有限句子 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Descriptive
universe u
variable {M : Structure.{u}}

private noncomputable def kh_an_tree_m : Formula 1 5 := tree_m (.bound 2) .newest
private noncomputable def kh_an_real_m : Formula 1 6 := fn0_m (.bound 2) (.bound 2) .newest

private noncomputable def kh_an_branch_m : Formula 1 8 :=
  .conj (kq_pair_word_m (.bound 4) (.bound 6) (.bound 7) (.bound 4) (.bound 2) (.bound 1) .newest)
    (branch_m (.bound 5) (.bound 3) .newest)

private noncomputable def kh_an_exists_m : Kh_form_m 6 :=
  .existsE (.existsE (Kh_form_m.of_formula_l kh_an_branch_m (by decide)))

private noncomputable def kh_an_agree_m : Kh_form_m 5 :=
  let p : Kh_form_m 6 := .holds 0
  let q := kh_an_exists_m
  .neg (.existsE (.conj (Kh_form_m.of_formula_l kh_an_real_m (by decide))
    (.neg (.conj (.neg (.conj p (.neg q))) (.neg (.conj q (.neg p)))))))

/-- 参数依次为内部 ω、有限词空间、自然数积及其配对双射。 -/
noncomputable def kh_analytic_m : Kh_form_m 4 :=
  .existsE (.conj (Kh_form_m.of_formula_l kh_an_tree_m (by decide)) kh_an_agree_m)

private theorem kh_an_branch_delta_l : kh_an_branch_m.IsDelta0 :=
  .conj (kq_pair_word_delta_l ..) (.forallMem _ (.imp (.atom ..) (.mem ..)))

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- 原解析正规形中的树、两份实参数和配对实数都在实际 HC 中。
    解释该句只用全体实数、实际有限词及配对表。 -/
theorem kh_analytic_truth_l {ω Ω F L J B A : M.Domain} (hw : M.IsOmega ω)
    (hΩ : M.IsHartogsNumber I Ω ω) (ba : Baire_d I ω B) (words : Fseq_space_d I ω ω F)
    (count : M.CardinalLessOrEqual I F ω) (prod : M.IsCartesianProduct I L ω ω)
    (digits : Npair_d I ω J) (sub : M.MemberSubset A B) :
    let v : Fin 4 → M.Domain := fun i => [ω,F,L,J].get i
    (∀ i, Kh_counted_d ω (v i)) ∧
      (Kh_truth_d A (Kh_counted_d ω) kh_analytic_m v ↔ An_d I ω F B J A) := by
  classical
  obtain_dep ⟨id,ii⟩ := ZF.exists_identityBijection Z I ω
  have ow := hw.isOrdinal K
  have wΩ := (hΩ.2 ω ow).mpr ⟨id,ii.1⟩
  obtain_dep ⟨j,jj⟩ := ZF.exists_inclusionInjection Z I (hΩ.1.transitive.memberSubset wΩ)
  have lim := ZF.infiniteCardinal_isLimitOrdinal Z I hw (ZF.omega_cardinal_l I Z hw)
    ⟨hΩ.isCardinal Z I,⟨j,jj⟩⟩
  obtain_dep ⟨H,hH⟩ := ZF.h_exists_l I Z (hΩ.isCardinal Z I)
  have wH := ZF.h_ordinal_l I Z lim hH wΩ
  have lH := ZF.h_product_limit_l Z hw lim wΩ hH wH wH prod
  have jH : M.mem J H := by
    obtain_dep ⟨L',prod',bij⟩ := digits
    have lEq := Z.1.eq_of_same_members L' L fun p => (prod' p).trans (prod p).symm
    subst L'
    exact kq_function_hmem_l Z hw lim wΩ hH lH wH bij.1.1
  obtain_dep ⟨V,rV⟩ := ZF.v_exists_l I Z ow
  have oV (n : M.Domain) (hn : M.mem n ω) := ZF.v_ordinal_mem_l I Z rV hn
  have fV : M.MemberSubset F V := fun s hs => by
    obtain_dep ⟨n,nw,fn⟩ := (words s).mp hs
    exact (ZF.v_finite_function_of_mem_l Z hw (hw.isLimitOrdinal K) rV (oV n nw) nw
      (fn.mono_target_l I oV)).elim fun _ h => h.2.2
  have fH := (hH F).mpr (ZF.hmem_of_subset_l I Z lim (v_transitive_l I rV) fV wΩ
    (ZFC.v_omega_countable_l CM hw rV))
  let P := Kh_counted_d ω
  have hc (x : M.Domain) : P x ↔ M.mem x H := (kc_cover_hmem_l Z hΩ wΩ).trans (hH x).symm
  have tr x (hx : P x) y (hy : M.mem y x) : P y :=
    (hc y).mpr (ZF.h_transitive_l I Z hH x ((hc x).mp hx) y hy)
  have real {x} (fx : Fn0_d ω ω x) : P x :=
    (hc x).mpr (kq_function_hmem_l Z hw lim wΩ hH wH wH (fn0_function_l K fx))
  let v : Fin 4 → M.Domain := fun i => [ω,F,L,J].get i
  have own : ∀ i, P (v i) := Fin.cases ((hc ω).mpr wH) (Fin.cases ((hc F).mpr fH)
    (Fin.cases ((hc L).mpr lH) (Fin.cases ((hc J).mpr jH) fun i => Fin.elim0 i)))
  refine ⟨own,?_⟩
  let v₁ (T : M.Domain) : Fin 5 → M.Domain := Fin.cases T v
  let v₂ (T x : M.Domain) : Fin 6 → M.Domain := Fin.cases x (v₁ T)
  have readT (T) (hT : P T) :
      Kh_truth_d A P (Kh_form_m.of_formula_l kh_an_tree_m (by decide)) (v₁ T) ↔ Tree_d F T :=
    (kh_delta0_truth_l Z.1 A tr kh_an_tree_m _ (.conj (.atom ..) (.forallMem _ (.forallMem _
      (.imp (.atom ..) (.mem ..))))) _ (Fin.cases hT own) hT).trans (tree_sat_l ..)
  have readX T x (hT : P T) (hx : P x) :
      Kh_truth_d A P (Kh_form_m.of_formula_l kh_an_real_m (by decide)) (v₂ T x) ↔ Fn0_d ω ω x :=
    (kh_delta0_truth_l Z.1 A tr kh_an_real_m _ (fn0_delta_l ..) _ (Fin.cases hx (Fin.cases hT own)) hx).trans
      (fn0_sat_l Z.1 _ ..)
  have readQ T x y q (hT : P T) (hx : P x) (hy : P y) (hq : P q) :
      Kh_truth_d A P (Kh_form_m.of_formula_l kh_an_branch_m (by decide))
        (Fin.cases q (Fin.cases y (v₂ T x))) ↔
        Kq_pair_word_d ω L J ω x y q ∧ Branch_d F T q := by
    refine (kh_delta0_truth_l Z.1 A tr kh_an_branch_m _ kh_an_branch_delta_l _
      (Fin.cases hq (Fin.cases hy (Fin.cases hx (Fin.cases hT own)))) hq).trans ?_
    exact (Formula.satisfies_conj_iff ..).trans (and_congr (kq_pair_word_sat_l Z.1 _ ..) (branch_sat_l ..))
  have pair {x y q} : Kq_pair_word_d ω L J ω x y q ↔
      Fn0_d ω ω x ∧ Fn0_d ω ω y ∧ Fn0_d ω ω q ∧ Rp_d I J x y q :=
    kq_pair_word_iff_l Z prod digits
  have readBody T x (hT : P T) (fx : Fn0_d ω ω x) :
      Kh_truth_d A P kh_an_exists_m (v₂ T x) ↔
        ∃ y q, M.mem y B ∧ M.mem q B ∧ Rp_d I J x y q ∧ Branch_d F T q := by
    constructor
    · rintro ⟨y,hy,q,hq,h⟩
      obtain_dep ⟨e,b⟩ := (readQ T x y q hT (real fx) hy hq).mp h
      obtain_dep ⟨_,fy,fq,r⟩ := pair.mp e
      exact_pack ⟨y,q,(ba.2 y).mpr (fn0_function_l K fy),(ba.2 q).mpr (fn0_function_l K fq),r,b⟩
    · rintro ⟨y,q,yB,qB,r,b⟩
      have fy := fn0_of_function_l K ((ba.2 y).mp yB)
      have fq := fn0_of_function_l K ((ba.2 q).mp qB)
      exact ⟨y,real fy,q,real fq,(readQ T x y q hT (real fx) (real fy) (real fq)).mpr ⟨pair.mpr ⟨fx,fy,fq,r⟩,b⟩⟩
  have read (T) (hT : P T) :
      Kh_truth_d A P kh_an_agree_m (v₁ T) ↔ ∀ x, M.mem x B →
          (M.mem x A ↔ ∃ y q, M.mem y B ∧ M.mem q B ∧ Rp_d I J x y q ∧ Branch_d F T q) := by
    simp only [kh_an_agree_m,Kh_truth_d,not_exists,Fin.cases_zero]
    constructor
    · intro h x xb
      have fx := fn0_of_function_l K ((ba.2 x).mp xb)
      have guard := (readX T x hT (real fx)).mpr fx
      have laws := Classical.byContradiction fun no => h x ⟨real fx,guard,no⟩
      exact ⟨fun a => (readBody T x hT fx).mp (Classical.byContradiction fun n => laws.1 ⟨a,n⟩),
        fun b => Classical.byContradiction fun n => laws.2 ⟨(readBody T x hT fx).mpr b,n⟩⟩
    · rintro h x ⟨hx,readFx,no⟩
      have fx := (readX T x hT hx).mp readFx
      have xb := (ba.2 x).mpr (fn0_function_l K fx)
      exact no ⟨fun ⟨a,n⟩ => n ((readBody T x hT fx).mpr ((h x xb).mp a)),
        fun ⟨b,n⟩ => n ((h x xb).mpr ((readBody T x hT fx).mp b))⟩
  refine Iff.trans ?_ (an_tree_iff_l I Z ba words count digits).symm
  change (∃ T, P T ∧ _ ∧ _) ↔ ∃ T, Atree_d I F B J T A
  constructor
  · rintro ⟨T,hT,t₁,t₂⟩
    obtain_dep ⟨C,body⟩ := tree_body_exists_l K F B T
    refine ⟨T,(readT T hT).mp t₁,C,body,fun x => ⟨?_,?_⟩⟩
    · intro xA
      have xb := sub x xA
      obtain_dep ⟨y,q,yb,qb,r,b⟩ := ((read T hT).mp t₂ x xb).mp xA
      exact_pack ⟨xb,y,q,yb,qb,r,(body q).mpr ⟨qb,b⟩⟩
    · rintro ⟨xb,y,q,yb,qb,r,qC⟩
      exact ((read T hT).mp t₂ x xb).mpr ⟨y,q,yb,qb,r,((body q).mp qC).2⟩
  · rintro ⟨T,t,C,body,proj⟩
    have hT := (hc T).mpr (ZF.h_subsets_l I Z lim hH fH T t.1)
    refine ⟨T,hT,(readT T hT).mpr t,(read T hT).mpr fun x xb => (proj x).trans ?_⟩
    exact ⟨fun ⟨_,y,q,yb,qb,r,c⟩ => ⟨y,q,yb,qb,r,((body q).mp c).2⟩,
      fun ⟨y,q,yb,qb,r,b⟩ => ⟨xb,y,q,yb,qb,r,(body q).mpr ⟨qb,b⟩⟩⟩

end YesMetaZFC.SetTheory.Pmax
