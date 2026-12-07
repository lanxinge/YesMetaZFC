import YesMetaZFC.SetTheory.Descriptive.Projective.Iteration
import YesMetaZFC.SetTheory.Descriptive.Topology.Analytic
import YesMetaZFC.SetTheory.Descriptive.Borel.Pullback
import YesMetaZFC.SetTheory.Descriptive.Topology.ContinuousLift
import YesMetaZFC.SetTheory.Descriptive.Borel.Universe
import YesMetaZFC.SetTheory.Descriptive.Coding.RealChoice
import YesMetaZFC.SetTheory.Notation.Predicate

/-! # 内部射影点类

Σ¹₀ 取已有 Borel 类；Σ¹ₙ 的码由一个 Borel 关系码及内部层号 n 组成。
每次后继先补再投影，Π¹ₙ 取相对补，Δ¹ₙ 为二者交。原公式同时覆盖标准与非标准层。
-/
namespace YesMetaZFC.SetTheory.Descriptive
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Ps_d / ps_m (ω A B J n K) in M using I :=
  ⟪∃ c C, Bcode_d(ω, A, A, c) ∧ Bden_d(ω, A, A, B, c, C) ∧ pval_sat_l(ω, B, J, n, C, K)⟫

set_predicate Pp_d / pp_m (ω A B J n K) in M using I :=
  ⟪∃ L, Ps_d(ω, A, B, J, n, L) ∧ cm_sat_l(B, L, K)⟫

set_predicate Pd_d / pd_m (ω A B J n K) in M using I :=
  ⟪Ps_d(ω, A, B, J, n, K) ∧ Pp_d(ω, A, B, J, n, K)⟫

theorem ps_subset_l {ω A B J n K} (h : Ps_d I ω A B J n K) : M.MemberSubset K B := by
  obtain_dep ⟨_, _, _, _, H, hH, hK⟩ := h
  exact hH.bound n K hK

theorem ps_zero_l (hZF : M.Models ZF) {ω A B J z K} (hω : M.IsOmega ω) (hz : ∀ x, ¬ M.mem x z) :
    Ps_d I ω A B J z K ↔ Borel_d I ω A A B K := by
  constructor
  · rintro ⟨c, C, hc, hC, hv⟩
    have e := (pval_zero_l I hZF hω hz (fun x hx => ((hC x).mp hx).1)).mp hv
    exact ⟨c, hc, e.symm ▸ hC⟩
  · rintro ⟨c, hc, hK⟩
    exact ⟨c, K, hc, hK, (pval_zero_l I hZF hω hz (fun x hx => ((hK x).mp hx).1)).mpr rfl⟩

/-- 后继层恰为上一 Π 层的实数投影；反向也构造同一初始码的后继求值。 -/
theorem ps_succ_l (hZF : M.Models ZF) {ω A B J n m K} (hω : M.IsOmega ω)
    (hn : M.mem n ω) (hm : M.SuccessorOf m n) : Ps_d I ω A B J m K ↔
      ∃ L, Pp_d I ω A B J n L ∧ Pr_d I B J L K := by
  constructor
  · rintro ⟨c, C, hc, hC, hv⟩
    obtain_dep ⟨D, hD, L, hl, hk⟩ := (pval_succ_l I hZF hω hn hm).mp hv
    exact ⟨L, ⟨D, ⟨c, C, hc, hC, hD⟩, hl⟩, hk⟩
  · rintro ⟨L, ⟨D, ⟨c, C, hc, hC, hv⟩, hl⟩, hk⟩
    exact ⟨c, C, hc, hC, (pval_succ_l I hZF hω hn hm).mpr ⟨D, hv, L, hl, hk⟩⟩

theorem ps_pp_compl_l (hE : Extensional M) {ω A B J n K L} (hK : M.MemberSubset K B) (h : Cm_d B K L) :
    Ps_d I ω A B J n K ↔ Pp_d I ω A B J n L := by
  refine ⟨fun hk => ⟨K, hk, h⟩, fun ⟨D, hd, hD⟩ => ?_⟩
  exact cm_unique_l hE (cm_symm_l (ps_subset_l I hd) hD) (cm_symm_l hK h) ▸ hd

theorem pp_zero_l (hZF : M.Models ZF) {ω A B J z K} (hω : M.IsOmega ω)
    (hA : Fseq_space_d I ω ω A) (hz : ∀ x, ¬ M.mem x z) :
    Pp_d I ω A B J z K ↔ Borel_d I ω A A B K := by
  constructor
  · rintro ⟨L, hL, hk⟩
    obtain_dep ⟨V, hv, hb⟩ := borel_compl_l I hZF hω hA ((ps_zero_l I hZF hω hz).mp hL)
    exact cm_unique_l hZF.1 hv hk ▸ hb
  · intro hk
    have hKB : M.MemberSubset K B := hk.elim fun c h => fun x hx => ((h.2 x).mp hx).1
    obtain_dep ⟨L, hl, hb⟩ := borel_compl_l I hZF hω hA hk
    exact ⟨L, (ps_zero_l I hZF hω hz).mpr hb, cm_symm_l hKB hl⟩

theorem ps_one_l (hZF : M.Models ZF) {ω A B J o K} (hω : M.IsOmega ω)
    (hA : Fseq_space_d I ω ω A) (ho : M.IsOrdinalOne o) : Ps_d I ω A B J o K ↔ An_d I ω A B J K := by
  obtain_dep ⟨z, hz, ho⟩ := ho
  obtain_dep ⟨e, he, heω⟩ := hω.1.1
  have hzω := hZF.1.eq_of_same_members e z (fun x => iff_of_false (he x) (hz x)) ▸ heω
  exact (ps_succ_l I hZF hω hzω ho).trans
    ((exists_congr fun L => and_congr_left fun _ => pp_zero_l I hZF (K := L) hω hA hz).trans (an_proj_l I).symm)

theorem pp_one_l (hZF : M.Models ZF) {ω A B J o K} (hω : M.IsOmega ω)
    (hA : Fseq_space_d I ω ω A) (ho : M.IsOrdinalOne o) : Pp_d I ω A B J o K ↔ Coan_d I ω A B J K :=
  exists_congr fun L => and_congr_left fun _ => ps_one_l I hZF (K := L) hω hA ho

theorem pd_zero_l (hZF : M.Models ZF) {ω A B J z K} (hω : M.IsOmega ω)
    (hA : Fseq_space_d I ω ω A) (hz : ∀ x, ¬ M.mem x z) :
    Pd_d I ω A B J z K ↔ Borel_d I ω A A B K := by
  exact (and_congr (ps_zero_l I hZF hω hz) (pp_zero_l I hZF hω hA hz)).trans ⟨And.left, fun h => ⟨h, h⟩⟩

theorem pd_compl_l (hE : Extensional M) {ω A B J n K L} (hK : M.MemberSubset K B) (h : Cm_d B K L) :
    Pd_d I ω A B J n K ↔ Pd_d I ω A B J n L := by
  have a := ps_pp_compl_l I (ω := ω) (A := A) (J := J) (n := n) hE hK h
  have b := ps_pp_compl_l I (ω := ω) (A := A) (J := J) (n := n) hE
    (fun x hx => ((h x).mp hx).1) (cm_symm_l hK h)
  exact ⟨fun hk => ⟨b.mpr hk.2, a.mp hk.1⟩, fun hl => ⟨a.mpr hl.2, b.mp hl.1⟩⟩

theorem borel_pd_one_l (hZF : M.Models ZF) {ω A B J o K} (hB : Baire_d I ω B)
    (hA : Fseq_space_d I ω ω A) (ha : M.CardinalLessOrEqual I A ω) (hJ : Npair_d I ω J)
    (ho : M.IsOrdinalOne o) (hK : Borel_d I ω A A B K) : Pd_d I ω A B J o K := by
  have hKB : M.MemberSubset K B := hK.elim fun c h => fun x hx => ((h.2 x).mp hx).1
  obtain_dep ⟨L, hl, hb⟩ := borel_compl_l I hZF hB.1 hA hK
  exact ⟨(ps_one_l I hZF hB.1 hA ho).mpr (borel_an_l I hZF hB hA ha hJ hK),
    (pp_one_l I hZF hB.1 hA ho).mpr ⟨L, borel_an_l I hZF hB hA ha hJ hb, cm_symm_l hKB hl⟩⟩

theorem pd_one_borel_l (hZF : M.Models ZF) {ω A B J o K} (hB : Baire_d I ω B)
    (hA : Fseq_space_d I ω ω A) (ha : M.CardinalLessOrEqual I A ω) (hJ : Npair_d I ω J)
    (ho : M.IsOrdinalOne o) : Pd_d I ω A B J o K ↔ Borel_d I ω A A B K :=
  (and_congr (ps_one_l I hZF hB.1 hA ho) (pp_one_l I hZF hB.1 hA ho)).trans (suslin_l I hZF hB hA ha hJ).symm

end YesMetaZFC.SetTheory.Descriptive

/-! ## 全部内部射影层的实际集合图

每层 Σ、Π 类都是 P(B) 的内部子集，Δ 类为它们的交；再把层号送到有序对
(Σ,Π)，形成定义域恰为内部 ω 的实际函数图。
-/
namespace YesMetaZFC.SetTheory.Descriptive
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Plevel_d / plevel_m (ω A B J n p) in M using I :=
  ⟪∃ S P, OrderedPairConvention.Interpretation.satisfies_code_iff(p, S, P) ∧ (∀ K, K ∈ S ↔ Ps_d(ω, A, B, J,
    n, K)) ∧ (∀ K, K ∈ P ↔ Pp_d(ω, A, B, J, n, K))⟫

theorem plevel_unique_l (hE : Extensional M) {ω A B J n p q}
    (h : Plevel_d I ω A B J n p) (k : Plevel_d I ω A B J n q) : p = q := by
  obtain_dep ⟨S, P, hp, hs, ht⟩ := h
  obtain_dep ⟨S', P', hq, hs', ht'⟩ := k
  have e := hE.eq_of_same_members S S' (fun K => (hs K).trans (hs' K).symm)
  subst S'
  have e := hE.eq_of_same_members P P' (fun K => (ht K).trans (ht' K).symm)
  subst P'
  exact I.unique hp hq

theorem plevel_exists_l (hZF : M.Models ZF) (ω A B J n : M.Domain) : ∃ p, Plevel_d I ω A B J n p := by
  obtain_dep ⟨P, hP⟩ := ZF.exists_powerSet hZF B
  let ρ : Env M 5 := ((((⟨fun _ => ω, fun _ => ω⟩ : Env M 1).push A).push B).push J).push n
  let φ : UnarySchema 5 := { code := closedₛ ps_m (𝒞 := 𝒞) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  let ψ : UnarySchema 5 := { code := closedₛ pp_m (𝒞 := 𝒞) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  obtain_dep ⟨S, hS'⟩ := ZF.separation_exists_d hZF φ ρ P
  obtain_dep ⟨Q, hQ'⟩ := ZF.separation_exists_d hZF ψ ρ P
  have hS K : M.mem K S ↔ Ps_d I ω A B J n K := ((hS' K).trans
    (and_congr_right fun _ => readₛ ps_sat_l I hZF.1 _ _ _ _ _ _ _)).trans
      ⟨And.right, fun h => ⟨(hP K).mpr (ps_subset_l I h), h⟩⟩
  have hQ K : M.mem K Q ↔ Pp_d I ω A B J n K := ((hQ' K).trans
    (and_congr_right fun _ => readₛ pp_sat_l I hZF.1 _ _ _ _ _ _ _)).trans
      ⟨And.right, fun h => ⟨(hP K).mpr (h.elim fun _ h => fun x hx => ((h.2 x).mp hx).1), h⟩⟩
  obtain_dep ⟨p, hp⟩ := I.total S Q
  exact_pack ⟨p, S, Q, hp, hS, hQ⟩

theorem plevel_delta_l (hKP : M.Models KP) {ω A B J n p} (h : Plevel_d I ω A B J n p) :
    ∃ D, ∀ K, M.mem K D ↔ Pd_d I ω A B J n K := by
  obtain_dep ⟨S, P, _, hs, hp⟩ := h
  obtain_dep ⟨D, hD⟩ := KP.intersection_exists_d hKP S P
  exact ⟨D, fun K => (hD K).trans (and_congr (hs K) (hp K))⟩

set_predicate Phier_d / phier_m (ω A B J H) in M using I :=
  ⟪Formula.satisfies_isFunction_iff(H) ∧ (∀ n p, Formula.satisfies_orderedPairMem_iff(n, p, H) ↔ n ∈ ω ∧
    Plevel_d(ω, A, B, J, n, p))⟫

theorem phier_exists_unique_l (hZF : M.Models ZF) (ω A B J : M.Domain) :
    ∃ H, Phier_d I ω A B J H ∧ ∀ G, Phier_d I ω A B J G → G = H := by
  obtain_dep ⟨P, hP⟩ := ZF.exists_powerSet hZF B
  obtain_dep ⟨Q, hQ⟩ := ZF.exists_powerSet hZF P
  obtain_dep ⟨V, hV⟩ := ZF.exists_cartesianProduct hZF I Q Q
  let ρ : Env M 4 := (((⟨fun _ => ω, fun _ => ω⟩ : Env M 1).push A).push B).push J
  let φ : BinarySchema 4 := { code := closedₛ plevel_m (𝒞 := 𝒞) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have hp n p : φ.denote ρ n p ↔ Plevel_d I ω A B J n p := readₛ plevel_sat_l I hZF.1 _ _ _ _ _ _ _
  obtain_dep ⟨H, hH, he⟩ := ZF.exists_setFunctionFromTo_of_denote hZF I φ ρ (source := ω) (target := V)
    (fun n _ => (plevel_exists_l I hZF ω A B J n).imp fun p h => (hp n p).mpr h)
    (fun n _ p q h k => plevel_unique_l I hZF.1 ((hp n p).mp h) ((hp n q).mp k))
    (by
      intro n p _ h
      obtain_dep ⟨S, R, hp, hs, hr⟩ := (hp n p).mp h
      exact (hV p).mpr ⟨S, (hQ S).mpr (fun K hK => (hP K).mpr (ps_subset_l I ((hs K).mp hK))),
        R, (hQ R).mpr (fun K hK => (hP K).mpr (((hr K).mp hK).elim fun L h => fun x hx => ((h.2 x).mp hx).1)), hp⟩)
  have hh : Phier_d I ω A B J H := ⟨hH.1, fun n p => (he n p).trans (and_congr_right fun _ => hp n p)⟩
  exact ⟨H, hh, fun G hg => hg.1.1.eq_of_pairMember_iff hZF.1 hh.1.1
    (fun n p => (hg.2 n p).trans (hh.2 n p).symm)⟩

end YesMetaZFC.SetTheory.Descriptive

/-! ## 射影层次的内部单调性

起点是已构造的 Borel 解析表示；投影和取补将相邻层包含传递到下一层。
两次归纳都使用实际原公式分离，结论覆盖模型内任意有限层号。
-/
namespace YesMetaZFC.SetTheory.Descriptive
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

theorem ps_next_l (hZF : M.Models ZF) {ω A B J} (hB : Baire_d I ω B)
    (hA : Fseq_space_d I ω ω A) (ha : M.CardinalLessOrEqual I A ω) (hJ : Npair_d I ω J) :
    ∀ n, M.mem n ω → ∀ m K, M.SuccessorOf m n → Ps_d I ω A B J n K → Ps_d I ω A B J m K := by
  let ρ : Env M 4 := (((⟨fun _ => ω, fun _ => ω⟩ : Env M 1).push A).push B).push J
  let φ : UnarySchema 4 := {
    code := closedₛ .forallE (.forallE (.imp (Formula.isSuccessor (.bound 1) (.bound 2))
      (.imp (ps_m (𝒞 := 𝒞) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) .newest)
        (ps_m (𝒞 := 𝒞) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 1) .newest)))) }
  have hp n : φ.denote ρ n ↔ ∀ m K, M.SuccessorOf m n → Ps_d I ω A B J n K → Ps_d I ω A B J m K := by
    simp only [φ, schema_eval, Formula.satisfies_forall_iff, Formula.satisfies_imp_iff,
      Formula.satisfies_isSuccessor_iff, ps_sat_l I hZF.1]; rfl
  apply hB.1.induction (fun n => ∀ m K, M.SuccessorOf m n → Ps_d I ω A B J n K → Ps_d I ω A B J m K)
  · obtain_dep ⟨C, hC⟩ := ZF.separation_exists_d hZF φ ρ ω
    exact ⟨C, fun n => (hC n).trans (and_congr_right fun _ => hp n)⟩
  · intro z hz m K hm hk
    exact (ps_one_l I hZF hB.1 hA ⟨z, hz, hm⟩).mpr
      (borel_an_l I hZF hB hA ha hJ ((ps_zero_l I hZF hB.1 hz).mp hk))
  · intro n hn ih m hmn l K hlm hk
    obtain_dep ⟨m', hm', hmω⟩ := hB.1.1.2 n hn
    have hmω := Structure.SuccessorOf.eq hZF.1 hm' hmn ▸ hmω
    obtain_dep ⟨L, ⟨D, hd, hc⟩, hp⟩ := (ps_succ_l I hZF hB.1 hn hmn).mp hk
    exact (ps_succ_l I hZF hB.1 hmω hlm).mpr ⟨L, ⟨D, ih m D hmn hd, hc⟩, hp⟩

theorem ps_mono_l (hZF : M.Models ZF) {ω A B J} (hB : Baire_d I ω B)
    (hA : Fseq_space_d I ω ω A) (ha : M.CardinalLessOrEqual I A ω) (hJ : Npair_d I ω J) :
    ∀ m, M.mem m ω → ∀ n K, M.mem n m → Ps_d I ω A B J n K → Ps_d I ω A B J m K := by
  let ρ : Env M 4 := (((⟨fun _ => ω, fun _ => ω⟩ : Env M 1).push A).push B).push J
  let φ : UnarySchema 4 := {
    code := closedₛ .forallE (.forallE (.imp (.mem (.bound 1) (.bound 2))
      (.imp (ps_m (𝒞 := 𝒞) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 1) .newest)
        (ps_m (𝒞 := 𝒞) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) .newest)))) }
  have hp m : φ.denote ρ m ↔ ∀ n K, M.mem n m → Ps_d I ω A B J n K → Ps_d I ω A B J m K := by
    simp only [φ, schema_eval, Formula.satisfies_forall_iff, Formula.satisfies_imp_iff,
      Formula.satisfies_mem_iff, ps_sat_l I hZF.1]; rfl
  apply hB.1.induction (fun m => ∀ n K, M.mem n m → Ps_d I ω A B J n K → Ps_d I ω A B J m K)
  · obtain_dep ⟨C, hC⟩ := ZF.separation_exists_d hZF φ ρ ω
    exact ⟨C, fun m => (hC m).trans (and_congr_right fun _ => hp m)⟩
  · exact fun z hz n _ hn _ => (hz n hn).elim
  · intro m hm ih l hl n K hn hk
    apply ps_next_l I hZF hB hA ha hJ m hm l K hl
    rcases (hl n).mp hn with hn | hn
    · exact ih n K hn hk
    · exact hZF.1.eq_of_same_members n m hn ▸ hk

theorem pp_mono_l (hZF : M.Models ZF) {ω A B J n m K} (hB : Baire_d I ω B)
    (hA : Fseq_space_d I ω ω A) (ha : M.CardinalLessOrEqual I A ω) (hJ : Npair_d I ω J)
    (hm : M.mem m ω) (hn : M.mem n m) (hK : Pp_d I ω A B J n K) : Pp_d I ω A B J m K := by
  obtain_dep ⟨L, hl, hc⟩ := hK
  exact ⟨L, ps_mono_l I hZF hB hA ha hJ m hm n L hn hl, hc⟩

theorem pd_mono_l (hZF : M.Models ZF) {ω A B J n m K} (hB : Baire_d I ω B)
    (hA : Fseq_space_d I ω ω A) (ha : M.CardinalLessOrEqual I A ω) (hJ : Npair_d I ω J)
    (hm : M.mem m ω) (hn : M.mem n m) (hK : Pd_d I ω A B J n K) : Pd_d I ω A B J m K :=
  ⟨ps_mono_l I hZF hB hA ha hJ m hm n K hn hK.1, pp_mono_l I hZF hB hA ha hJ hm hn hK.2⟩

end YesMetaZFC.SetTheory.Descriptive

/-! ## 单个内部射影码

码为 (n,(ε,c))：n 是内部层号，ε=0 表示 Σ 分支，ε=1 表示其补，c 是 Borel 码。
解释唯一且实际存在；这里没有外部自然数长度的语法替代。
-/
namespace YesMetaZFC.SetTheory.Descriptive
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Ppack_d / ppack_m (p n t c) in M using I :=
  ⟪∃ q, OrderedPairConvention.Interpretation.satisfies_code_iff(p, n, q) ∧
    OrderedPairConvention.Interpretation.satisfies_code_iff(q, t, c)⟫

theorem ppack_exists_l (n t c : M.Domain) : ∃ p, Ppack_d I p n t c := by
  obtain_dep ⟨q, hq⟩ := I.total t c
  obtain_dep ⟨p, hp⟩ := I.total n q
  exact ⟨p, q, hp, hq⟩
theorem ppack_unique_l {p n t c n' t' c'} (h : Ppack_d I p n t c) (k : Ppack_d I p n' t' c') :
    n = n' ∧ t = t' ∧ c = c' := by
  obtain_dep ⟨q, hp, hq⟩ := h
  obtain_dep ⟨q', hp', hq'⟩ := k
  obtain ⟨rfl, rfl⟩ := I.injective hp hp'
  exact ⟨rfl, I.injective hq hq'⟩

set_predicate Pcode_d / pcode_m (ω A p) in M using I :=
  ⟪∃ x1 x2 x3, Ppack_d(p, x1, x2, x3) ∧ x1 ∈ ω ∧ (Formula.satisfies_isEmpty_iff(x2) ∨
    Formula.satisfies_isOrdinalOne_iff(x2)) ∧ Bcode_d(ω, A, A, x3)⟫

set_predicate Pden_d / pden_m (ω A B J p K) in M using I :=
  ⟪∃ x1 x2 x3 x4 x5, Ppack_d(p, x1, x2, x3) ∧ Bden_d(ω, A, A, B, x3, x4) ∧ pval_sat_l(ω, B, J, x1, x4, x5)
    ∧ (Formula.satisfies_isEmpty_iff(x2) ∧ Formula.satisfies_extensionalEq_iff_eq(x5, K) ∨
    Formula.satisfies_isOrdinalOne_iff(x2) ∧ cm_sat_l(B, x5, K))⟫

omit I in
theorem ptag_disjoint_l {t : M.Domain} (ht : ∀ x, ¬ M.mem x t) (ho : M.IsOrdinalOne t) : False :=
  ho.elim fun z h => ht z h.2.predecessor_mem

theorem pden_unique_l (hZF : M.Models ZF) {ω A B J p K L} (hω : M.IsOmega ω)
    (h : Pden_d I ω A B J p K) (k : Pden_d I ω A B J p L) : K = L := by
  obtain_dep ⟨n, t, c, C, D, hp, hc, hd, hv⟩ := h
  obtain_dep ⟨n', t', c', C', D', hp', hc', hd', hv'⟩ := k
  obtain ⟨rfl, rfl, rfl⟩ := ppack_unique_l I hp hp'
  have e := hZF.1.eq_of_same_members C C' (fun x => (hc x).trans (hc' x).symm)
  subst C'
  have e := pval_unique_l I hZF hω hd hd'
  subst D'
  rcases hv with ⟨ht, hk⟩ | ⟨ht, hk⟩ <;> rcases hv' with ⟨ht', hl⟩ | ⟨ht', hl⟩
  · exact hk.symm.trans hl
  · exact (ptag_disjoint_l ht ht').elim
  · exact (ptag_disjoint_l ht' ht).elim
  · exact cm_unique_l hZF.1 hk hl

theorem pden_exists_unique_l (hZF : M.Models ZF) {ω A B J p} (hω : M.IsOmega ω) (hp : Pcode_d I ω A p) :
    ∃ K, Pden_d I ω A B J p K ∧ ∀ L, Pden_d I ω A B J p L → L = K := by
  obtain_dep ⟨n, t, c, hp, hn, ht, _⟩ := hp
  obtain_dep ⟨C, hc, _⟩ := bden_exists_unique_l I hZF ω A A B c
  obtain_dep ⟨D, hd, _⟩ := pval_exists_unique_l I hZF (J := J) hω hn (fun x hx => ((hc x).mp hx).1)
  have out : ∃ K, Pden_d I ω A B J p K := by
    rcases ht with ht | ht
    · exact_pack ⟨D, n, t, c, C, D, hp, hc, hd, Or.inl ⟨ht, rfl⟩⟩
    · obtain_dep ⟨K, hk⟩ := cm_exists_l (ZF.modelsKP hZF) B D
      exact_pack ⟨K, n, t, c, C, D, hp, hc, hd, Or.inr ⟨ht, hk⟩⟩
  obtain_dep ⟨K, hK⟩ := out
  exact ⟨K, hK, fun L hL => pden_unique_l I hZF hω hL hK⟩

set_predicate Projective_d / projective_m (ω A B J K) in M using I :=
  ⟪∃ n ∈ ω, Ps_d(ω, A, B, J, n, K) ∨ Pp_d(ω, A, B, J, n, K)⟫

theorem projective_code_l (hZF : M.Models ZF) {ω A B J K} (hω : M.IsOmega ω) :
    Projective_d I ω A B J K ↔ ∃ p, Pcode_d I ω A p ∧ Pden_d I ω A B J p K := by
  constructor
  · rintro ⟨n, hn, hk | hk⟩
    · obtain_dep ⟨c, C, hc, hC, hv⟩ := hk
      obtain_dep ⟨t, ht⟩ := KP.exists_empty (ZF.modelsKP hZF)
      obtain_dep ⟨p, hp⟩ := ppack_exists_l I n t c
      exact_pack ⟨p, ⟨n, t, c, hp, hn, Or.inl ht, hc⟩, n, t, c, C, K, hp, hC, hv, Or.inl ⟨ht, rfl⟩⟩
    · obtain_dep ⟨L, ⟨c, C, hc, hC, hv⟩, hL⟩ := hk
      obtain_dep ⟨t, ht, _⟩ := hω.exists_ordinalOne_mem
      obtain_dep ⟨p, hp⟩ := ppack_exists_l I n t c
      exact_pack ⟨p, ⟨n, t, c, hp, hn, Or.inr ht, hc⟩, n, t, c, C, L, hp, hC, hv, Or.inr ⟨ht, hL⟩⟩
  · rintro ⟨p, ⟨n, t, c, hp, hn, _, hc⟩, n', t', c', C, D, hp', hC, hv, ht⟩
    obtain ⟨rfl, rfl, rfl⟩ := ppack_unique_l I hp hp'
    refine ⟨n, hn, ?_⟩
    exact ht.elim (fun h => Or.inl ⟨c, C, hc, hC, h.2 ▸ hv⟩)
      (fun h => Or.inr ⟨D, ⟨c, C, hc, hC, hv⟩, h.2⟩)

theorem projective_compl_l (hKP : M.Models KP) {ω A B J K} (hK : Projective_d I ω A B J K) :
    ∃ L, Cm_d B K L ∧ Projective_d I ω A B J L := by
  obtain ⟨n, hn, hk | hk⟩ := hK
  · obtain_dep ⟨L, hl⟩ := cm_exists_l hKP B K
    exact ⟨L, hl, n, hn, Or.inr ⟨K, hk, hl⟩⟩
  · obtain_dep ⟨L, hl, hc⟩ := hk
    exact ⟨L, cm_symm_l (ps_subset_l I hl) hc, n, hn, Or.inl hl⟩

theorem projective_collection_l (hZF : M.Models ZF) (ω A B J : M.Domain) :
    ∃ C, ∀ K, M.mem K C ↔ Projective_d I ω A B J K := by
  obtain_dep ⟨P, hP⟩ := ZF.exists_powerSet hZF B
  let ρ : Env M 4 := (((⟨fun _ => ω, fun _ => ω⟩ : Env M 1).push A).push B).push J
  let φ : UnarySchema 4 := { code := closedₛ projective_m (𝒞 := 𝒞) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  obtain_dep ⟨C, hC⟩ := ZF.separation_exists_d hZF φ ρ P
  refine ⟨C, fun K => ((hC K).trans (and_congr_right fun _ => readₛ projective_sat_l I hZF.1 _ _ _ _ _ _)).trans
    ⟨And.right, fun h => ⟨?_, h⟩⟩⟩
  obtain ⟨_, _, h | h⟩ := h
  · exact (hP K).mpr (ps_subset_l I h)
  · exact (hP K).mpr (h.elim fun L h => fun x hx => ((h.2 x).mp hx).1)

end YesMetaZFC.SetTheory.Descriptive

/-! ## 射影码的补与交替量词

直接改写 (层号,极性,Borel 码)：补仅翻转极性；增加量词还把层号取后继。
改写关系由原公式给出且输出唯一，因而可作用于整个内部码族。
-/
namespace YesMetaZFC.SetTheory.Descriptive
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

theorem ppack_ext_l {p q n t c} (h : Ppack_d I p n t c) (k : Ppack_d I q n t c) : p = q := by
  obtain_dep ⟨a, ha, hb⟩ := h
  obtain_dep ⟨b, hc, hd⟩ := k
  exact I.unique ha (I.unique hd hb ▸ hc)

/-- 指定层号和极性的合法码；层号依然是内部集合。 -/
set_predicate Pc_d / pc_m (ω A n t p) in M using I :=
  ⟪n ∈ ω ∧ (Formula.satisfies_isEmpty_iff(t) ∨ Formula.satisfies_isOrdinalOne_iff(t)) ∧ (∃ x1, Ppack_d(p,
    n, t, x1) ∧ Bcode_d(ω, A, A, x1))⟫

theorem pc_code_l {ω A n t p} (h : Pc_d I ω A n t p) : Pcode_d I ω A p := by
  obtain_dep ⟨hn, ht, c, hp, hc⟩ := h
  exact_pack ⟨n, t, c, hp, hn, ht, hc⟩

theorem pden_subset_l {ω A B J p K} (h : Pden_d I ω A B J p K) : M.MemberSubset K B := by
  obtain_dep ⟨n, _, _, _, D, _, _, hv, ht⟩ := h
  obtain_dep ⟨H, hH, hn⟩ := hv
  exact ht.elim (fun h => h.2 ▸ hH.bound _ D hn) (fun h x hx => ((h.2 x).mp hx).1)

theorem pc_sigma_l {ω A B J n z K} (hn : M.mem n ω) (hz : ∀ x, ¬ M.mem x z) :
    Ps_d I ω A B J n K ↔ ∃ p, Pc_d I ω A n z p ∧ Pden_d I ω A B J p K := by
  constructor
  · rintro ⟨c, C, hc, hC, hv⟩
    obtain_dep ⟨p, hp⟩ := ppack_exists_l I n z c
    exact_pack ⟨p, ⟨hn, Or.inl hz, c, hp, hc⟩, n, z, c, C, K, hp, hC, hv, Or.inl ⟨hz, rfl⟩⟩
  · rintro ⟨p, ⟨_, _, c, hp, hc⟩, m, t, d, C, D, hq, hC, hv, ht⟩
    obtain_dep ⟨hm, ht', hd⟩ := ppack_unique_l I hq hp
    subst m t d
    exact ht.elim (fun h => ⟨c, C, hc, hC, h.2 ▸ hv⟩) (fun h => (ptag_disjoint_l hz h.1).elim)

theorem pc_pi_l {ω A B J n o K} (hn : M.mem n ω) (ho : M.IsOrdinalOne o) :
    Pp_d I ω A B J n K ↔ ∃ p, Pc_d I ω A n o p ∧ Pden_d I ω A B J p K := by
  constructor
  · rintro ⟨D, ⟨c, C, hc, hC, hv⟩, hd⟩
    obtain_dep ⟨p, hp⟩ := ppack_exists_l I n o c
    exact_pack ⟨p, ⟨hn, Or.inr ho, c, hp, hc⟩, n, o, c, C, D, hp, hC, hv, Or.inr ⟨ho, hd⟩⟩
  · rintro ⟨p, ⟨_, _, c, hp, hc⟩, m, t, d, C, D, hq, hC, hv, ht⟩
    obtain_dep ⟨hm, ht', hd⟩ := ppack_unique_l I hq hp
    subst m t d
    exact ht.elim (fun h => (ptag_disjoint_l h.1 ho).elim) (fun h => ⟨D, ⟨c, C, hc, hC, hv⟩, h.2⟩)

variable (hE : Extensional M) (b : Bool) in
/-- false 为补码，true 为下一层的对偶量词码。两种操作均保留原 Borel 矩阵。 -/
set_predicate Pedit_d / pedit_m (p q) in M using I, hE :=
  ⟪∃ n m t u c, Ppack_d(p, n, t, c) ∧ Ppack_d(q, m, u, c) ∧
    (if b then Formula.satisfies_isSuccessor_iff(m, n) else Formula.satisfies_extensionalEq_iff_eq(m, n)) ∧
    ((Formula.satisfies_isEmpty_iff(t) ∧ Formula.satisfies_isOrdinalOne_iff(u)) ∨
      (Formula.satisfies_isOrdinalOne_iff(t) ∧ Formula.satisfies_isEmpty_iff(u)))⟫

@[simp] theorem pedit_closed_l (b : Bool) {d} (p q : Term d)
    (hp : p.freeSupport = []) (hq : q.freeSupport = []) : (pedit_m (𝒞 := 𝒞) b p q).FreeClosed := by
  cases b <;> simp -implicitDefEqProofs [pedit_m, Definitional.Formula.FreeClosed, hp, hq]
theorem pedit_unique_l (hE : Extensional M) {b p q r} (h : Pedit_d I b p q) (k : Pedit_d I b p r) : q = r := by
  obtain_dep ⟨n, m, t, u, c, hp, hq, hm, ht⟩ := h
  obtain_dep ⟨n', m', t', u', c', hp', hr, hm', ht'⟩ := k
  obtain_dep ⟨en, et, ec⟩ := ppack_unique_l I hp hp'
  subst n' t' c'
  have e : m = m' := by
    cases b
    · exact hm.trans hm'.symm
    · exact Structure.SuccessorOf.eq hE hm hm'
  subst m'
  have e : u = u' := by
    rcases ht with ⟨ht, hu⟩ | ⟨ht, hu⟩ <;> rcases ht' with ⟨ht', hu'⟩ | ⟨ht', hu'⟩
    · exact Structure.IsOrdinalOne.eq hE hu hu'
    · exact (ptag_disjoint_l ht ht').elim
    · exact (ptag_disjoint_l ht' ht).elim
    · exact hE.eq_of_same_members u u' (fun x => iff_of_false (hu x) (hu' x))
  exact ppack_ext_l I hq (e.symm ▸ hr)

theorem pedit_exists_l (hKP : M.Models KP) {ω A p} (hω : M.IsOmega ω)
    (hp : Pcode_d I ω A p) (b : Bool) : ∃ q, Pedit_d I b p q ∧ Pcode_d I ω A q := by
  obtain_dep ⟨n, t, c, hp, hn, ht, hc⟩ := hp
  obtain_dep ⟨z, hz⟩ := KP.exists_empty hKP
  obtain_dep ⟨o, ho⟩ := KP.exists_successor hKP z
  have tag : ∃ u, ((∀ x, ¬ M.mem x t) ∧ M.IsOrdinalOne u) ∨ (M.IsOrdinalOne t ∧ ∀ x, ¬ M.mem x u) :=
    ht.elim (fun h => ⟨o, Or.inl ⟨h, z, hz, ho⟩⟩) (fun h => ⟨z, Or.inr ⟨h, hz⟩⟩)
  obtain_dep ⟨u, hu⟩ := tag
  have level : ∃ m, M.mem m ω ∧ (if b then M.SuccessorOf m n else m = n) := by
    cases b
    · exact ⟨n, hn, rfl⟩
    · obtain_dep ⟨m, hm, hmω⟩ := hω.1.2 n hn
      exact ⟨m, hmω, hm⟩
  obtain_dep ⟨m, hmω, hm⟩ := level
  obtain_dep ⟨q, hq⟩ := ppack_exists_l I m u c
  exact_pack ⟨q, ⟨n, m, t, u, c, hp, hq, hm, hu⟩,
    m, u, c, hq, hmω, hu.elim (fun h => Or.inr h.2) (fun h => Or.inl h.2), hc⟩

theorem pedit_compl_l (hE : Extensional M) {ω A B J p q K L} (h : Pedit_d I false p q)
    (hp : Pden_d I ω A B J p K) (hl : Cm_d B K L) : Pden_d I ω A B J q L := by
  obtain_dep ⟨n, m, t, u, c, hp', hq, hm, ht⟩ := h
  obtain_dep ⟨n', t', c', C, D, hp, hC, hv, hk⟩ := hp
  obtain_dep ⟨en, et, ec⟩ := ppack_unique_l I hp hp'
  subst n' t' c'
  have hm : m = n := hm
  subst m
  refine_pack ⟨n, u, c, C, D, hq, hC, hv, ?_⟩
  rcases ht with ⟨ht, hu⟩ | ⟨ht, hu⟩ <;> rcases hk with ⟨ht', hk⟩ | ⟨ht', hk⟩
  · exact Or.inr ⟨hu, hk.symm ▸ hl⟩
  · exact (ptag_disjoint_l ht ht').elim
  · exact (ptag_disjoint_l ht' ht).elim
  · obtain_dep ⟨H, hH, hn⟩ := hv
    have hd := cm_symm_l (hH.bound n D hn) hk
    exact Or.inl ⟨hu, cm_unique_l hE hd hl⟩

end YesMetaZFC.SetTheory.Descriptive

/-! ## 射影码量词的集合语义

Π¹ₙ 上加存在量词得到 Σ¹ₙ₊₁，Σ¹ₙ 上加全称量词得到 Π¹ₙ₊₁。
全称量词也直接给出逐实数判据；自由变量和见证均量化于内部 Baire 空间。
-/
namespace YesMetaZFC.SetTheory.Descriptive
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate All_d / all_m (B J R K) in M using I :=
  ⟪∀ x, x ∈ K ↔ x ∈ B ∧ (∀ y z, y ∈ B → z ∈ B → rp_sat_l(J, x, y, z) → z ∈ R)⟫

theorem all_compl_l {B J R C D K} (hc : Cm_d B R C) (hd : Pr_d I B J C D)
    (hk : Cm_d B D K) : All_d I B J R K := by
  classical
  intro x
  refine (hk x).trans (and_congr_right fun hx => ⟨?_, ?_⟩)
  · intro hn y z hy hz hp
    exact Classical.byContradiction (fun hr => hn ((hd x).mpr ⟨hx, y, z, hy, hz, hp, (hc z).mpr ⟨hz, hr⟩⟩))
  · intro h hxD
    obtain_dep ⟨_, y, z, hy, hz, hp, hzC⟩ := (hd x).mp hxD
    exact ((hc z).mp hzC).2 (h y z hy hz hp)

theorem all_unique_l (hE : Extensional M) {B J R K L} (h : All_d I B J R K) (k : All_d I B J R L) : K = L :=
  hE.eq_of_same_members K L (fun x => (h x).trans (k x).symm)

theorem all_exists_l (hZF : M.Models ZF) (B J R : M.Domain) : ∃ K, All_d I B J R K := by
  obtain_dep ⟨C, hc⟩ := cm_exists_l (ZF.modelsKP hZF) B R
  obtain_dep ⟨D, hd⟩ := pr_exists_l I hZF B J C
  obtain_dep ⟨K, hk⟩ := cm_exists_l (ZF.modelsKP hZF) B D
  exact ⟨K, all_compl_l I hc hd hk⟩

/-- 补码与补集同时构造；仅要求 KP 和已有解释。 -/
theorem pcode_compl_l (hKP : M.Models KP) {ω A B J p K} (hω : M.IsOmega ω)
    (hp : Pcode_d I ω A p) (hk : Pden_d I ω A B J p K) :
    ∃ q L, Pedit_d I false p q ∧ Pcode_d I ω A q ∧ Cm_d B K L ∧ Pden_d I ω A B J q L := by
  obtain_dep ⟨q, hq, hq'⟩ := pedit_exists_l I hKP hω hp false
  obtain_dep ⟨L, hl⟩ := cm_exists_l hKP B K
  exact_pack ⟨q, L, hq, hq', hl, pedit_compl_l I hKP.1 hq hk hl⟩

theorem pedit_proj_l (hZF : M.Models ZF) {ω A B J n o p q K L} (hω : M.IsOmega ω)
    (hc : Pc_d I ω A n o p) (ho : M.IsOrdinalOne o) (he : Pedit_d I true p q)
    (hk : Pden_d I ω A B J p K) (hl : Pr_d I B J K L) : Pden_d I ω A B J q L := by
  obtain_dep ⟨hn, _, c, hp, _⟩ := hc
  obtain_dep ⟨n', m, t, u, c', hp', hq, hm, ht⟩ := he
  obtain_dep ⟨en, et, ec⟩ := ppack_unique_l I hp' hp
  subst n' t c'
  obtain_dep ⟨n', t, c', C, D, hp', hC, hv, hd⟩ := hk
  obtain_dep ⟨en, et, ec⟩ := ppack_unique_l I hp' hp
  subst n' t c'
  have hu : ∀ x, ¬ M.mem x u := ht.elim (fun h => (ptag_disjoint_l h.1 ho).elim) And.right
  have hd : Cm_d B D K := hd.elim (fun h => (ptag_disjoint_l h.1 ho).elim) And.right
  exact_pack ⟨m, u, c, C, L, hq, hC, (pval_succ_l I hZF hω hn hm).mpr ⟨D, hv, K, hd, hl⟩, Or.inl ⟨hu, rfl⟩⟩

theorem pedit_all_l (hZF : M.Models ZF) {ω A B J n z p q K L} (hω : M.IsOmega ω)
    (hc : Pc_d I ω A n z p) (hz : ∀ x, ¬ M.mem x z) (he : Pedit_d I true p q)
    (hk : Pden_d I ω A B J p K) (hl : All_d I B J K L) : Pden_d I ω A B J q L := by
  obtain_dep ⟨hn, _, c, hp, _⟩ := hc
  obtain_dep ⟨n', m, t, u, c', hp', hq, hm, ht⟩ := he
  obtain_dep ⟨en, et, ec⟩ := ppack_unique_l I hp' hp
  subst n' t c'
  obtain_dep ⟨n', t, c', C, D, hp', hC, hv, hd⟩ := hk
  obtain_dep ⟨en, et, ec⟩ := ppack_unique_l I hp' hp
  subst n' t c'
  have hu : M.IsOrdinalOne u := ht.elim And.right (fun h => (ptag_disjoint_l hz h.1).elim)
  have e : D = K := hd.elim And.right (fun h => (ptag_disjoint_l hz h.1).elim)
  subst D
  obtain_dep ⟨V, hvC⟩ := cm_exists_l (ZF.modelsKP hZF) B K
  obtain_dep ⟨W, hw⟩ := pr_exists_l I hZF B J V
  obtain_dep ⟨L', hl'⟩ := cm_exists_l (ZF.modelsKP hZF) B W
  have e := all_unique_l I hZF.1 (all_compl_l I hvC hw hl') hl
  exact_pack ⟨m, u, c, C, W, hq, hC, (pval_succ_l I hZF hω hn hm).mpr ⟨K, hv, V, hvC, hw⟩,
    Or.inr ⟨hu, e ▸ hl'⟩⟩

/-- 同一实际改写给出所有层的量词运算；极性决定存在或全称。 -/
theorem pcode_quant_l (hZF : M.Models ZF) {ω A B J n t p K} (hω : M.IsOmega ω)
    (hc : Pc_d I ω A n t p) (hk : Pden_d I ω A B J p K) :
    ∃ m u q L, M.SuccessorOf m n ∧ Pc_d I ω A m u q ∧ Pedit_d I true p q ∧
      Pden_d I ω A B J q L ∧
      (((∀ x, ¬ M.mem x t) ∧ M.IsOrdinalOne u ∧ All_d I B J K L) ∨
       (M.IsOrdinalOne t ∧ (∀ x, ¬ M.mem x u) ∧ Pr_d I B J K L)) := by
  obtain_dep ⟨q, he, hq⟩ := pedit_exists_l I (ZF.modelsKP hZF) hω (pc_code_l I hc) true
  obtain_dep ⟨n', m, t', u, c, hp, hq', hm, ht⟩ := he
  obtain_dep ⟨d, hd, _⟩ := hc.2.2
  obtain_dep ⟨en, et, ec⟩ := ppack_unique_l I hp hd
  subst n' t' d
  obtain_dep ⟨m', u', c', hq'', hmω, _, hc'⟩ := hq
  obtain_dep ⟨en, et, ec⟩ := ppack_unique_l I hq'' hq'
  subst m' u' c'
  have he : Pedit_d I true p q := ⟨n, m, t, u, c, hp, hq', hm, ht⟩
  have out : Pc_d I ω A m u q := ⟨hmω, ht.elim (fun h => Or.inr h.2) (fun h => Or.inl h.2), c, hq', hc'⟩
  rcases ht with ⟨ht, hu⟩ | ⟨ht, hu⟩
  · obtain_dep ⟨L, hl⟩ := all_exists_l I hZF B J K
    exact_pack ⟨m, u, q, L, hm, out, he, pedit_all_l I hZF hω hc ht he hk hl, Or.inl ⟨ht, hu, hl⟩⟩
  · obtain_dep ⟨L, hl⟩ := pr_exists_l I hZF B J K
    exact_pack ⟨m, u, q, L, hm, out, he, pedit_proj_l I hZF hω hc ht he hk hl, Or.inr ⟨ht, hu, hl⟩⟩

end YesMetaZFC.SetTheory.Descriptive

/-! ## 任意内部射影层的统一连续逆像码

在 B^B 中迭代 f↦f×id，再对原 Borel 矩阵作一次逆像替换。
该算法在每个内部层号都有唯一输出，故可逐项处理内部可数码族。
-/
namespace YesMetaZFC.SetTheory.Descriptive
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Lgraph_d / lgraph_m (B J X L) in M using I :=
  ⟪Formula.satisfies_isFunctionSpace_iff(X, B, B) ∧ Formula.satisfies_isFunctionFromTo_iff(L, X, X) ∧ (∀ f
    g, Formula.satisfies_orderedPairMem_iff(f, g, L) ↔ f ∈ X ∧ lift_sat_l(B, J, f, g))⟫

@[simp] theorem lgraph_closed_l {d} (B J X L : Term d) (hB : B.freeSupport = []) (hJ : J.freeSupport = [])
    (hX : X.freeSupport = []) (hL : L.freeSupport = []) : (lgraph_m (𝒞 := 𝒞) B J X L).FreeClosed := by
  simp -implicitDefEqProofs [lgraph_m, Formula.isFunctionSpace, Definitional.Formula.FreeClosed, hB, hJ, hX, hL]

theorem lgraph_exists_l (hZF : M.Models ZF) {ω B J} (hB : Baire_d I ω B) (hJ : Npair_d I ω J) :
    ∃ X L, Lgraph_d I B J X L := by
  obtain_dep ⟨X, hX⟩ := ZF.exists_functionSpace hZF I B B
  let ρ : Env M 2 := (⟨fun _ => B, fun _ => B⟩ : Env M 1).push J
  let φ : BinarySchema 2 := { code := closedₛ lift_m (𝒞 := 𝒞) (.bound 3) (.bound 2) (.bound 1) .newest }
  have hp f g : φ.denote ρ f g ↔ Lift_d I B J f g := readₛ lift_sat_l I hZF.1 _ _ _ _ _
  obtain_dep ⟨L, hL, hl⟩ := ZF.exists_setFunctionFromTo_of_denote hZF I φ ρ (source := X) (target := X)
    (fun f hf => (lift_exists_l I hZF hB hJ ((hX f).mp hf)).imp fun g hg => (hp f g).mpr hg)
    (fun _ _ _ _ h k => lift_unique_l I hZF.1 ((hp _ _).mp h) ((hp _ _).mp k))
    (fun _ g _ h => (hX g).mpr ((hp _ _).mp h).1)
  exact ⟨X, L, hX, hL, fun f g => (hl f g).trans (and_congr_right fun _ => hp f g)⟩

theorem lift_iter_cont_l (hZF : M.Models ZF) {ω A B J X L f n g} (hB : Baire_d I ω B)
    (hA : Fseq_space_d I ω ω A) (hJ : Npair_d I ω J) (hL : Lgraph_d I B J X L)
    (hf : Cont_d I A B f) (h : Iv_d I ω X L f n g) : Cont_d I A B g := by
  obtain_dep ⟨H, hH, hg⟩ := h
  let ρ : Env M 3 := ((⟨fun _ => A, fun _ => A⟩ : Env M 1).push B).push H
  let φ : UnarySchema 3 := { code := closedₛ .forallE (.imp (Formula.orderedPairMem 𝒞 (.bound 1) .newest (.bound 2))
    (cont_m (𝒞 := 𝒞) (.bound 4) (.bound 3) .newest)) }
  have hp n : φ.denote ρ n ↔ ∀ g, M.PairMember I n g H → Cont_d I A B g := by
    simp only [φ, schema_eval, Formula.satisfies_forall_iff, Formula.satisfies_imp_iff,
      Formula.satisfies_orderedPairMem_iff I, cont_sat_l I hZF.1]; rfl
  have all : ∀ n, M.mem n ω → ∀ g, M.PairMember I n g H → Cont_d I A B g := by
    apply hB.1.induction
    · obtain_dep ⟨C, hC⟩ := ZF.separation_exists_d hZF φ ρ ω
      exact ⟨C, fun n => (hC n).trans (and_congr_right fun _ => hp n)⟩
    · intro z hz g hg
      exact hH.1.1.2 z f g (hH.2.1 z hz) hg ▸ hf
    · intro n hn ih m hm g hg
      obtain_dep ⟨f', _, hf'⟩ := hH.1.2.2 n hn
      exact lift_cont_l I hZF hB hA hJ (ih f' hf') ((hL.2.2 f' g).mp (hH.2.2 n m f' g hm hf' hg)).2
  exact all n (hH.1.input_mem_of_pairMember hg) g hg

theorem pval_pull_l (hZF : M.Models ZF) {ω A B J X L} (hB : Baire_d I ω B)
    (hA : Fseq_space_d I ω ω A) (hJ : Npair_d I ω J) (hL : Lgraph_d I B J X L) :
    ∀ n, M.mem n ω → ∀ f g C D K V, Cont_d I A B f → Iv_d I ω X L f n g →
      Ip_d I B g C D → Pval_d I ω B J n C K → Pval_d I ω B J n D V → Ip_d I B f K V := by
  let ρ : Env M 6 := (((((⟨fun _ => ω, fun _ => ω⟩ : Env M 1).push A).push B).push J).push X).push L
  let φ : UnarySchema 6 := { code := closedₛ .forallE (.forallE (.forallE (.forallE (.forallE (.forallE (.imp
    (cont_m (𝒞 := 𝒞) (.bound 11) (.bound 10) (.bound 5)) (.imp
    (iv_m (𝒞 := 𝒞) (.bound 12) (.bound 8) (.bound 7) (.bound 5) (.bound 6) (.bound 4)) (.imp
    (ip_m (𝒞 := 𝒞) (.bound 10) (.bound 4) (.bound 3) (.bound 2)) (.imp
    (pval_m (𝒞 := 𝒞) (.bound 12) (.bound 10) (.bound 9) (.bound 6) (.bound 3) (.bound 1)) (.imp
    (pval_m (𝒞 := 𝒞) (.bound 12) (.bound 10) (.bound 9) (.bound 6) (.bound 2) .newest)
    (ip_m (𝒞 := 𝒞) (.bound 10) (.bound 5) (.bound 1) .newest))))))))))) }
  have hp n : φ.denote ρ n ↔ ∀ f g C D K V, Cont_d I A B f → Iv_d I ω X L f n g →
      Ip_d I B g C D → Pval_d I ω B J n C K → Pval_d I ω B J n D V → Ip_d I B f K V := by
    simp only [φ, schema_eval, Formula.satisfies_forall_iff, Formula.satisfies_imp_iff,
      cont_sat_l I hZF.1, iv_sat_l I hZF.1, ip_sat_l I, pval_sat_l I hZF.1]; rfl
  apply hB.1.induction
  · obtain_dep ⟨T, hT⟩ := ZF.separation_exists_d hZF φ ρ ω
    exact ⟨T, fun n => (hT n).trans (and_congr_right fun _ => hp n)⟩
  · intro z hz f g C D K V hf hg hip hK hV
    have e := (iv_zero_l I hZF hB.1 hL.2.1 ((hL.1 f).mpr hf.1) hz).mp hg
    subst g
    obtain_dep ⟨H, hH, hk⟩ := hK
    obtain_dep ⟨G, hG, hv⟩ := hV
    exact hH.fn.2 z C K (hH.zero z hz) hk ▸ hG.fn.2 z D V (hG.zero z hz) hv ▸ hip
  · intro n hn ih m hm f g C D K V hf hg hip hK hV
    obtain_dep ⟨f', _, hf'⟩ := hL.2.1.2.2 f ((hL.1 f).mpr hf.1)
    have hl := ((hL.2.2 f f').mp hf').2
    have hg' := (iv_shift_l I hZF hB.1 hL.2.1 hn hm hf').mp hg
    obtain_dep ⟨K', hk, hK⟩ := (pval_succ_l I hZF hB.1 hn hm).mp hK
    obtain_dep ⟨V', hv, hV⟩ := (pval_succ_l I hZF hB.1 hn hm).mp hV
    exact lift_step_l I hZF hB hJ hf.1 hl
      (ih f' g C D K' V' (lift_cont_l I hZF hB hA hJ hf hl) hg' hip hk hv) hK hV

set_predicate Ppull_d / ppull_m (ω A E X L f n c e) in M using I :=
  ⟪∃ g, Iv_d(ω, X, L, f, n, g) ∧ Bpull_d(ω, A, E, g, c, e)⟫

theorem ppull_unique_l (hZF : M.Models ZF) {ω A E X L f n c d e} (hω : M.IsOmega ω)
    (hL : M.IsSetFunction I L) (h : Ppull_d I ω A E X L f n c d) (k : Ppull_d I ω A E X L f n c e) : d = e := by
  obtain_dep ⟨g, hg, hd⟩ := h
  obtain_dep ⟨g', hg', he⟩ := k
  exact bpull_unique_l I hZF.1 hd (iv_unique_l I hZF hω hL hg' hg ▸ he)

theorem ppull_exists_l (hZF : M.Models ZF) {ω A B J E X L f n c} (hB : Baire_d I ω B)
    (hA : Fseq_space_d I ω ω A) (he : M.IsSetInjectionFromTo I E A ω) (hL : Lgraph_d I B J X L)
    (hf : M.IsSetFunctionFromTo I f B B) (hn : M.mem n ω) (hc : Bcode_d I ω A A c) :
    ∃ d, Ppull_d I ω A E X L f n c d ∧ Bcode_d I ω A A d := by
  obtain_dep ⟨g, hg⟩ := iv_exists_l I hZF hB.1 hL.2.1 ((hL.1 f).mpr hf) hn
  obtain_dep ⟨d, hd, hd'⟩ := bpull_exists_l I hZF hB.1 hA he hc
  exact ⟨d, ⟨g, hg, hd⟩, hd'⟩

theorem ppull_value_l (hZF : M.Models ZF) {ω A B J E X L f n c d C D K V} (hB : Baire_d I ω B)
    (hA : Fseq_space_d I ω ω A) (hJ : Npair_d I ω J) (he : M.IsSetInjectionFromTo I E A ω)
    (hL : Lgraph_d I B J X L) (hf : Cont_d I A B f) (hn : M.mem n ω) (hc : Bcode_d I ω A A c)
    (h : Ppull_d I ω A E X L f n c d) (hC : Bden_d I ω A A B c C) (hD : Bden_d I ω A A B d D)
    (hK : Pval_d I ω B J n C K) (hV : Pval_d I ω B J n D V) : Ip_d I B f K V := by
  obtain_dep ⟨g, hg, hd⟩ := h
  have hgc := lift_iter_cont_l I hZF hB hA hJ hL hf hg
  have hip : Ip_d I B g C D := by
    intro x
    refine (hD x).trans (and_congr_right fun hx => ⟨?_, ?_⟩)
    · intro hd'
      obtain_dep ⟨y, hy, hxy⟩ := hgc.1.2.2 x hx
      exact ⟨y, hxy, (hC y).mpr ⟨hy, (bpull_correct_l I hZF hB.1 hA he hgc hc hd x y hxy).mp hd'⟩⟩
    · rintro ⟨y, hxy, hy⟩
      exact (bpull_correct_l I hZF hB.1 hA he hgc hc hd x y hxy).mpr ((hC y).mp hy).2
  exact pval_pull_l I hZF hB hA hJ hL n hn f g C D K V hf hg hip hK hV

end YesMetaZFC.SetTheory.Descriptive

/-! ## 射影矩阵求值及可数行族的合取、析取 -/
namespace YesMetaZFC.SetTheory.Descriptive
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Pm_d / pm_m (ω A B J n c x) in M using I :=
  ⟪∃ C K, Bden_d(ω, A, A, B, c, C) ∧ pval_sat_l(ω, B, J, n, C, K) ∧ x ∈ K⟫

theorem pm_mem_l (hZF : M.Models ZF) {ω A B J n c C K x} (hω : M.IsOmega ω)
    (hc : Bden_d I ω A A B c C) (hk : Pval_d I ω B J n C K) : M.mem x K ↔ Pm_d I ω A B J n c x := by
  refine ⟨fun hx => ⟨C, K, hc, hk, hx⟩, fun ⟨D, L, hd, hl, hx⟩ => ?_⟩
  have e := hZF.1.eq_of_same_members D C (fun x => (hd x).trans (hc x).symm)
  exact pval_unique_l I hZF hω (e ▸ hl) hk ▸ hx

theorem pm_set_l (hZF : M.Models ZF) {ω A B J n c} (hω : M.IsOmega ω) (hn : M.mem n ω) :
    ∃ K, ∀ x, M.mem x K ↔ Pm_d I ω A B J n c x := by
  obtain_dep ⟨C, hc, _⟩ := bden_exists_unique_l I hZF ω A A B c
  obtain_dep ⟨K, hk, _⟩ := pval_exists_unique_l I hZF (J := J) hω hn (fun x hx => ((hc x).mp hx).1)
  exact ⟨K, fun _ => pm_mem_l I hZF hω hc hk⟩

theorem pm_subset_l {ω A B J n c x} (h : Pm_d I ω A B J n c x) : M.mem x B := by
  obtain_dep ⟨_, K, _, hv, hx⟩ := h
  obtain_dep ⟨H, hH, hn⟩ := hv
  exact hH.bound n K hn x hx

theorem pm_zero_l (hZF : M.Models ZF) {ω A B J z c x} (hω : M.IsOmega ω) (hz : ∀ v, ¬ M.mem v z) :
    Pm_d I ω A B J z c x ↔ M.mem x B ∧ Bsat_d I ω A A c x := by
  obtain_dep ⟨C, hc, _⟩ := bden_exists_unique_l I hZF ω A A B c
  have hv := (pval_zero_l I hZF (J := J) hω hz (fun x hx => ((hc x).mp hx).1)).mpr rfl
  exact (pm_mem_l I hZF hω hc hv).symm.trans (hc x)

theorem pm_succ_l (hZF : M.Models ZF) {ω A B J n m c x} (hω : M.IsOmega ω)
    (hn : M.mem n ω) (hm : M.SuccessorOf m n) : Pm_d I ω A B J m c x ↔ M.mem x B ∧ ∃ y z,
      M.mem y B ∧ M.mem z B ∧ Rp_d I J x y z ∧ ¬ Pm_d I ω A B J n c z := by
  obtain_dep ⟨C, hc, _⟩ := bden_exists_unique_l I hZF ω A A B c
  obtain_dep ⟨K, hk, _⟩ := pval_exists_unique_l I hZF (J := J) hω hn (fun x hx => ((hc x).mp hx).1)
  obtain_dep ⟨D, hd⟩ := cm_exists_l (ZF.modelsKP hZF) B K
  obtain_dep ⟨L, hl⟩ := pr_exists_l I hZF B J D
  have hv := (pval_succ_l I hZF hω hn hm).mpr ⟨K, hk, D, hd, hl⟩
  refine (pm_mem_l I hZF hω hc hv).symm.trans ((hl x).trans (and_congr_right fun _ =>
    exists_congr fun y => exists_congr fun z => and_congr_right fun _ => and_congr_right fun hz => and_congr_right fun _ => ?_))
  exact (hd z).trans ⟨fun h => (not_congr (pm_mem_l I hZF hω hc hk)).mp h.2,
    fun h => ⟨hz, (not_congr (pm_mem_l I hZF hω hc hk)).mpr h⟩⟩

variable (hE : Extensional M) (b : Bool) in
set_predicate Aw_d / aw_m (ω A B J n H w) in M using I, hE :=
  ⟪if b then
    (∃ i c x, Formula.satisfies_orderedPairMem_iff(i, c, H) ∧ Row_d(J, i, w, x) ∧ Pm_d(ω, A, B, J, n, c, x))
  else
    (∀ i c x, Formula.satisfies_orderedPairMem_iff(i, c, H) → Row_d(J, i, w, x) → Pm_d(ω, A, B, J, n, c, x))⟫

@[simp] theorem aw_closed_l (b : Bool) {d} (ω A B J n H w : Term d)
    (hω : ω.freeSupport = []) (hA : A.freeSupport = []) (hB : B.freeSupport = []) (hJ : J.freeSupport = [])
    (hn : n.freeSupport = []) (hH : H.freeSupport = []) (hw : w.freeSupport = []) : (aw_m (𝒞 := 𝒞) b ω A B J n H w).FreeClosed := by
  cases b <;> simp -implicitDefEqProofs [aw_m, Definitional.Formula.FreeClosed, hω, hA, hB, hJ, hn, hH, hw]
variable (hE : Extensional M) (b : Bool) in
set_predicate Aj_d / aj_m (ω A B J n H K) in M using I, hE :=
  ⟪∀ w, w ∈ K ↔ w ∈ B ∧ aw_sat_l[b] (ω, A, B, J, n, H, w)⟫

end YesMetaZFC.SetTheory.Descriptive

/-! ## 可数并交与交替实数量词交换

每次“补后投影”交换合取与析取。唯一的选择步骤是把逐行存在的实数见证
收集为实际实数列，假设精确限制为内部 AC_ω(B)。
-/
namespace YesMetaZFC.SetTheory.Descriptive
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

theorem aw_step_l (hZF : M.Models ZF) {ω A B J n m H w} (hB : Baire_d I ω B)
    (hJ : Npair_d I ω J) (hcc : Fcc_d I B H) (hH : Bfam_d I ω A A H)
    (hn : M.mem n ω) (hm : M.SuccessorOf m n) (hw : M.mem w B) (b : Bool) :
    Aw_d I (!b) ω A B J m H w ↔ ∃ Y p, M.mem Y B ∧ M.mem p B ∧ Rp_d I J w Y p ∧ ¬ Aw_d I b ω A B J n H p := by
  classical
  cases b
  · change (∃ i c x, M.PairMember I i c H ∧ Row_d I J i w x ∧ Pm_d I ω A B J m c x) ↔ _
    constructor
    · rintro ⟨i, c, x, hic, hr, hx⟩
      obtain_dep ⟨hxB, y, z, hy, hz, hxy, hnz⟩ := (pm_succ_l I hZF hB.1 hn hm).mp hx
      obtain_dep ⟨Y, hY, rows⟩ := row_surj_l I hZF hB hJ hy
      obtain_dep ⟨p, hp, hwp⟩ := rp_exists_l I hZF hJ ((hB.2 w).mp hw) ((hB.2 Y).mp hY)
      exact_pack ⟨Y, p, hY, (hB.2 p).mpr hp, hwp, fun h => hnz (h i c z hic
        (row_pair_l I hJ hr (rows i (hH.2 i c hic).1) hwp hxy))⟩
    · rintro ⟨Y, p, hY, _, hwp, hp⟩
      have bad : ∃ i c z, M.PairMember I i c H ∧ Row_d I J i p z ∧ ¬ Pm_d I ω A B J n c z := by
        apply Classical.byContradiction
        intro h
        exact hp (fun i c z hic hr => Classical.byContradiction (fun hz => h ⟨i, c, z, hic, hr, hz⟩))
      obtain_dep ⟨i, c, z, hic, hr, hz⟩ := bad
      obtain_dep ⟨x, hx, hix⟩ := row_exists_l I hZF hJ (hH.2 i c hic).1 ((hB.2 w).mp hw)
      obtain_dep ⟨y, hy, hiy⟩ := row_exists_l I hZF hJ (hH.2 i c hic).1 ((hB.2 Y).mp hY)
      obtain_dep ⟨z', hz', hxy⟩ := rp_exists_l I hZF hJ hx hy
      have e := row_unique_l I hZF.1 hr (row_pair_l I hJ hix hiy hwp hxy)
      exact_pack ⟨i, c, x, hic, hix, (pm_succ_l I hZF hB.1 hn hm).mpr
        ⟨(hB.2 x).mpr hx, y, z', (hB.2 y).mpr hy, (hB.2 z').mpr hz', hxy, e ▸ hz⟩⟩
  · change (∀ i c x, M.PairMember I i c H → Row_d I J i w x → Pm_d I ω A B J m c x) ↔ _
    constructor
    · intro hall
      obtain_dep ⟨D, hDω, hD⟩ := family_domain_l I hZF (fun i c hc => (hH.2 i c hc).1)
      let ρ : Env M 7 := ((((((⟨fun _ => ω, fun _ => ω⟩ : Env M 1).push A).push B).push J).push n).push H).push w
      let φ : BinarySchema 7 := { code := closedₛ .existsE (.existsE (.existsE (.conj
        (Formula.orderedPairMem 𝒞 (.bound 4) (.bound 2) (.bound 6)) (.conj
        (row_m (𝒞 := 𝒞) (.bound 8) (.bound 4) (.bound 5) (.bound 1)) (.conj
        (.mem .newest (.bound 9)) (.conj (rp_m (𝒞 := 𝒞) (.bound 8) (.bound 1) (.bound 3) .newest)
        (.neg (pm_m (𝒞 := 𝒞) (.bound 11) (.bound 10) (.bound 9) (.bound 8) (.bound 7) (.bound 2) .newest)))))))) }
      have hp i y : φ.denote ρ i y ↔ ∃ c x z, M.PairMember I i c H ∧ Row_d I J i w x ∧
          M.mem z B ∧ Rp_d I J x y z ∧ ¬ Pm_d I ω A B J n c z := by
        simp only [φ, schema_eval, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
          Formula.satisfies_orderedPairMem_iff I, row_sat_l I, Formula.satisfies_mem_iff,
          rp_sat_l I, Formula.satisfies_neg_iff, pm_sat_l I hZF.1]; rfl
      obtain_dep ⟨G, hg, eg⟩ := cc_schema_l I hZF (hcc D hD) φ ρ (by
        intro i hi
        obtain_dep ⟨c, hic⟩ := (hD i).mp hi
        obtain_dep ⟨x, _, hr⟩ := row_exists_l I hZF hJ (hDω i hi) ((hB.2 w).mp hw)
        obtain_dep ⟨_, y, z, hy, hz, hxy, hnz⟩ := (pm_succ_l I hZF hB.1 hn hm).mp (hall i c x hic hr)
        exact ⟨y, hy, (hp i y).mpr ⟨c, x, z, hic, hr, hz, hxy, hnz⟩⟩)
      obtain_dep ⟨Y, hY, rows⟩ := array_encode_l I hZF hB hJ hDω hg
      obtain_dep ⟨p, hpB, hwp⟩ := rp_exists_l I hZF hJ ((hB.2 w).mp hw) ((hB.2 Y).mp hY)
      refine_pack ⟨Y, p, hY, (hB.2 p).mpr hpB, hwp, fun ⟨i, c, z, hic, hr, hz⟩ => ?_⟩
      obtain_dep ⟨y, _, hiy⟩ := hg.2.2 i ((hD i).mpr ⟨c, hic⟩)
      obtain_dep ⟨c', x, z', hic', hix, _, hxy, hnz⟩ := (hp i y).mp (eg i y hiy)
      have ec := hH.1.2 i c c' hic hic'
      have ez := row_unique_l I hZF.1 hr (row_pair_l I hJ hix (rows i y hiy) hwp hxy)
      exact hnz (ec ▸ ez ▸ hz)
    · rintro ⟨Y, p, hY, _, hwp, hp⟩ i c x hic hix
      have hi := (hH.2 i c hic).1
      have hx := row_mem_l I hZF hB hJ hi hw hix
      obtain_dep ⟨y, hy, hiy⟩ := row_exists_l I hZF hJ hi ((hB.2 Y).mp hY)
      obtain_dep ⟨z, hz, hxy⟩ := rp_exists_l I hZF hJ ((hB.2 x).mp hx) hy
      exact (pm_succ_l I hZF hB.1 hn hm).mpr ⟨hx, y, z, (hB.2 y).mpr hy, (hB.2 z).mpr hz, hxy,
        fun hnz => hp ⟨i, c, z, hic, row_pair_l I hJ hix hiy hwp hxy, hnz⟩⟩

theorem aj_step_l (hZF : M.Models ZF) {ω A B J n m H K L} (hB : Baire_d I ω B)
    (hJ : Npair_d I ω J) (hcc : Fcc_d I B H) (hH : Bfam_d I ω A A H)
    (hn : M.mem n ω) (hm : M.SuccessorOf m n) {b : Bool}
    (hk : Aj_d I b ω A B J n H K) (hl : Pstep_d I B J K L) : Aj_d I (!b) ω A B J m H L := by
  obtain_dep ⟨C, hc, hl⟩ := hl
  intro w
  refine (hl w).trans (and_congr_right fun hw => Iff.trans ?_ (aw_step_l I hZF hB hJ hcc hH hn hm hw b).symm)
  apply exists_congr; intro Y
  apply exists_congr; intro p
  exact and_congr_right fun _ => and_congr_right fun hp => and_congr_right fun _ =>
    (hc p).trans ⟨fun h ha => h.2 ((hk p).mpr ⟨hp, ha⟩), fun h => ⟨hp, fun hm => h ((hk p).mp hm).2⟩⟩

end YesMetaZFC.SetTheory.Descriptive

/-! ## 可数实数行族的 Borel 初始矩阵 -/
namespace YesMetaZFC.SetTheory.Descriptive
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

theorem array_base_l (hZF : M.Models ZF) {ω A B J H z} (hB : Baire_d I ω B)
    (hA : Fseq_space_d I ω ω A) (ha : M.CardinalLessOrEqual I A ω) (hJ : Npair_d I ω J)
    (hH : Bfam_d I ω A A H) (hz : ∀ x, ¬ M.mem x z) (b : Bool) :
    ∃ c, Bcode_d I ω A A c ∧ ∀ w, M.mem w B → (Bsat_d I ω A A c w ↔ Aw_d I b ω A B J z H w) := by
  obtain_dep ⟨E, he⟩ := ha
  obtain_dep ⟨D, _, hD⟩ := family_domain_l I hZF (fun i c hc => (hH.2 i c hc).1)
  let ρ : Env M 6 := (((((⟨fun _ => ω, fun _ => ω⟩ : Env M 1).push A).push B).push J).push H).push E
  let φ : BinarySchema 6 := { code := closedₛ .existsE (.existsE (.conj
    (Formula.orderedPairMem 𝒞 (.bound 3) (.bound 1) (.bound 5)) (.conj
    (rmap_m (𝒞 := 𝒞) (.bound 7) (.bound 6) (.bound 3) .newest)
    (bpull_m (𝒞 := 𝒞) (.bound 9) (.bound 8) (.bound 4) .newest (.bound 1) (.bound 2))))) }
  have hp i d : φ.denote ρ i d ↔ ∃ c f, M.PairMember I i c H ∧ Rmap_d I B J i f ∧ Bpull_d I ω A E f c d := by
    simp only [φ, schema_eval, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
      Formula.satisfies_orderedPairMem_iff I, rmap_sat_l I hZF.1, bpull_sat_l I hZF.1]; rfl
  have total i (hi : M.mem i D) : ∃ d, φ.denote ρ i d := by
    obtain_dep ⟨c, hc⟩ := (hD i).mp hi
    obtain_dep ⟨f, hf, _⟩ := rmap_exists_l I hZF hB hA hJ (hH.2 i c hc).1
    obtain_dep ⟨d, hd, _⟩ := bpull_exists_l I hZF (f := f) hB.1 hA he (hH.2 i c hc).2
    exact ⟨d, (hp i d).mpr ⟨c, f, hc, hf, hd⟩⟩
  have unique i (_ : M.mem i D) d e (hd : φ.denote ρ i d) (he' : φ.denote ρ i e) : d = e := by
    obtain_dep ⟨c, f, hc, hf, hd⟩ := (hp i d).mp hd
    obtain_dep ⟨c', f', hc', hf', he'⟩ := (hp i e).mp he'
    exact bpull_unique_l I hZF.1 hd (hH.1.2 i c' c hc' hc ▸ rmap_unique_l I hZF.1 hf' hf ▸ he')
  obtain_dep ⟨C, hC⟩ := ZF.exists_functionalImageOn hZF φ ρ D total unique
  obtain_dep ⟨G, hg, eg⟩ := ZF.exists_setFunctionFromTo_of_denote hZF I φ ρ total unique
    (fun i d hi hd => (hC d).mpr ⟨i, hi, hd⟩)
  have data i d (hd : M.PairMember I i d G) : ∃ c f, M.PairMember I i c H ∧
      Rmap_d I B J i f ∧ Bpull_d I ω A E f c d := (hp i d).mp ((eg i d).mp hd).2
  have fam : Bfam_d I ω A A G := by
    refine ⟨hg.1, fun i d hd => ?_⟩
    obtain_dep ⟨c, f, hc, _, hcd⟩ := data i d hd
    obtain_dep ⟨e, he', hec⟩ := bpull_exists_l I hZF (f := f) hB.1 hA he (hH.2 i c hc).2
    exact ⟨(hH.2 i c hc).1, bpull_unique_l I hZF.1 he' hcd ▸ hec⟩
  have value i c d w x (hc : M.PairMember I i c H) (hd : M.PairMember I i d G)
      (hw : M.mem w B) (hr : Row_d I J i w x) : Bsat_d I ω A A d w ↔ Pm_d I ω A B J z c x := by
    obtain_dep ⟨c', f, hc', hf, hcd⟩ := data i d hd
    have ec := hH.1.2 i c' c hc' hc
    subst c'
    obtain_dep ⟨f', hf', hfC⟩ := rmap_exists_l I hZF hB hA hJ (hH.2 i c hc).1
    have e := rmap_unique_l I hZF.1 hf' hf
    subst f'
    have hx := row_mem_l I hZF hB hJ (hH.2 i c hc).1 hw hr
    exact (bpull_correct_l I hZF hB.1 hA he hfC (hH.2 i c hc).2 hcd w x ((hf.2 w x).mpr ⟨hw, hr⟩)).trans
      ((pm_zero_l I hZF hB.1 hz).trans ⟨And.right, fun h => ⟨hx, h⟩⟩).symm
  cases b
  · obtain_dep ⟨c, hc, cv⟩ := bcode_countable_inter_l I hZF hB.1 hA fam
    refine ⟨c, hc, fun w hw => (cv w).trans ⟨?_, ?_⟩⟩
    · intro hall i d x hid hr
      obtain_dep ⟨e, _, he'⟩ := hg.2.2 i ((hD i).mpr ⟨d, hid⟩)
      exact (value i d e w x hid he' hw hr).mp (hall i e he')
    · intro hall i d hid
      obtain_dep ⟨c, f, hic, hf, _⟩ := data i d hid
      obtain_dep ⟨x, _, hfx⟩ := hf.1.2.2 w hw
      have hr := ((hf.2 w x).mp hfx).2
      exact (value i c d w x hic hid hw hr).mpr (hall i c x hic hr)
  · obtain_dep ⟨c, hc, cv⟩ := bcode_union_l I hZF hB.1 hA fam
    refine ⟨c, hc, fun w hw => (cv w).trans ⟨?_, ?_⟩⟩
    · rintro ⟨i, d, hid, hd⟩
      obtain_dep ⟨c, f, hic, hf, _⟩ := data i d hid
      obtain_dep ⟨x, _, hfx⟩ := hf.1.2.2 w hw
      have hr := ((hf.2 w x).mp hfx).2
      exact_pack ⟨i, c, x, hic, hr, (value i c d w x hic hid hw hr).mp hd⟩
    · rintro ⟨i, c, x, hic, hr, hx⟩
      obtain_dep ⟨d, _, hid⟩ := hg.2.2 i ((hD i).mpr ⟨c, hic⟩)
      exact ⟨i, d, hid, (value i c d w x hic hid hw hr).mpr hx⟩

end YesMetaZFC.SetTheory.Descriptive
