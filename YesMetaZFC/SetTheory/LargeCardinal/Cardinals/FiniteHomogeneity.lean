import YesMetaZFC.SetTheory.Descriptive.Tree.TreeTail
import YesMetaZFC.SetTheory.Ord.Normal
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.DiagonalMeasure
import YesMetaZFC.SetTheory.Notation.Predicate

section _merged_0_IncreasingTuple
/-! # 内部有限递增列的首尾分解

首元及重新编号的尾列直接由实际有限列构造取得。长度在模型内部恢复，
因此同时覆盖全部内部自然数；不以外部标准长度归纳替代内部有限元。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Descriptive
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)

/-- 后继长度的递增列实际拆为首元和指定长度的递增尾列。 -/
theorem increasing_cons_tail_l {ω z n m H t : M.Domain} (hω : M.IsOmega ω)
    (hz : ∀ x, ¬ M.mem x z) (hn : M.mem n ω) (hm : M.SuccessorOf m n)
    (ht : Fn0_d m H t) (hi : M.IsIncreasingOrdinalSequence I t m) :
    ∃ α s, M.mem α H ∧ Fn0_d n H s ∧ M.IsIncreasingOrdinalSequence I s n ∧
      Cons_d I z α s t ∧ ∀ i x, Rd_entry_d i x s → M.mem α x := by
  have hKP := ZF.modelsKP hZF
  have no := hω.members_areOrdinals hKP n hn
  obtain_dep ⟨m', hm', hmω⟩ := hω.1.2 n hn
  have e := Structure.SuccessorOf.eq hZF.1 hm' hm
  subst m'
  have ft := fn0_function_l hKP ht
  obtain_dep ⟨A, hA⟩ := ZF.fseq_space_exists_l I hZF hω H
  rcases cons_cases_l I hZF hω hA hz ((hA t).mpr ⟨m, hmω, ft⟩) with e | ⟨α, s, hα, hs, hc⟩
  · subst t
    obtain_dep ⟨x, _, p, _, hp⟩ := ht.2.1 n hm.predecessor_mem
    exact (hz p hp).elim
  obtain_dep ⟨l, hl, fs⟩ := (hA s).mp hs
  -- 由同一原列的定义域唯一性和后继单射性，恢复题设指定的尾长 n。
  obtain_dep ⟨k, _, hkl, fk⟩ := cons_type_l I hZF hω hz hα hl fs hc
  have e := fk.2.1.eq hZF.1 ft.2.1
  subst k
  have e := Structure.SuccessorOf.predecessor_eq hZF.1 no hm hkl
  subst l
  have tail := fn0_of_function_l hKP fs
  have next i (hin : M.mem i n) : ∃ j, M.mem j m ∧ M.SuccessorOf j i := by
    obtain_dep ⟨j, hj, _⟩ := hω.1.2 i (hω.transitive hKP n hn i hin)
    refine ⟨j, ?_, hj⟩
    exact (tree_successor_le_l hZF hω hn hin hj).elim
      (fun e => e.symm ▸ hm.predecessor_mem) (fun hjn => (hm j).mpr (Or.inl hjn))
  have lift i j x (hji : M.SuccessorOf j i) (hx : Rd_entry_d i x s) : Rd_entry_d j x t :=
    (hc.2 j x).mpr (Or.inr ⟨i, hx, hji⟩)
  have inc : M.IsIncreasingOrdinalSequence I s n := by
    refine ⟨⟨⟨no, fs.1, fs.2.1⟩, ?_⟩, ?_⟩
    · intro i hin x hx
      obtain_dep ⟨j, hj, hji⟩ := next i hin
      exact hi.1.2 j hj x (lift i j x hji hx)
    · intro i hin j hjn hij x y hix hjy
      obtain_dep ⟨k, hk, hki⟩ := next i hin
      obtain_dep ⟨l, hl, hlj⟩ := next j hjn
      have hkl : M.mem k l :=
        (tree_successor_le_l hZF hω (hω.transitive hKP n hn j hjn) hij hki).elim
          (fun e => e.symm ▸ hlj.predecessor_mem) (fun hkj => (hlj k).mpr (Or.inl hkj))
      exact hi.2 k hk l hl hkl x y (lift i k x hki hix) (lift j l y hlj hjy)
  refine_pack ⟨α, s, hα, tail, inc, hc, fun i x hx => ?_⟩
  obtain_dep ⟨j, hj, hji⟩ := next i (tail.bound_l hx).1
  have jω := hω.transitive hKP m hmω j hj
  have hzj := Structure.IsOrdinal.empty_mem_of_nonempty hKP
    (hω.members_areOrdinals hKP j jω) ⟨i, hji.predecessor_mem⟩ hz
  have hzm := (hω.members_areOrdinals hKP m hmω).transitive j hj z hzj
  exact hi.2 z hzm j hj hzj α x ((hc.2 z α).mpr (Or.inl ⟨rfl, rfl⟩)) (lift i j x hji hx)

/-- 在递增尾列前插入严格较小的序数，实际得到后继长度的递增列。 -/
theorem increasing_cons_exists_l {ω z n H α s : M.Domain} (hω : M.IsOmega ω)
    (hz : ∀ x, ¬ M.mem x z) (hn : M.mem n ω) (hα : M.mem α H) (hαo : M.IsOrdinal α)
    (hs : Fn0_d n H s) (hi : M.IsIncreasingOrdinalSequence I s n)
    (above : ∀ i x, Rd_entry_d i x s → M.mem α x) :
    ∃ m t, M.mem m ω ∧ M.SuccessorOf m n ∧ Fn0_d m H t ∧
      M.IsIncreasingOrdinalSequence I t m ∧ Cons_d I z α s t := by
  have hKP := ZF.modelsKP hZF
  obtain_dep ⟨m, t, hm, hmn, ft, hc⟩ := cons_exists_l I hZF hω hz hα hn (fn0_function_l hKP hs)
  refine_pack ⟨m, t, hm, hmn, fn0_of_function_l hKP ft, ?_, hc⟩
  refine ⟨⟨⟨hω.members_areOrdinals hKP m hm, ft.1, ft.2.1⟩, ?_⟩, ?_⟩
  · intro j _ x hx
    rcases (hc.2 j x).mp hx with ⟨_, rfl⟩ | ⟨i, hi', _⟩
    · exact hαo
    · exact hi.1.2 i (hs.bound_l hi').1 x hi'
  · intro j _ k _ hjk x y hjx hky
    rcases (hc.2 j x).mp hjx with ⟨rfl, rfl⟩ | ⟨i, hix, hji⟩
    · rcases (hc.2 k y).mp hky with ⟨rfl, _⟩ | ⟨l, hly, _⟩
      · exact (hz _ hjk).elim
      · exact above l y hly
    · rcases (hc.2 k y).mp hky with ⟨rfl, _⟩ | ⟨l, hly, hkl⟩
      · exact (hz j hjk).elim
      · have hil : M.mem i l := by
          rcases (hkl j).mp hjk with hjl | eq
          · exact (hi.1.1.1.mem (hs.bound_l hly).1).transitive j hjl i hji.predecessor_mem
          · exact hZF.1.eq_of_same_members j l eq ▸ hji.predecessor_mem
        exact hi.2 i (hs.bound_l hix).1 l (hs.bound_l hly).1 hil x y hix hly

end YesMetaZFC.SetTheory.LargeCardinal
end _merged_0_IncreasingTuple

section _merged_1_FiniteHomogeneity
/-! # 全着色表的规范齐化后继

固定全部内部有限列 S 及其幂集 P。旧表 F:P→U 已指定每个截面采用的
大集，所以逐行对角融合不再需要选择齐性集。所有中间集合均由唯一的
分离方程决定，后继表因此是在 ZF 内部实际构造的唯一函数图。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project Internal InnerModel Descriptive
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate_rule mh_fn := fn0_sat_l
set_predicate_rule mh_increasing := Formula.satisfies_isIncreasingOrdinalSequence_iff
set_predicate_rule mh_entry := rd_entry0_sat_l
set_predicate_rule mh_cons := cons_sat_l
set_predicate_rule mh_all := ed_all_sat_l

set_predicate Mh_positive_d / mh_positive_m (n H R) in M using I :=
  ⟪∀ s, mh_fn(n, H, s) → mh_increasing(s, n) → s ∈ R⟫

set_predicate Mh_hom_d / mh_hom_m (n H R) in M using I :=
  ⟪Mh_positive_d(n, H, R) ∨ (∀ s, mh_fn(n, H, s) → mh_increasing(s, n) → s ∉ R)⟫

/-- 一张表同时处理 P 中全部实际着色；长度 n 是模型内的集合。 -/
set_predicate Mh_table_d / mh_table_m (n P U F) in M using I :=
  ⟪mh_fn(P, U, F) ∧ ∀ R H, mh_entry(R, H, F) → Mh_hom_d(n, H, R)⟫

/-- 固定首项后的实际截面；只保留 S 中的尾列。 -/
set_predicate Mh_slice_d / mh_slice_m (S z a R B) in M using I :=
  ⟪∀ s, s ∈ B ↔ s ∈ S ∧ ∃ t, mh_cons(z, a, s, t) ∧ t ∈ R⟫

theorem mh_slice_exists_l (hZF : M.Models ZF) (S z a R : M.Domain) :
    ∃ B, Mh_slice_d I S z a R B := by
  let φ : UnarySchema 3 := { code := closedₛ .existsE (.conj
    (cons_m (𝒞 := 𝒞) (.bound 4) (.bound 3) (.bound 1) .newest) (.mem .newest (.bound 2))) }
  obtain_dep ⟨B, hB⟩ := ZF.separation_exists_d hZF φ
    ⟨Fin.cases R (Fin.cases a (fun _ => z)), fun _ => S⟩ S
  refine ⟨B, fun s => (hB s).trans (and_congr_right fun _ => ?_)⟩
  simp only [schema_read, φ, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
    cons_sat_l I hZF.1, Formula.satisfies_mem_iff]
  rfl

theorem Mh_slice_d.unique_l (hE : Extensional M) {S z a R B C : M.Domain}
    (h : Mh_slice_d I S z a R B) (k : Mh_slice_d I S z a R C) : B = C :=
  hE.eq_of_same_members B C (fun s => (h s).trans (k s).symm)

set_predicate Mh_rows_d / mh_rows_m (κ U S z F R L) in M using I :=
  ⟪mh_fn(κ, U, L) ∧ ∀ a H, mh_entry(a, H, L) → ∃ B, Mh_slice_d(S, z, a, R, B) ∧ mh_entry(B, H, F)⟫

/-- 对每个截面直接读取旧表，得到唯一的 κ 列大集；不作任何选择。 -/
theorem mh_rows_exists_l (hZF : M.Models ZF) {κ U S P F : M.Domain}
    (hP : M.IsPowerSetOf P S) (hF : Fn0_d P U F) (z R : M.Domain) :
    ∃ L, Mh_rows_d I κ U S z F R L := by
  let K := kp_pair_l (ZF.modelsKP hZF)
  let φ : BinarySchema 4 := { code := closedₛ .existsE (.conj
    (mh_slice_m (𝒞 := 𝒞) (.bound 6) (.bound 5) (.bound 2) (.bound 4) .newest)
    (rd_entry0_m .newest (.bound 1) (.bound 3))) }
  let ρ : Env M 4 := ⟨Fin.cases F (Fin.cases R (Fin.cases z (fun _ => S))), fun _ => κ⟩
  have sat a H : φ.denote ρ a H ↔ ∃ B, Mh_slice_d I S z a R B ∧ Rd_entry_d B H F := by
    simp only [φ, schema_eval, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
      mh_slice_sat_l I hZF.1, rd_entry0_sat_l hZF.1]
    rfl
  obtain_dep ⟨L, hL, read⟩ := ZF.exists_setFunctionFromTo_of_denote hZF K φ ρ (source := κ) (target := U)
    (fun a _ => by
      obtain_dep ⟨B, hB⟩ := mh_slice_exists_l I hZF S z a R
      obtain_dep ⟨H, _, hBH⟩ := hF.2.1 B ((hP B).mpr (fun s hs => ((hB s).mp hs).1))
      exact ⟨H, (sat a H).mpr ⟨B, hB, hBH⟩⟩)
    (fun a _ H J hH hJ => by
      obtain_dep ⟨B, hB, hBH⟩ := (sat a H).mp hH
      obtain_dep ⟨C, hC, hCJ⟩ := (sat a J).mp hJ
      have eq := hC.unique_l I hZF.1 hB
      exact hF.2.2 B (hF.bound_l hBH).1 H (hF.bound_l hBH).2 J (hF.bound_l hCJ).2 hBH (eq ▸ hCJ))
    (fun a H _ hH => ((sat a H).mp hH).elim fun _ hh => (hF.bound_l hh.2).2)
  exact ⟨L, fn0_of_function_l (ZF.modelsKP hZF) hL,
    fun a H h => (sat a H).mp ((read a H).mp h).2⟩

theorem Mh_rows_d.unique_l (hE : Extensional M) {κ U S P z F R L K : M.Domain}
    (hF : Fn0_d P U F) (h : Mh_rows_d I κ U S z F R L)
    (k : Mh_rows_d I κ U S z F R K) : L = K := by
  apply h.1.ext_l hE k.1
  intro a ha
  obtain_dep ⟨H, hHU, haH⟩ := h.1.2.1 a ha
  obtain_dep ⟨J, hJU, haJ⟩ := k.1.2.1 a ha
  obtain_dep ⟨B, hb, hBH⟩ := h.2 a H haH
  obtain_dep ⟨C, hc, hCJ⟩ := k.2 a J haJ
  have eq := hc.unique_l I hE hb
  have hj := hF.2.2 B (hF.bound_l hBH).1 J hJU H hHU (eq ▸ hCJ) hBH
  exact ⟨H, haH, hj ▸ haJ⟩

set_predicate Mh_diagonal_d / mh_diagonal_m (κ U L D) in M :=
  ⟪∀ x, x ∈ D ↔ x ∈ κ ∧ mh_all(x, U, L, x)⟫

/-- 正色行由旧表指定的大集及其真实截面定义，颜色本身也不作选择。 -/
set_predicate Mh_colors_d / mh_colors_m (κ S z n R L Z) in M using I :=
  ⟪∀ a, a ∈ Z ↔ a ∈ κ ∧ ∃ H B, mh_entry(a, H, L) ∧ Mh_slice_d(S, z, a, R, B) ∧ Mh_positive_d(n, H, B)⟫

set_predicate Mh_pick_d / mh_pick_m (U D Z H) in M :=
  ⟪∀ x, x ∈ H ↔ x ∈ D ∧ ((Z ∈ U ∧ x ∈ Z) ∨ (Z ∉ U ∧ x ∉ Z))⟫

set_predicate Mh_fuse_d / mh_fuse_m (κ U S z n F R H) in M using I :=
  ⟪∃ L D Z, Mh_rows_d(κ, U, S, z, F, R, L) ∧ Mh_diagonal_d(κ, U, L, D) ∧
    Mh_colors_d(κ, S, z, n, R, L, Z) ∧ Mh_pick_d(U, D, Z, H)⟫

set_predicate Mh_next_d / mh_next_m (κ U S P z n F G) in M using I :=
  ⟪mh_fn(P, U, G) ∧ ∀ R H, mh_entry(R, H, G) → Mh_fuse_d(κ, U, S, z, n, F, R, H)⟫

/-- 全部中间对象的逐点方程强制融合结果唯一。 -/
theorem Mh_fuse_d.unique_l (hE : Extensional M) {κ U S P z n F R H J : M.Domain}
    (hF : Fn0_d P U F) (h : Mh_fuse_d I κ U S z n F R H)
    (k : Mh_fuse_d I κ U S z n F R J) : H = J := by
  obtain_dep ⟨L, D, Z, hl, hd, hz, hh⟩ := h
  obtain_dep ⟨L', D', Z', kl, kd, kz, kh⟩ := k
  have eq := kl.unique_l I hE hF hl
  subst L'
  have eq : D' = D := hE.eq_of_same_members D' D (fun x => (kd x).trans (hd x).symm)
  subst D'
  have eq : Z' = Z := hE.eq_of_same_members Z' Z (fun a => (kz a).trans (hz a).symm)
  subst Z'
  exact hE.eq_of_same_members H J (fun x => (hh x).trans (kh x).symm)

theorem mh_next_unique_l (hE : Extensional M) {κ U S P z n F G K : M.Domain}
    (hF : Fn0_d P U F) (h : Mh_next_d I κ U S P z n F G)
    (k : Mh_next_d I κ U S P z n F K) : G = K := by
  apply h.1.ext_l hE k.1
  intro R hR
  obtain_dep ⟨H, _, hRH⟩ := h.1.2.1 R hR
  obtain_dep ⟨J, _, hRJ⟩ := k.1.2.1 R hR
  exact ⟨H, hRH, ((k.2 R J hRJ).unique_l I hE hF (h.2 R H hRH)) ▸ hRJ⟩

/-- 每个着色的规范融合实际存在且有测度一，旧表不必已满足齐性。 -/
theorem mh_fuse_exists_l (hZF : M.Models ZF) {κ U S P F : M.Domain}
    (hκ : M.IsOrdinal κ) (hU : FilterZF.Maximal_d (ℳ := M) κ U) (normal : Nm_normal_d κ U)
    (hP : M.IsPowerSetOf P S) (hF : Fn0_d P U F) (z n R : M.Domain) :
    ∃ H, M.mem H U ∧ Mh_fuse_d I κ U S z n F R H := by
  classical
  obtain_dep ⟨L, hl⟩ := mh_rows_exists_l I hZF (κ := κ) hP hF z R
  obtain_dep ⟨D, hDU, hd⟩ := nm_diagonal_l hZF hκ hU normal hl.1
  let φ : UnarySchema 5 := { code := closedₛ .existsE (.existsE (.conj
    (rd_entry0_m (.bound 2) (.bound 1) (.bound 3)) (.conj
      (mh_slice_m (𝒞 := 𝒞) (.bound 7) (.bound 6) (.bound 2) (.bound 4) .newest)
      (mh_positive_m (𝒞 := 𝒞) (.bound 5) (.bound 1) .newest)))) }
  obtain_dep ⟨Z, hZ⟩ := ZF.separation_exists_d hZF φ
    ⟨Fin.cases L (Fin.cases R (Fin.cases n (Fin.cases z (fun _ => S)))), fun _ => κ⟩ κ
  have hz : Mh_colors_d I κ S z n R L Z := by
    intro a
    refine (hZ a).trans (and_congr_right fun _ => ?_)
    simp only [schema_read, φ, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
      rd_entry0_sat_l hZF.1, mh_slice_sat_l I hZF.1, mh_positive_sat_l I hZF.1]
    rfl
  let ψ : UnarySchema 2 := {
    code := closedₛ .disj (.conj (.mem (.bound 1) (.bound 2)) (.mem .newest (.bound 1)))
      (.conj (.neg (.mem (.bound 1) (.bound 2))) (.neg (.mem .newest (.bound 1)))) }
  obtain_dep ⟨H, hH⟩ := ZF.separation_exists_d hZF ψ
    ⟨Fin.cases Z (fun _ => U), fun _ => κ⟩ D
  have hh : Mh_pick_d U D Z H := by
    intro x
    refine (hH x).trans (and_congr_right fun _ => ?_)
    simp only [schema_read, ψ, Formula.satisfies_disj_iff, Formula.satisfies_conj_iff,
      Formula.satisfies_mem_iff, Formula.satisfies_neg_iff]
    rfl
  refine_pack ⟨H, ?_, L, D, Z, hl, hd, hz, hh⟩
  by_cases hZU : M.mem Z U
  · apply FilterZF.inter_mem_d hU.1 hDU hZU
    intro x
    exact (hh x).trans (and_congr_right fun _ =>
      ⟨fun h => h.elim And.right (fun h => (h.1 hZU).elim), fun hx => .inl ⟨hZU, hx⟩⟩)
  · obtain_dep ⟨Q, hQ⟩ := ZF.exists_powerSet hZF κ
    obtain_dep ⟨C, hc⟩ := KP.difference_exists_d (ZF.modelsKP hZF) Z κ
    have hCU := (FilterZF.maximal_decides_d (ZF.modelsKP hZF) hQ hU
      (fun a ha => ((hz a).mp ha).1) hc).elim (fun h => (hZU h).elim) id
    apply FilterZF.inter_mem_d hU.1 hDU hCU
    intro x
    refine (hh x).trans ⟨?_, ?_⟩
    · rintro ⟨hx, h⟩
      exact ⟨hx, (hc x).mpr ⟨((hd x).mp hx).1,
        h.elim (fun h => (hZU h.1).elim) And.right⟩⟩
    · rintro ⟨hx, hc'⟩
      exact ⟨hx, .inr ⟨hZU, ((hc x).mp hc').2⟩⟩

/-- 对全部着色同时构造后继表；任意旧函数表均可输入，故内部迭代无需补定义。 -/
theorem mh_next_exists_l (hZF : M.Models ZF) {κ U S P F : M.Domain}
    (hκ : M.IsOrdinal κ) (hU : FilterZF.Maximal_d (ℳ := M) κ U) (normal : Nm_normal_d κ U)
    (hP : M.IsPowerSetOf P S) (hF : Fn0_d P U F) (z n : M.Domain) :
    ∃ G, Mh_next_d I κ U S P z n F G := by
  let K := kp_pair_l (ZF.modelsKP hZF)
  let φ : BinarySchema 6 := {
    code := closedₛ mh_fuse_m (𝒞 := 𝒞) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  let ρ : Env M 6 := ⟨Fin.cases F (Fin.cases n (Fin.cases z
    (Fin.cases S (Fin.cases U (fun _ => κ))))), fun _ => κ⟩
  have sat R H : φ.denote ρ R H ↔ Mh_fuse_d I κ U S z n F R H := readₛ mh_fuse_sat_l I hZF.1 ..
  obtain_dep ⟨G, hg, read⟩ := ZF.exists_setFunctionFromTo_of_denote hZF K φ ρ (source := P) (target := U)
    (fun R _ => by
      obtain_dep ⟨H, _, hh⟩ := mh_fuse_exists_l I hZF hκ hU normal hP hF z n R
      exact ⟨H, (sat R H).mpr hh⟩)
    (fun R _ H J hh hj => ((sat R H).mp hh).unique_l I hZF.1 hF ((sat R J).mp hj))
    (fun R H _ hh => by
      obtain_dep ⟨J, hJU, hj⟩ := mh_fuse_exists_l I hZF hκ hU normal hP hF z n R
      exact hj.unique_l I hZF.1 hF ((sat R H).mp hh) ▸ hJU)
  exact ⟨G, fn0_of_function_l (ZF.modelsKP hZF) hg, fun R H h => (sat R H).mp ((read R H).mp h).2⟩

/-- 空定义域只有空图，故任一实际表都已齐化零元着色。 -/
theorem mh_table_zero_l (hE : Extensional M) {z P U F : M.Domain}
    (hz : ∀ x, ¬ M.mem x z) (hF : Fn0_d P U F) : Mh_table_d I z P U F := by
  classical
  have empty {H s} (hs : Fn0_d z H s) : s = z := by
    apply hE.eq_of_same_members
    intro p
    refine ⟨fun hp => ?_, fun hp => (hz p hp).elim⟩
    obtain_dep ⟨i, hi, _, _, _⟩ := hs.1 p hp
    exact (hz i hi).elim
  refine ⟨hF, fun R H _ => ?_⟩
  by_cases hr : M.mem z R
  · exact .inl (fun s hs _ => (empty hs).symm ▸ hr)
  · exact .inr (fun s hs _ h => hr (empty hs ▸ h))

/-- 缩小大集保留同一颜色，供所有内部公式的同时交使用。 -/
theorem Mh_hom_d.mono_l {n H J R : M.Domain} (h : Mh_hom_d I n J R)
    (hHJ : M.MemberSubset H J) : Mh_hom_d I n H R :=
  h.imp (fun hp s hs hi => hp s (hs.mono_target_l hHJ) hi)
    (fun hn s hs hi => hn s (hs.mono_target_l hHJ) hi)

/-- 规范后继将 n 元齐化表送到 n+1 元齐化表，长度均为模型内部对象。 -/
theorem mh_next_hom_l (hZF : M.Models ZF) {ω κ U S P z n m F G : M.Domain}
    (hω : M.IsOmega ω) (hz : ∀ x, ¬ M.mem x z) (hU : FilterZF.IsFilter_d (ℳ := M) κ U)
    (hS : Fseq_space_d (kp_pair_l (ZF.modelsKP hZF)) ω κ S)
    (hn : M.mem n ω) (hm : M.SuccessorOf m n)
    (hF : Mh_table_d (kp_pair_l (ZF.modelsKP hZF)) n P U F)
    (hG : Mh_next_d (kp_pair_l (ZF.modelsKP hZF)) κ U S P z n F G) :
    Mh_table_d (kp_pair_l (ZF.modelsKP hZF)) m P U G := by
  classical
  let K := kp_pair_l (ZF.modelsKP hZF)
  refine ⟨hG.1, fun R H hRH => ?_⟩
  obtain_dep ⟨L, D, Z, hl, hd, hc, hh⟩ := hG.2 R H hRH
  have hHU := (hG.1.bound_l hRH).2
  -- 任意递增后继列的尾值均大于首项；对角交遂把整条尾列送入相应旧行。
  have reduce t (ht : Fn0_d m H t) (hi : M.IsIncreasingOrdinalSequence K t m) :
      ∃ a s A B, M.mem a H ∧ Fn0_d n A s ∧ M.IsIncreasingOrdinalSequence K s n ∧
        Cons_d K z a s t ∧ Rd_entry_d a A L ∧ Mh_slice_d K S z a R B ∧ Rd_entry_d B A F := by
    obtain_dep ⟨a, s, ha, hs, hi, cons, above⟩ := increasing_cons_tail_l hZF hω hz hn hm ht hi
    obtain_dep ⟨A, hAU, haA⟩ := hl.1.2.1 a (hU.1 H hHU a ha)
    obtain_dep ⟨B, hb, hBA⟩ := hl.2 a A haA
    refine_pack ⟨a, s, A, B, ha, hs.retarget_l ?_, hi, cons, haA, hb, hBA⟩
    intro i x hix
    have hxD := ((hh x).mp (hs.bound_l hix).2).1
    exact ((hd x).mp hxD).2 a (above i x hix) A hAU haA
  by_cases hZU : M.mem Z U
  · refine .inl (fun t ht hi => ?_)
    obtain_dep ⟨a, s, A, B, ha, hs, hi, cons, haA, hb, hBA⟩ := reduce t ht hi
    have haZ : M.mem a Z := ((hh a).mp ha).2.elim And.right (fun h => (h.1 hZU).elim)
    obtain_dep ⟨_, A', B', haA', hb', positive⟩ := (hc a).mp haZ
    have eq := hl.1.2.2 a (hl.1.bound_l haA).1 A' (hl.1.bound_l haA').2
      A (hl.1.bound_l haA).2 haA' haA
    subst A'
    have eq := hb'.unique_l K hZF.1 hb
    subst B'
    obtain_dep ⟨_, t', cons', ht'⟩ := (hb s).mp (positive s hs hi)
    exact cons_unique_l K hZF.1 cons' cons ▸ ht'
  · refine .inr (fun t ht hi htR => ?_)
    obtain_dep ⟨a, s, A, B, ha, hs, hi, cons, haA, hb, hBA⟩ := reduce t ht hi
    have haZ : ¬ M.mem a Z := ((hh a).mp ha).2.elim (fun h => (hZU h.1).elim) And.right
    rcases hF.2 B A hBA with positive | negative
    · exact haZ ((hc a).mpr ⟨hU.1 H hHU a ha, A, B, haA, hb, positive⟩)
    · apply negative s hs hi
      have hsS := (hS s).mpr ⟨n, hn, fn0_function_l (ZF.modelsKP hZF)
        (hs.mono_target_l (hU.1 A (hl.1.bound_l haA).2))⟩
      exact (hb s).mpr ⟨hsS, t, cons, htR⟩

end YesMetaZFC.SetTheory.LargeCardinal
end _merged_1_FiniteHomogeneity
