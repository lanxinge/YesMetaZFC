import YesMetaZFC.SetTheory.Card.CountablePair
import YesMetaZFC.SetTheory.Card.OrdinalImage
import YesMetaZFC.SetTheory.Card.FiniteOrdinal
import YesMetaZFC.SetTheory.Card.FiniteSequenceSyntax
import YesMetaZFC.SetTheory.Card.CantorBernstein
import YesMetaZFC.SetTheory.FunctionRetraction
import YesMetaZFC.SetTheory.InnerModel.Recursion.Composition
import YesMetaZFC.SetTheory.Card.FiniteSequenceJoin
import YesMetaZFC.SetTheory.Card.SmallEnumeration
import YesMetaZFC.Model.SetTheory.DirectedSystem.Basic
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.SourceProjection
import YesMetaZFC.SetTheory.Filter.Finite
import YesMetaZFC.SetTheory.Descriptive.Coding.Prefix
import YesMetaZFC.Tactic.DSL.SetTheory.Predicate

/-! # 可数个有限支撑的统一坐标列

先把全部坐标写成内部 ω×ω 上的部分求值图，再用最小原像编号压成可数集。
加入 ω 后应用 Cantor–Bernstein，得到不重复且覆盖全部支撑的坐标列；全程只用 ZF。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}}

set_predicate_rule jf_pair := kpair_sat_l
set_predicate_rule jf_entry := rd_entry_sat_l
set_predicate_rule jf_fn := fn0_sat_l
set_predicate_rule jf_comp := cp0_sat_l

set_predicate Ec_value_d / ec_value_m (A p x) in M :=
  ⟪∃ n i a, jf_pair(p, n, i) ∧ jf_entry(n, a, A) ∧ jf_entry(i, x, a)⟫

/-- 显式有限列族的所有坐标可数；不调用“可数个可数集之并”的选择版本。 -/
theoremₛ ec_coordinates_l (hZF : M.Models ZF) {ω L S A} (hω : M.IsOmega ω)
    (hS : Fseq_space_d (kp_pair_l (ZF.modelsKP hZF)) ω L S) (hA : Fn0_d ω S A) :
    ∃ C, M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP hZF)) C ω ∧
      ∀ x, M.mem x C ↔ ∃ n a i, Rd_entry_d n a A ∧ Rd_entry_d i x a := by
  let I := kp_pair_l (ZF.modelsKP hZF)
  obtainₛ W, hW := ⟪ω × ω⟫ using I
  obtainₛ D, hD := ⟪p ∈ W | ∃ x, Ec_value_d(A, p, x)⟫
  have af := fn0_function_l (ZF.modelsKP hZF) hA
  obtainₛ E, he, spec := ⟪p ∈ D ↦ x ∈ L | Ec_value_d(A, p, x)⟫
  case unique =>
    intro p _ x y hx hy
    obtain_dep ⟨n, i, a, hp, hna, hix⟩ := hx
    obtain_dep ⟨m, k, b, hp', hmb, hky⟩ := hy
    obtain ⟨rfl, rfl⟩ := kpair_injective_l M hp hp'
    have e := af.1.2 n b a hmb hna
    subst b
    obtain_dep ⟨_, _, ha⟩ := (hS a).mp (hA.bound_l hna).2
    balance [ha.1.2]
  case bound =>
    intro p x _ hx
    obtain_dep ⟨n, _, a, _, hna, hix⟩ := hx
    obtain_dep ⟨_, _, ha⟩ := (hS a).mp (hA.bound_l hna).2
    exact ha.output_mem_of_pairMember hix
  obtainₛ C, hC := ⟪ranₛ(E)⟫
  have ef : M.IsSetFunctionFromTo I E D C := ⟨he.1, he.2.1,
    fun p hp => (he.2.2 p hp).imp fun x hx => ⟨(hC x).mpr ⟨p, hx.2⟩, hx.2⟩⟩
  obtainₛ id, hid := ⟪idₛ(ω)⟫ using I
  obtain_dep ⟨j, hj⟩ := ZF.countable_product_l I hZF hω ⟨id, hid.1⟩ ⟨id, hid.1⟩ hW
  obtainₛ k, hk := ⟪D ↪ W⟫ using I via (fun p hp => ((hD p).mp hp).1)
  refine ⟨C, ZF.ordinal_image_bound_l I hZF (hω.isOrdinal (ZF.modelsKP hZF))
    (ZF.exists_compositionInjection hZF I hk hj) ef (fun x hx => ((hC x).mp hx).imp fun p hp =>
      ⟨he.input_mem_of_pairMember hp, hp⟩), fun x => ?_⟩
  constructor
  · intro hx
    obtain_dep ⟨p, hp⟩ := (hC x).mp hx
    obtain_dep ⟨n, i, a, _, hna, hix⟩ := ((spec p x).mp hp).2
    exact ⟨n, a, i, hna, hix⟩
  · rintro ⟨n, a, i, hna, hix⟩
    obtain_dep ⟨m, hm, ha⟩ := (hS a).mp (hA.bound_l hna).2
    obtain_dep ⟨p, hp⟩ := I.total n i
    have hv : Ec_value_d A p x := ⟨n, i, a, hp, hna, hix⟩
    have hpD := (hD p).mpr ⟨(hW p).mpr ⟨n, (hA.bound_l hna).1, i,
      by balance [hω.transitive, ZF.modelsKP, ha.input_mem_of_pairMember] , hp⟩, x, hv⟩
    exact (hC x).mpr ⟨p, (spec p x).mpr ⟨hpD, hv⟩⟩

/-- 把任意可数坐标集嵌入一条不重复的内部 ω 列，且保留全部原坐标。 -/
theoremₛ ec_cover_l (hZF) {ω L C} (hω)
    (hωL : M.MemberSubset ω L) (hCL : M.MemberSubset C L)
    (hC : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP hZF)) C ω) :
    ∃ f, M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP hZF)) f ω L ∧
      ∀ x, M.mem x C → ∃ n, Rd_entry_d n x f := by
  let I := kp_pair_l (ZF.modelsKP hZF)
  obtainₛ D, hD := ⟪C ∪ ω⟫
  obtainₛ id, hid := ⟪idₛ(ω)⟫ using I
  have hDω := ZF.countable_union_two_l I hZF hω hC ⟨id, hid.1⟩ hD
  have hωD := ZF.exists_inclusionInjection hZF I (fun n hn => (hD n).mpr (Or.inr hn))
  obtain_dep ⟨f, hf⟩ := ZF.equinumerous_of_cardinalLessOrEqual hZF I hωD hDω
  have hdL : M.MemberSubset D L := fun x hx => ((hD x).mp hx).elim (hCL x) (hωL x)
  exact ⟨f, ⟨⟨hf.1.1.1, hf.1.1.2.1, fun n hn => (hf.1.1.2.2 n hn).imp fun x hx =>
    ⟨hdL x hx.1, hx.2⟩⟩, hf.1.2⟩,
    fun x hx => (hf.2 x ((hD x).mpr (Or.inl hx))).imp fun _ hn => hn.2⟩

/-- 内部有限定义域的自然数值函数有内部有限界。 -/
theoremₛ ec_finite_bound_l (hZF) {ω m q} (hω)
    (hm : M.mem m ω) (hq : Fn0_d m ω q) : ∃ n, M.mem n ω ∧ Fn0_d m n q := by
  classical
  let I := kp_pair_l (ZF.modelsKP hZF)
  have fn := fn0_function_l (ZF.modelsKP hZF) hq
  obtainₛ D, hD := ⟪ranₛ(q)⟫
  have qD : M.IsSetFunctionFromTo I q m D := ⟨fn.1, fn.2.1,
    fun i hi => (fn.2.2 i hi).imp fun x hx => ⟨(hD x).mpr ⟨i, hx.2⟩, hx.2⟩⟩
  obtainₛ id, hid := ⟪idₛ(m)⟫ using I
  have fin : Finite_d I ω D := ⟨m, hm, ZF.ordinal_image_bound_l I hZF (hω.members_areOrdinals (ZF.modelsKP hZF) m hm)
    ⟨id, hid.1⟩ qD (fun x hx => ((hD x).mp hx).imp fun i hi => ⟨fn.input_mem_of_pairMember hi, hi⟩)⟩
  by_cases hn : ∃ x, M.mem x D
  · obtain_dep ⟨k, hk, bound⟩ := ZF.finite_max_l I hZF hω (hω.isOrdinal (ZF.modelsKP hZF)) fin
      (fun x hx => ((hD x).mp hx).elim fun _ hh => (hq.bound_l hh).2) hn
    obtain_dep ⟨n, hn, hnω⟩ := hω.1.2 k (((hD k).mp hk).elim fun _ hh => (hq.bound_l hh).2)
    exact ⟨n, hnω, hq.retarget_l fun i x hix => ((bound x ((hD x).mpr ⟨i, hix⟩))).elim
      (fun hx => (hn x).mpr (Or.inl hx)) (fun e => e.symm ▸ hn.predecessor_mem)⟩
  · obtain_dep ⟨z, _, hzω⟩ := hω.1.1
    exact ⟨z, hzω, hq.retarget_l fun i x hix => (hn ⟨x, (hD x).mpr ⟨i, hix⟩⟩).elim⟩

end YesMetaZFC.SetTheory.LargeCardinal

/-! ## 全部有限支撑的定向索引

索引采用不重复的内部有限列；允许任意排列。支撑包含的坐标映射由目标列的
单射性唯一确定。任意两个支撑均有共同上界，不截断支撑大小或使用标准有限性。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}

theoremₛ ec_factor_l (hZF : M.Models ZF) {m n L a b} (ha : Fn0_d m L a)
    (hb : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP hZF)) b n L)
    (hc : ∀ i x, Rd_entry_d i x a → ∃ j, Rd_entry_d j x b) :
    ∃ q, Fn0_d m n q ∧ Cp0_d m n L q b a := by
  let I := kp_pair_l (ZF.modelsKP hZF)
  obtainₛ q, hq, spec := ⟪i ∈ m ↦ j ∈ n | ∃ x, Rd_entry_d(i, x, a) ∧ Rd_entry_d(j, x, b)⟫ using I
  case total =>
    intro i hi
    obtain_dep ⟨x, _, hix⟩ := ha.2.1 i hi
    obtain_dep ⟨j, hjx⟩ := hc i x hix
    exact ⟨j, ⟨x, hix, hjx⟩⟩
  case unique =>
    intro i _ j k hj hk
    obtain_dep ⟨x, hix, hjx⟩ := hj
    obtain_dep ⟨y, hiy, hky⟩ := hk
    have e := (fn0_function_l (ZF.modelsKP hZF) ha).1.2 i y x hiy hix
    exact hb.2 j k x hjx (e ▸ hky)
  case bound => exact fun i j _ hj => hj.elim fun _ hh => hb.1.input_mem_of_pairMember hh.2
  refine ⟨q, by balance [fn0_of_function_l] , ha, fun i hi => ?_⟩
  obtain_dep ⟨j, hj, hij⟩ := hq.2.2 i hi
  obtain_dep ⟨x, hix, hjx⟩ := ((spec i j).mp hij).2
  exact_pack ⟨j, hj, x, (ha.bound_l hix).2, hij, hjx, hix⟩

theoremₛ ec_factor_unique_l (hE : Extensional M) {m n L a b q r : M.Domain}
    (hb : ∀ i j x, Rd_entry_d i x b → Rd_entry_d j x b → i = j)
    (hq : Fn0_d m n q) (hr : Fn0_d m n r) (hqa : Cp0_d m n L q b a) (hra : Cp0_d m n L r b a) : q = r := by
  apply hq.ext_l hE hr
  intro i hi
  obtain_dep ⟨j, _, x, hx, hij, hjx, hix⟩ := hqa.2 i hi
  obtain_dep ⟨k, _, y, hy, hik, hky, hiy⟩ := hra.2 i hi
  have e := hqa.1.2.2 i hi y hy x hx hiy hix
  exact ⟨j, hij, hb k j x (e ▸ hky) hjx ▸ hik⟩

theoremₛ ec_prefix_l (hZF) {ω m L a f} (hω : M.IsOmega ω) (hm : M.mem m ω)
    (ha) (hf : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP hZF)) f ω L)
    (hc : ∀ i x, Rd_entry_d i x a → ∃ j, Rd_entry_d j x f) :
    ∃ n b q, M.mem n ω ∧ M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP hZF)) b n L ∧
      Fn0_d m n q ∧ Cp0_d m n L q b a ∧ M.MemberSubset b f := by
  obtain_dep ⟨q, hq, hqa⟩ := ec_factor_l hZF ha hf hc
  obtain_dep ⟨n, hn, hqn⟩ := ec_finite_bound_l hZF hω hm hq
  obtainₛ b, hb := ⟪f ↾ n⟫ using (kp_pair_l (ZF.modelsKP hZF))
  have bn := hb.isSetFunctionFromTo hf.1 (hω.transitive (ZF.modelsKP hZF) n hn)
  have bf := fn0_of_function_l (ZF.modelsKP hZF) bn
  refine_pack ⟨n, b, q, hn, ⟨bn, fun i j x hi hj => hf.2 i j x ((hb.2 i x).mp hi).2 ((hb.2 j x).mp hj).2⟩,
    hqn, ⟨ha, fun i hi => ?_⟩,
    (res0_of_restriction_l (ZF.modelsKP hZF) (fn0_of_function_l (ZF.modelsKP hZF) hf.1) hb).1⟩
  obtain_dep ⟨j, _, x, hx, hij, hjx, hix⟩ := hqa.2 i hi
  exact_pack ⟨j, (hqn.bound_l hij).2, x, hx, hij, (hb.2 j x).mpr ⟨(hqn.bound_l hij).2, hjx⟩, hix⟩

theoremₛ ec_join_l (hZF) {ω L m n a b} (hω hm) (hn : M.mem n ω)
    (ha) (hb : Fn0_d n L b) : ∃ k c q r, M.mem k ω ∧
      M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP hZF)) c k L ∧
      Fn0_d m k q ∧ Cp0_d m k L q c a ∧ Fn0_d n k r ∧ Cp0_d n k L r c b := by
  let I := kp_pair_l (ZF.modelsKP hZF)
  obtain_dep ⟨l, d, hl, _, hd, had, hbd⟩ := ZF.fseq_join_l I hZF hω hm hn
    (fn0_function_l (ZF.modelsKP hZF) ha) (fn0_function_l (ZF.modelsKP hZF) hb)
  obtainₛ D, hD := ⟪ranₛ(d)⟫
  have dD : M.IsSetFunctionFromTo I d l D := ⟨hd.1, hd.2.1,
    fun i hi => (hd.2.2 i hi).imp fun x hx => ⟨(hD x).mpr ⟨i, hx.2⟩, hx.2⟩⟩
  obtainₛ id, hid := ⟪idₛ(l)⟫ using I
  have finite := ZF.ordinal_image_bound_l I hZF (hω.members_areOrdinals (ZF.modelsKP hZF) l hl)
    ⟨id, hid.1⟩ dD (fun x hx => ((hD x).mp hx).imp fun i hi => ⟨hd.input_mem_of_pairMember hi, hi⟩)
  -- 只枚举两支撑的有限并集，不要求支撑字母表包含背景 ω。
  obtain_dep ⟨k, c, hk, _, bij⟩ := ZF.small_enumeration_l I hZF (ZF.omega_cardinal_l I hZF hω) hl finite
  have sub : M.MemberSubset D L := fun x hx => ((hD x).mp hx).elim fun _ hi => hd.output_mem_of_pairMember hi
  have hc : M.IsSetInjectionFromTo I c k L :=
    ⟨fn0_function_l (ZF.modelsKP hZF) ((fn0_of_function_l (ZF.modelsKP hZF) bij.1.1).mono_target_l sub), bij.1.2⟩
  have covered i x (hix : Rd_entry_d i x d) : ∃ j, Rd_entry_d j x c :=
    (bij.2 x ((hD x).mpr ⟨i, hix⟩)).imp fun _ h => h.2
  obtain_dep ⟨q, hq, hqa⟩ := ec_factor_l hZF ha hc (fun i x hi => covered i x ((had.2 i x).mp hi).2)
  obtain_dep ⟨r, hr, hrb⟩ := ec_factor_l hZF hb hc (fun i x hi => by
    obtain_dep ⟨_, j, _, hjx⟩ := (hbd.2 i x).mp hi
    exact covered j x hjx)
  exact_pack ⟨k, c, q, r, hk, hc, hq, hqa, hr, hrb⟩

noncomputable def Ei_d (ω L a : M.Domain) : Prop := ∃ n, M.mem n ω ∧ Fn0_d n L a ∧
  ∀ i j x, Rd_entry_d i x a → Rd_entry_d j x a → i = j

set_predicate Ei_bounds_d / ei_m (ω L a) in M satisfies ei_read_l :=
  ⟪∃ n ∈ ω, Fn0_d(n, L, a) ∧ (∀ i ∈ n, ∀ j ∈ n, ∀ x ∈ L,
    rd_entry0_sat_l(i, x, a) → rd_entry0_sat_l(j, x, a) → Formula.satisfies_extensionalEq_iff_eq(i, j))⟫

theoremₛ ei_delta_l {d} (ω L a : Term d) : (ei_m ω L a).IsDelta0 :=
  .existsMem _ (.conj (fn0_delta_l ..) (.forallMem _ (.forallMem _ (.forallMem _
    (.imp (rd_entry0_delta_l ..) (.imp (rd_entry0_delta_l ..) (.atom ..)))))))

theoremₛ ei_sat_l (hE) .. (ρ : Env M d) (ω L a) :
    Formula.satisfies ρ (ei_m ω L a) ↔ Ei_d (ω.eval ρ) (L.eval ρ) (a.eval ρ) := by
  rw [ei_read_l hE, Ei_bounds_d, Ei_d]
  exact exists_congr fun n => and_congr_right fun _ =>
    ⟨fun ⟨fn, inj⟩ => ⟨fn, fun i j x hi hj => inj i (fn.bound_l hi).1 j (fn.bound_l hj).1 x (fn.bound_l hi).2 hi hj⟩,
      fun ⟨fn, inj⟩ => ⟨fn, fun i _ j _ x _ => inj i j x⟩⟩

noncomputable def Ei_map_d (ω L a b q : M.Domain) : Prop := ∃ m n, M.mem m ω ∧ M.mem n ω ∧
  Fn0_d m n q ∧ Fn0_d n L b ∧ Cp0_d m n L q b a

set_predicate Ei_map_native_d / ei_map_m (ω L a b q) in M satisfies ei_map_read_l :=
  ⟪∃ m ∈ ω,  ∃ n ∈ ω, Fn0_d(m, n, q) ∧ Fn0_d(n, L, b) ∧ Cp0_d(m, n, L, q, b, a)⟫

theoremₛ ei_map_delta_l {d} (ω L a b q : Term d) : (ei_map_m ω L a b q).IsDelta0 :=
  .existsMem _ (.existsMem _ (.conj (fn0_delta_l ..) (.conj (fn0_delta_l ..) (cp0_delta_l ..))))

theoremₛ ei_map_sat_l (hE) .. (ρ ω L a b q) :
    Formula.satisfies ρ (ei_map_m ω L a b q) ↔
      Ei_map_d (ω.eval ρ) (L.eval ρ) (a.eval ρ) (b.eval ρ) (q.eval ρ) := by
  simp (disch := assumption) only [ei_map_read_l, Ei_map_native_d, Ei_map_d]
  exact ⟨fun ⟨m, hm, n, hn, h⟩ => ⟨m, n, hm, hn, h⟩, fun ⟨m, n, hm, hn, h⟩ => ⟨m, hm, n, hn, h⟩⟩

theoremₛ ei_order_l (hZF) {ω L} (hω) :
    ∃ J O, (∀ a, M.mem a J ↔ Ei_d ω L a) ∧ Di_order_d J O ∧
      ∀ a b, Rd_entry_d a b O ↔ M.mem a J ∧ M.mem b J ∧ ∃ q, Ei_map_d ω L a b q := by
  let I := kp_pair_l (ZF.modelsKP hZF)
  obtain_dep ⟨S, hS⟩ := ZF.fseq_space_exists_l I hZF hω L
  obtainₛ J, hj := ⟪a ∈ S | ei_sat_l(ω, L, a)⟫
  have hJ a : M.mem a J ↔ Ei_d ω L a := (hj a).trans
    ⟨And.right, fun h => ⟨(hS a).mpr (h.elim fun n hn => ⟨n, hn.1, by balance [fn0_function_l, hn.2.1]⟩), h⟩⟩
  obtainₛ O, _rel, spec := ⟪a, b ∈ J | ∃ q, ei_map_sat_l(ω, L, a, b, q)⟫ using I
  refine ⟨J, O, hJ, ⟨?_, ?_, fun a b h => ⟨((spec a b).mp h).1, ((spec a b).mp h).2.1⟩, ?_⟩, spec⟩
  · intro a ha
    obtain_dep ⟨m, hm, hma, inj⟩ := (hJ a).mp ha
    obtain_dep ⟨q, hq, hc⟩ := ec_factor_l hZF hma ⟨by balance [fn0_function_l] , inj⟩
      (fun i _ hi => ⟨i, hi⟩)
    exact (spec a a).mpr ⟨ha, ha, q, m, m, hm, hm, hq, hma, hc⟩
  · intro a b c hab hbc
    obtain_dep ⟨ha, hb, q, m, n, hm, hn, hq, hnb, hqa⟩ := (spec a b).mp hab
    obtain_dep ⟨_, hc, r, n', l, hn', hl, hr, hlc, hrb⟩ := (spec b c).mp hbc
    have e := hrb.1.domain_eq_l hZF.1 hnb
    subst n'
    obtain_dep ⟨s, hs⟩ := cp0_exists_l (ZF.modelsKP hZF) hq hr
    exact (spec a c).mpr ⟨ha, hc, s, m, l, hm, hl, hs.1, hlc,
      by balance [Cp0_d.assoc_l]⟩
  · intro a b ha hb
    obtain_dep ⟨m, hm, hma, _⟩ := (hJ a).mp ha
    obtain_dep ⟨n, hn, hnb, _⟩ := (hJ b).mp hb
    obtain_dep ⟨k, c, q, r, hk, hkc, hq, hqa, hr, hrb⟩ := ec_join_l hZF hω hm hn hma hnb
    have hc := (hJ c).mpr ⟨k, hk, by balance [fn0_of_function_l, hkc.1] , hkc.2⟩
    exact ⟨c, hc, (spec a c).mpr ⟨ha, hc, q, m, k, hm, hk, hq,
      by balance [fn0_of_function_l, hkc.1] , hqa⟩,
      (spec b c).mpr ⟨hb, hc, r, n, k, hn, hk, hr, by balance [fn0_of_function_l, hkc.1] , hrb⟩⟩

end YesMetaZFC.SetTheory.LargeCardinal

/-! ## 有限支撑测度的共同约束

约束沿唯一坐标映射拉回；无包含关系时约束为空。有限多个约束的共同细化
仍为测度一，不借用各分量的可数完备性。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal FilterZF
universe u
variable {M : Structure.{u}}

structure Em_family_d (ω κ L F : M.Domain) : Prop where
  total : ∀ n a, M.mem n ω → Fn0_d n L a → ∃ U, Rd_entry_d a U F
  function : ∀ a U V, Rd_entry_d a U F → Rd_entry_d a V F → U = V
  measure : ∀ a U, Rd_entry_d a U F → ∃ n D, M.mem n ω ∧ Fn0_d n L a ∧
    (∀ s, M.mem s D ↔ Fn0_d n κ s) ∧ Maximal_d (ℳ := M) D U

theoremₛ Em_family_d.at_l (hE : Extensional M) {ω κ L F a U n D}
    (h : Em_family_d ω κ L F) (ha : Rd_entry_d a U F) (hn : Fn0_d n L a)
    (hD : ∀ s, M.mem s D ↔ Fn0_d n κ s) : Maximal_d (ℳ := M) D U := by
  obtain_dep ⟨m, E, _, hm, he, hu⟩ := h.measure a U ha
  have en := hm.domain_eq_l hE hn
  subst m
  exact hE.eq_of_same_members E D (fun s => (he s).trans (hD s).symm) ▸ hu

/-- 已构造的派生测度族给出不提原嵌入的测度族接口。 -/
theoremₛ es_measures_l (hZF : M.Models ZF) {ω δ X C Y E j κ k L S F}
    (hω : M.IsOmega ω) (hX : V_d (kp_pair_l (ZF.modelsKP hZF)) δ X) (hδ : M.IsLimitOrdinal δ)
    (h : Spred_emb_d (kp_pair_l (ZF.modelsKP hZF)) ω X C Y E j) (hY : M.TransitiveSet Y)
    (hc : Wd_crit_d (kp_pair_l (ZF.modelsKP hZF)) X j κ k) (hL : M.MemberSubset L k)
    (hS : Fseq_space_d (kp_pair_l (ZF.modelsKP hZF)) ω L S) (hSY : M.MemberSubset S Y)
    (hF : Es_family_d (kp_pair_l (ZF.modelsKP hZF)) j κ L S F) : Em_family_d ω κ L F := by
  let I := kp_pair_l (ZF.modelsKP hZF)
  refine ⟨fun n a hn ha => (hF.2.1 a).mp ((hS a).mpr ⟨n, hn, by balance [fn0_function_l]⟩),
    hF.1.2, fun a U ha => ?_⟩
  obtain_dep ⟨n, D, hn, hD, _, hu, _⟩ := es_family_ultra_l I hZF hω hX hδ h hY hc hL hS hSY hF ha
  obtain_dep ⟨m, hm, hma⟩ := (hS a).mp ((hF.2.2 a U).mp ha).1
  have e := (fn0_of_function_l (ZF.modelsKP hZF) hma).domain_eq_l hZF.1 hn
  exact_pack ⟨n, D, e ▸ hm, hn, hD, hu⟩

set_predicate Ec_ok_d / ec_ok_m (κ L a c E s) in M :=
  ⟪∀ m n q, jf_fn(m, n, q) → jf_fn(n, L, c) → jf_comp(m, n, L, q, c, a) →
    ∃ r ∈ E, jf_comp(m, n, κ, q, s, r)⟫

theoremₛ ec_ok_iff_l (hE) {κ L m n a c E s q}
    (hc : Fn0_d n L c) (hinj : ∀ i j x, Rd_entry_d i x c → Rd_entry_d j x c → i = j)
    (hq : Fn0_d m n q) (ha : Cp0_d m n L q c a) :
    Ec_ok_d κ L a c E s ↔ ∃ r, M.mem r E ∧ Cp0_d m n κ q s r := by
  refine ⟨fun h => h m n q hq hc ha, fun h m' n' q' hq' hc' ha' => ?_⟩
  have e := hc'.domain_eq_l hE hc
  subst n'
  have e := ha'.1.domain_eq_l hE ha.1
  subst m'
  exact ec_factor_unique_l hE hinj hq hq' ha ha' ▸ h

/-- 一个有限支撑约束在任意包含它的单射支撑上仍为测度一。 -/
theoremₛ ec_test_l (hZF) {ω κ L F m n a c U V E D}
    (hco : Es_coherent_d (kp_pair_l (ZF.modelsKP hZF)) ω κ L F)
    (hm : M.mem m ω) (hn : M.mem n ω) (ha : Fn0_d m L a) (hc hinj)
    (hU : Rd_entry_d a U F) (hV : Rd_entry_d c V F) (hEV : M.mem E U)
    (hE : ∀ r, M.mem r E → Fn0_d m κ r) (hD)
    (hVD : IsFilter_d (ℳ := M) D V) : ∃ B, M.mem B V ∧
      ∀ s, M.mem s B ↔ M.mem s D ∧ Ec_ok_d κ L a c E s := by
  classical
  by_cases refines : ∃ q, Fn0_d m n q ∧ Cp0_d m n L q c a
  · obtain_dep ⟨q, hq, hqa⟩ := refines
    obtain_dep ⟨B, hB, hu⟩ := hco m n q c a U V E hm hn hq hc hqa hV hU hE
    exact ⟨B, hu.mpr hEV, fun s => (hB s).trans
      (and_congr (hD s).symm (ec_ok_iff_l hZF.1 hc hinj hq hqa).symm)⟩
  · refine ⟨D, hVD.2.1, fun s => ⟨fun hs => ⟨hs, ?_⟩, And.left⟩⟩
    intro m' n' q hq hc' hqa
    have en := hc'.domain_eq_l hZF.1 hc
    subst n'
    have em := hqa.1.domain_eq_l hZF.1 ha
    subst m'
    exact (refines ⟨q, hq, hqa⟩).elim

set_predicate Ec_all_d / ec_all_m (κ L A B n c s) in M :=
  ⟪∀ i a E, i ∈ n → jf_entry(i, a, A) → jf_entry(i, E, B) → Ec_ok_d(κ, L, a, c, E, s)⟫

end YesMetaZFC.SetTheory.LargeCardinal

/-! ## 共同纤维所需的实际层族

第 n 层同时检验前 n 个已经能在当前支撑中读取的约束。测度一只由有限交
推出；整个 ω 层族由唯一值收集生成，供既有共同纤维定理直接调用。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal FilterZF
universe u
variable {M : Structure.{u}}

theoremₛ ec_meet_l (hZF : M.Models ZF) {ω κ L F S P A B n c U D}
    (hω : M.IsOmega ω) (hF : Em_family_d ω κ L F)
    (hco : Es_coherent_d (kp_pair_l (ZF.modelsKP hZF)) ω κ L F)
    (hS : Fseq_space_d (kp_pair_l (ZF.modelsKP hZF)) ω L S) (hA : Fn0_d ω S A) (hB : Fn0_d ω P B)
    (large : ∀ i a E V, Rd_entry_d i a A → Rd_entry_d i E B → Rd_entry_d a V F → M.mem E V)
    (hn : M.mem n ω) (hc : Fn0_d n L c)
    (hinj : ∀ i j x, Rd_entry_d i x c → Rd_entry_d j x c → i = j)
    (hU : Rd_entry_d c U F) (hD : ∀ s, M.mem s D ↔ Fn0_d n κ s) (hu : IsFilter_d (ℳ := M) D U) :
    ∃ C, M.mem C U ∧ ∀ s, M.mem s C ↔ M.mem s D ∧ Ec_all_d κ L A B n c s := by
  let I := kp_pair_l (ZF.modelsKP hZF)
  have member i Z (hi : M.mem i n) (hz : ∃ a E, Rd_entry_d i a A ∧ Rd_entry_d i E B ∧ ∀ s, M.mem s Z ↔ M.mem s D ∧ Ec_ok_d κ L a c E s) : M.mem Z U := by
    obtain_dep ⟨a, E, hia, hiE, hz⟩ := hz
    obtain_dep ⟨m, hm, hma⟩ := (hS a).mp (hA.bound_l hia).2
    obtain_dep ⟨V, haV⟩ := hF.total m a hm (fn0_of_function_l (ZF.modelsKP hZF) hma)
    obtain_dep ⟨m', D', _, hma', hd', hv⟩ := hF.measure a V haV
    have e := hma'.domain_eq_l hZF.1 (fn0_of_function_l (ZF.modelsKP hZF) hma)
    subst m'
    obtain_dep ⟨Z', hZ', hz'⟩ := ec_test_l hZF hco hm hn (fn0_of_function_l (ZF.modelsKP hZF) hma) hc hinj
      haV hU (large i a E V hia hiE haV)
      (fun r hr => (hd' r).mp (hv.1.1 E (large i a E V hia hiE haV) r hr)) hD hu
    exact (hZF.1.eq_of_same_members Z' Z (fun s => (hz' s).trans (hz s).symm)) ▸ hZ'
  obtainₛ H, hh, spec := ⟪i ∈ n ↦ Z ∈ U |
    ∃ a E, Rd_entry_d(i, a, A) ∧ Rd_entry_d(i, E, B) ∧ ∀ s, s ∈ Z ↔ s ∈ D ∧ Ec_ok_d(κ, L, a, c, E, s)⟫ using I
  case total =>
    intro i hi
    have hiω := hω.transitive (ZF.modelsKP hZF) n hn i hi
    obtain_dep ⟨a, _, hia⟩ := hA.2.1 i hiω
    obtain_dep ⟨E, _, hiE⟩ := hB.2.1 i hiω
    let ψ : UnarySchema 5 := { code := closedₛ ec_ok_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
    obtain_dep ⟨Z, hz⟩ := ZF.separation_exists_d hZF ψ
      ⟨Fin.cases E (Fin.cases c (Fin.cases a (Fin.cases L (fun _ => κ)))), fun _ => κ⟩ D
    exact ⟨Z, ⟨a, E, hia, hiE,
      fun s => (hz s).trans (and_congr_right fun _ => readₛ ec_ok_sat_l hZF.1 _ _ _ _ _ _ _)⟩⟩
  case unique =>
    intro i _ Z W hz hw
    obtain_dep ⟨a, E, hia, hiE, hz⟩ := hz
    obtain_dep ⟨a', E', hia', hiE', hw⟩ := hw
    have e := (fn0_function_l (ZF.modelsKP hZF) hA).1.2 i a' a hia' hia
    subst a'
    have e := (fn0_function_l (ZF.modelsKP hZF) hB).1.2 i E' E hiE' hiE
    subst E'
    exact hZF.1.eq_of_same_members Z W fun s => (hz s).trans (hw s).symm
  obtain_dep ⟨K, hKU, hk⟩ := finite_meet_l hZF hω hu.base_l n hn H (fn0_of_function_l (ZF.modelsKP hZF) hh)
  obtainₛ C, specC := ⟪s ∈ D | Ec_all_d(κ, L, A, B, n, c, s)⟫
  refine ⟨C, hu.2.2.1 K C hKU (fun s hs => (specC s).mpr ⟨hu.1 K hKU s hs, ?_⟩)
    (fun s hs => ((specC s).mp hs).1), specC⟩
  intro i a E hi hia hiE
  obtain_dep ⟨Z, _, hiZ⟩ := hh.2.2 i hi
  obtain_dep ⟨a', E', hia', hiE', hz⟩ := ((spec i Z).mp hiZ).2
  have e := (fn0_function_l (ZF.modelsKP hZF) hA).1.2 i a' a hia' hia
  subst a'
  have e := (fn0_function_l (ZF.modelsKP hZF) hB).1.2 i E' E hiE' hiE
  subst E'
  exact ((hz s).mp (hk i Z hi hiZ s hs)).2

set_predicate Ec_level_d / ec_level_m (κ L A B f n C) in M :=
  ⟪∀ s, s ∈ C ↔ jf_fn(n, κ, s) ∧ ∀ c, jf_fn(n, L, c) → c ⊆ f → Ec_all_d(κ, L, A, B, n, c, s)⟫

theoremₛ ec_levels_l (hZF : M.Models ZF) {ω κ L F S P A B f}
    (hω : M.IsOmega ω) (hF : Em_family_d ω κ L F)
    (hco : Es_coherent_d (kp_pair_l (ZF.modelsKP hZF)) ω κ L F)
    (hS : Fseq_space_d (kp_pair_l (ZF.modelsKP hZF)) ω L S) (hA : Fn0_d ω S A) (hB : Fn0_d ω P B)
    (large : ∀ i a E U, Rd_entry_d i a A → Rd_entry_d i E B → Rd_entry_d a U F → M.mem E U)
    (hf : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP hZF)) f ω L) :
    ∃ H, Ef_levels_d ω κ H ∧ Es_fiber_d (kp_pair_l (ZF.modelsKP hZF)) ω L F H f ∧
      ∀ n C, Rd_entry_d n C H → Ec_level_d κ L A B f n C := by
  let I := kp_pair_l (ZF.modelsKP hZF)
  obtain_dep ⟨K, hK⟩ := ZF.fseq_space_exists_l I hZF hω κ
  obtainₛ Q, hQ := ⟪𝒫(K)⟫
  let ρ := ((((⟨fun _ => κ, fun _ => κ⟩ : Env M 1).push L).push A).push B).push f
  obtainₛ H, hh, spec := ⟪n ∈ ω ↦ C ∈ Q | Ec_level_d(κ, L, A, B, f, n, C)⟫ using I
  case total =>
    intro n hn
    let ψ : UnarySchema 6 := { code := closedₛ .forallE (.imp (fn0_m (.bound 2) (.bound 6) .newest)
      (.imp (Formula.subset .newest (.bound 3))
        (ec_all_m (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 2) .newest (.bound 1)))) }
    obtain_dep ⟨D, hD⟩ := ZF.exists_functionSpace hZF I n κ
    obtain_dep ⟨C, hC⟩ := ZF.separation_exists_d hZF ψ (ρ.push n) D
    refine ⟨C, fun s => (hC s).trans ?_⟩
    have hs : ψ.denote (ρ.push n) s ↔ ∀ c, Fn0_d n L c → M.MemberSubset c f → Ec_all_d κ L A B n c s := by
      simp only [ψ, schema_eval, Formula.satisfies_forall_iff, Formula.satisfies_imp_iff,
        fn0_sat_l hZF.1, Formula.satisfies_subset_iff, ec_all_sat_l hZF.1]; rfl
    exact and_congr ((hD s).trans ⟨by balance [fn0_of_function_l] , by balance [fn0_function_l]⟩) hs
  case unique => exact fun n _ C D hc hd => hZF.1.eq_of_same_members C D fun s => (hc s).trans (hd s).symm
  case bound =>
    exact fun n C hn hc => (hQ C).mpr fun s hs => (hK s).mpr ⟨n, hn,
      fn0_function_l (ZF.modelsKP hZF) ((hc s).mp hs).1⟩
  have levels n C (hnC : Rd_entry_d n C H) := ((spec n C).mp hnC).2
  refine ⟨H, ⟨⟨Q, by balance [fn0_of_function_l]⟩, fun n C hnC s hs => ((levels n C hnC s).mp hs).1⟩,
    ⟨by balance [fn0_of_function_l, hf.1] , fun n hn => ?_⟩, levels⟩
  obtain_dep ⟨c, hc, hcf, _⟩ := Descriptive.ds_prefix_l I hZF hω hf.1 hn
  have sub := (Descriptive.ds_restrict_iff_l I hc hf.1.1).mp hcf
  obtain_dep ⟨U, hcU⟩ := hF.total n c hn (fn0_of_function_l (ZF.modelsKP hZF) hc)
  obtain_dep ⟨n', D, _, hc', hD, hu⟩ := hF.measure c U hcU
  have en := hc'.domain_eq_l hZF.1 (fn0_of_function_l (ZF.modelsKP hZF) hc)
  subst n'
  obtain_dep ⟨C, hCU, hs⟩ := ec_meet_l hZF hω hF hco hS hA hB large hn hc'
    (fun i j x hi hj => hf.2 i j x ((hcf.2 i x).mp hi).2 ((hcf.2 j x).mp hj).2) hcU hD hu.1
  obtain_dep ⟨Z, _, hnZ⟩ := hh.2.2 n hn
  have e : Z = C := by
    apply hZF.1.eq_of_same_members Z C
    intro s
    refine (levels n Z hnZ s).trans ((and_congr (hD s).symm ?_).trans (hs s).symm)
    refine ⟨fun hall => hall c hc' sub, fun hall d hd hdf => ?_⟩
    have eq := ((Descriptive.ds_restrict_iff_l I (fn0_function_l (ZF.modelsKP hZF) hd) hf.1.1).mpr hdf).eq hZF.1 hcf
    exact eq.symm ▸ hall
  exact_pack ⟨Z, c, U, hnZ, hc', sub, hcU, e.symm ▸ hCU⟩

end YesMetaZFC.SetTheory.LargeCardinal

/-! ## 共同纤维同时实现全部可数有限支撑约束

一个共同的单射坐标列和一个 κ 值列同时解释所有支撑，且解释与坐标投影
交换。这里允许可数列中的支撑大小无界；没有把有限定向性改成可数定向性。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}

set_predicate Ec_eval_d / ec_eval_m (ω κ L f g a r) in M :=
  ⟪∃ m q, jf_fn(m, ω, q) ∧ jf_comp(m, ω, L, q, f, a) ∧ jf_comp(m, ω, κ, q, g, r)⟫

theoremₛ ec_eval_exists_l (hZF : M.Models ZF) {ω κ L m f g a} (ha : Fn0_d m L a)
    (hf : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP hZF)) f ω L) (hg : Fn0_d ω κ g)
    (cover : ∀ i x, Rd_entry_d i x a → ∃ j, Rd_entry_d j x f) : ∃ r, Ec_eval_d ω κ L f g a r := by
  obtain_dep ⟨q, hq, hqa⟩ := ec_factor_l hZF ha hf cover
  obtain_dep ⟨r, hr⟩ := cp0_exists_l (ZF.modelsKP hZF) hq hg
  exact_pack ⟨r, m, q, hq, hqa, hr⟩

theoremₛ ec_eval_unique_l (hE : Extensional M) {ω κ L f g a r s}
    (hf : ∀ i j x, Rd_entry_d i x f → Rd_entry_d j x f → i = j) (hg)
    (hr : Ec_eval_d ω κ L f g a r) (hs : Ec_eval_d ω κ L f g a s) : r = s := by
  obtain_dep ⟨m, q, hq, hqa, hqr⟩ := hr
  obtain_dep ⟨n, t, ht, hta, hts⟩ := hs
  have e := hta.1.domain_eq_l hE hqa.1
  subst n
  have e := ec_factor_unique_l hE hf ht hq hta hqa
  subst t
  balance [cp0_unique_l]

theoremₛ ec_eval_type_l (hE) {ω κ L f g a r n}
    (ha : Fn0_d n L a) (hr) : Fn0_d n κ r := by
  obtain_dep ⟨m, _, _, hm, ht⟩ := hr
  exact hm.1.domain_eq_l hE ha ▸ ht.1

theoremₛ ec_eval_comp_l (hKP : M.Models KP) {ω κ L f g a c r s m n q}
    (hf : Fn0_d ω L f) (hg) (hc : Fn0_d n L c) (hq : Fn0_d m n q)
    (hqa : Cp0_d m n L q c a) (hrs : Cp0_d m n κ q s r) (he : Ec_eval_d ω κ L f g c s) :
    Ec_eval_d ω κ L f g a r := by
  obtain_dep ⟨n', t, ht, htc, hts⟩ := he
  have e := htc.1.domain_eq_l hKP.1 hc
  subst n'
  obtain_dep ⟨u, hu⟩ := cp0_exists_l hKP hq ht
  exact ⟨m, u, hu.1, by balance [Cp0_d.assoc_l] , by balance [Cp0_d.assoc_l]⟩

theoremₛ ec_late_bound_l (hZF) {ω i k} (hω : M.IsOmega ω)
    (hi : M.mem i ω) (hk : M.mem k ω) : ∃ n, M.mem n ω ∧ M.mem i n ∧ M.MemberSubset k n := by
  obtain_dep ⟨s, hs, hsω⟩ := hω.1.2 i hi
  rcases (hω.isOrdinal (ZF.modelsKP hZF)).wellOrder.linear.compare k hk s hsω with e | hks | hsk
  · exact ⟨s, hsω, hs.predecessor_mem, fun x hx => (e x).mp hx⟩
  · exact ⟨s, hsω, hs.predecessor_mem, (hω.members_areOrdinals (ZF.modelsKP hZF) s hsω).transitive k hks⟩
  · exact ⟨k, hk, (hω.members_areOrdinals (ZF.modelsKP hZF) k hk).transitive s hsk i hs.predecessor_mem, fun _ => id⟩

/-- 在足够长的共同层读取任意指定约束；只使用已经构造的层族与纤维。 -/
theoremₛ ec_levels_realize_l (hZF) {ω κ L S A B f g H}
    (hω) (hS : Fseq_space_d (kp_pair_l (ZF.modelsKP hZF)) ω L S) (hA : Fn0_d ω S A)
    (hf : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP hZF)) f ω L)
    (covered : ∀ i a j x, Rd_entry_d i a A → Rd_entry_d j x a → ∃ n, Rd_entry_d n x f)
    (fiber : Ef_fiber_d ω κ H g) (read : ∀ n C, Rd_entry_d n C H → Ec_level_d κ L A B f n C) :
    ∀ i a E, Rd_entry_d i a A → Rd_entry_d i E B → ∃ r, M.mem r E ∧ Ec_eval_d ω κ L f g a r := by
  let I := kp_pair_l (ZF.modelsKP hZF)
  intro i a E hia hiE
  obtain_dep ⟨m, hm, hma⟩ := (hS a).mp (hA.bound_l hia).2
  obtain_dep ⟨q, hq, hqa⟩ := ec_factor_l hZF (fn0_of_function_l (ZF.modelsKP hZF) hma) hf (covered i a · · hia)
  obtain_dep ⟨k, hk, hqk⟩ := ec_finite_bound_l hZF hω hm hq
  obtain_dep ⟨n, hn, hin, hkn⟩ := ec_late_bound_l hZF hω (hA.bound_l hia).1 hk
  have hqn := hqk.mono_target_l hkn
  obtain_dep ⟨c, hc, hcf, _⟩ := Descriptive.ds_prefix_l I hZF hω hf.1 hn
  have hqc : Cp0_d m n L q c a := ⟨hqa.1, fun j hj => by
    obtain_dep ⟨k, _, x, hx, hjk, hkx, hjx⟩ := hqa.2 j hj
    exact ⟨k, (hqn.bound_l hjk).2, x, hx, hjk, (hcf.2 k x).mpr ⟨(hqn.bound_l hjk).2, hkx⟩, hjx⟩⟩
  obtain_dep ⟨Z, s, hnZ, hsZ, hs, hsg⟩ := fiber.2 n hn
  have ok := ((read n Z hnZ s).mp hsZ).2 c (fn0_of_function_l (ZF.modelsKP hZF) hc)
    ((Descriptive.ds_restrict_iff_l I hc hf.1.1).mp hcf) i a E hin hia hiE
  obtain_dep ⟨r, hrE, hsr⟩ := ok m n q hqn (fn0_of_function_l (ZF.modelsKP hZF) hc) hqc
  refine_pack ⟨r, hrE, m, q, hq, hqa, hsr.1, fun j hj => ?_⟩
  obtain_dep ⟨k, hkn, x, hx, hjk, hkx, hjx⟩ := hsr.2 j hj
  exact_pack ⟨k, by balance [hω.transitive, ZF.modelsKP] , x, hx, hjk,
    hkx.elim (fun p hp => ⟨p, hp.1, hsg p hp.2⟩), hjx⟩

/-- 任意实际可数约束族有统一求值；每个约束可以来自不同且任意大的有限支撑。 -/
theoremₛ es_joint_fiber_l (hZF) {ω κ L F S P A B}
    (hω) (hωL : M.MemberSubset ω L) (hF : Em_family_d ω κ L F)
    (hco : Es_coherent_d (kp_pair_l (ZF.modelsKP hZF)) ω κ L F)
    (complete : ∀ H f, Ef_levels_d ω κ H → Es_fiber_d (kp_pair_l (ZF.modelsKP hZF)) ω L F H f →
      ∃ g, Ef_fiber_d ω κ H g)
    (hS hA) (hB : Fn0_d ω P B)
    (large : ∀ i a E U, Rd_entry_d i a A → Rd_entry_d i E B → Rd_entry_d a U F → M.mem E U) :
    ∃ f g, M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP hZF)) f ω L ∧ Fn0_d ω κ g ∧
      (∀ i a j x, Rd_entry_d i a A → Rd_entry_d j x a → ∃ n, Rd_entry_d n x f) ∧
      ∀ i a E, Rd_entry_d i a A → Rd_entry_d i E B → ∃ r, M.mem r E ∧ Ec_eval_d ω κ L f g a r := by
  obtain_dep ⟨C, hc, spec⟩ := ec_coordinates_l hZF hω hS hA
  have cl : M.MemberSubset C L := fun x hx => by
    obtain_dep ⟨i, a, j, hia, hjx⟩ := (spec x).mp hx
    obtain_dep ⟨_, _, ha⟩ := (hS a).mp (hA.bound_l hia).2
    exact ha.output_mem_of_pairMember hjx
  obtain_dep ⟨f, hf, cover⟩ := ec_cover_l hZF hω hωL cl hc
  have covered i a j x (hia : Rd_entry_d i a A) (hjx : Rd_entry_d j x a) : ∃ n, Rd_entry_d n x f :=
    cover x ((spec x).mpr ⟨i, a, j, hia, hjx⟩)
  obtain_dep ⟨H, levels, fiber, read⟩ := ec_levels_l hZF hω hF hco hS hA hB large hf
  obtain_dep ⟨g, hg⟩ := complete H f levels fiber
  exact_pack ⟨f, g, hf, hg.1, covered, by balance [ec_levels_realize_l]⟩

end YesMetaZFC.SetTheory.LargeCardinal
