import YesMetaZFC.SetTheory.Collapse.Mostowski
import YesMetaZFC.SetTheory.KP.Natural
import YesMetaZFC.SetTheory.Notation.Predicate

section _merged_0_PairReflection
/-! # 非传递源的有序对坐标回收

满坍塌可合并代表元，但不能把单元素集合变成双元素集合。因此当像中的
Kuratowski 对具有不同坐标时，原对的两个坐标都必须在源中，并逐项映到
指定坐标。这里只使用实际满成员映射及目标传递性，不要求源配对闭包。
-/
namespace YesMetaZFC.SetTheory
open InnerModel
universe u
variable {M : Structure.{u}} {Q B F : M.Domain} (h : Mc_map_d Q B F) (ht : M.TransitiveSet B)

namespace Mc_map_d
include h ht

/-- 像中一个成员的原像必须是原二元集合中的某个元素。 -/
theorem pair_preimage_l {p q a b z : M.Domain} (hp : Pair_d M p a b)
    (edge : Rd_entry_d p q F) (hz : M.mem z q) : Rd_entry_d a z F ∨ Rd_entry_d b z F := by
  obtain_dep ⟨u,hu⟩ := h.onto z (ht q (h.function.bound_l edge).2 z hz)
  exact ((hp u).mp ((h.member u p z q hu edge).mpr hz)).elim
    (fun eq => Or.inl (eq ▸ hu)) (fun eq => Or.inr (eq ▸ hu))

theorem singleton_preimage_l {p q a z : M.Domain} (hp : M.IsSingletonOf p a)
    (edge : Rd_entry_d p q F) (hz : M.mem z q) : Rd_entry_d a z F :=
  (h.pair_preimage_l ht (fun u => (hp u).trans ⟨Or.inl,fun e => e.elim id id⟩) edge hz).elim id id

/-- 异坐标的像不能由缺失坐标或倒置的单、双元素集合产生。 -/
theorem kpair_preimage_l {p q a b x y : M.Domain} (hp : KPair_d M p a b)
    (hq : KPair_d M q x y) (edge : Rd_entry_d p q F) (ne : x ≠ y) :
    M.mem a Q ∧ M.mem b Q ∧ Rd_entry_d a x F ∧ Rd_entry_d b y F := by
  obtain_dep ⟨s,t,single,pair,outer⟩ := hp
  obtain_dep ⟨v,w,single',pair',outer'⟩ := hq
  have unique {a x y} (hx : Rd_entry_d a x F) (hy : Rd_entry_d a y F) : x = y :=
    h.function.2.2 a (h.function.bound_l hx).1 x (h.function.bound_l hx).2
      y (h.function.bound_l hy).2 hx hy
  have vw : v ≠ w := by
    intro eq
    exact ne ((single' y).mp (eq.symm ▸ (pair' y).mpr (Or.inr rfl))).symm
  have no : ¬ Rd_entry_d s w F := by
    intro hs
    exact ne (unique (h.singleton_preimage_l ht single hs ((pair' x).mpr (Or.inl rfl)))
      (h.singleton_preimage_l ht single hs ((pair' y).mpr (Or.inr rfl))))
  have tw : Rd_entry_d t w F :=
    (h.pair_preimage_l ht outer edge ((outer' w).mpr (Or.inr rfl))).elim (fun hs => (no hs).elim) id
  have sv : Rd_entry_d s v F :=
    (h.pair_preimage_l ht outer edge ((outer' v).mpr (Or.inl rfl))).elim id (fun hv => (vw (unique hv tw)).elim)
  have ax := h.singleton_preimage_l ht single sv ((single' x).mpr rfl)
  have by' : Rd_entry_d b y F :=
    (h.pair_preimage_l ht pair tw ((pair' y).mpr (Or.inr rfl))).elim (fun ay => (ne (unique ax ay)).elim) id
  exact ⟨(h.function.bound_l ax).1,(h.function.bound_l by').1,ax,by'⟩

/-- 原对本来就在对角线上时，非空对角像也唯一回收原坐标。 -/
theorem diagonal_preimage_l (hE : Extensional M) {p q a x : M.Domain} (hp : KPair_d M p a a)
    (hq : KPair_d M q x x) (edge : Rd_entry_d p q F) : Rd_entry_d a x F := by
  obtain_dep ⟨s,t,single,pair,outer⟩ := hp
  have eq : s = t := hE.eq_of_same_members s t fun z =>
    (single z).trans ((pair z).trans ⟨fun e => e.elim id id,Or.inl⟩).symm
  subst t
  obtain_dep ⟨v,_,single',_,outer'⟩ := hq
  have sv := (h.pair_preimage_l ht outer edge ((outer' v).mpr (Or.inl rfl))).elim id id
  exact h.singleton_preimage_l ht single sv ((single' x).mpr rfl)

end Mc_map_d
end YesMetaZFC.SetTheory
end _merged_0_PairReflection

section _merged_1_NaturalBasis
/-! # 由常零与后继实数回收全部自然数

两张特殊实数图都在 KP 中实际构造。若满坍塌把它们仍解释为背景 ω 上的
常零与后继图，则原载体包含全部背景自然数，且逐点固定它们。
归纳性质为有界图公式，不把外部标准自然数归纳代入内部 ω。
-/
namespace YesMetaZFC.SetTheory
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}}

structure Mc_nat_d (ω z c s : M.Domain) : Prop where
  omega : M.IsOmega ω
  empty : ∀ x, ¬ M.mem x z
  constant : Fn0_d ω ω c
  constant_entry : ∀ n y, Rd_entry_d n y c ↔ M.mem n ω ∧ y = z
  successor : Fn0_d ω ω s
  successor_entry : ∀ n y, Rd_entry_d n y s ↔ M.mem n ω ∧ M.SuccessorOf y n

set_predicate mc_nat_native_d / mc_nat_m (ω z c s) in M satisfies mc_nat_native_sat_l :=
  ⟪Formula.satisfies_isOmega_iff(ω) ∧ Formula.satisfies_isEmpty_iff(z) ∧
    fn0_sat_l(ω, ω, c) ∧
    (∀ i, ∀ y, (rd_entry0_sat_l(i, y, c) ↔ i ∈ ω ∧ Formula.satisfies_extensionalEq_iff_eq(y, z))) ∧
    fn0_sat_l(ω, ω, s) ∧
    (∀ i, ∀ y, (rd_entry0_sat_l(i, y, s) ↔ i ∈ ω ∧ KP.succ0_sat_l(y, i)))⟫

theorem mc_nat_sat_l (hE : Extensional M) {n} (ρ : Env M n) (ω z c s : Term n) :
    Formula.satisfies ρ (mc_nat_m ω z c s) ↔ Mc_nat_d (ω.eval ρ) (z.eval ρ) (c.eval ρ) (s.eval ρ) := by
  simp only [mc_nat_m,Formula.satisfies_conj_iff,Formula.satisfies_isOmega_iff,Formula.satisfies_isEmpty_iff,
    fn0_sat_l hE,Formula.satisfies_forall_iff,Formula.satisfies_iff_iff,rd_entry0_sat_l hE,
    Formula.satisfies_mem_iff,Formula.satisfies_extensionalEq_iff_eq hE,KP.succ0_sat_l hE,
    Definitional.Term.eval_weaken]
  exact ⟨fun h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2⟩,
    fun h => ⟨h.omega,h.empty,h.constant,h.constant_entry,h.successor,h.successor_entry⟩⟩

theorem mc_nat_exists_l (hKP : M.Models KP) {ω : M.Domain} (hω : M.IsOmega ω) :
    ∃ z c s, Mc_nat_d ω z c s := by
  obtain_dep ⟨z,hz,hzω⟩ := hω.1.1
  let δ : Delta0BinarySchema 1 := { code := closedₛ Formula.extensionalEq .newest (.bound 2), delta0 := deltaₛ .atom _ _ _ }
  let ρ : Env M 1 := ⟨fun _ => z,fun _ => z⟩
  have zero n y : (S1_binary.of_delta0 δ).schema.denote ρ n y ↔ y = z :=
    (S1_binary.of_delta0_sat_l ..).trans (readₛ Formula.satisfies_extensionalEq_iff_eq hKP.1 ..)
  obtain_dep ⟨c,hc,ec⟩ := s1_function_l hKP (.of_delta0 δ) ρ ω ω
    (fun n _ => ⟨z,(zero n z).mpr rfl⟩)
    (fun n _ a b ha hb => ((zero n a).mp ha).trans ((zero n b).mp hb).symm)
    (fun n _ y hy => ((zero n y).mp hy).symm ▸ hzω)
  let ε : Delta0BinarySchema 0 := { code := closedₛ KP.succ0_m .newest (.bound 1), delta0 := deltaₛ KP.succ0_delta_l .. }
  let η : Env M 0 := ⟨Fin.elim0,fun _ => z⟩
  have succ n y : (S1_binary.of_delta0 ε).schema.denote η n y ↔ M.SuccessorOf y n :=
    (S1_binary.of_delta0_sat_l ..).trans (readₛ KP.succ0_sat_l hKP.1 ..)
  obtain_dep ⟨s,hs,es⟩ := s1_function_l hKP (.of_delta0 ε) η ω ω
    (fun n hn => (hω.1.2 n hn).imp fun y hy => (succ n y).mpr hy.1)
    (fun n _ a b ha hb => Structure.SuccessorOf.eq hKP.1 ((succ n a).mp ha) ((succ n b).mp hb))
    (fun n hn y hy => by
      obtain_dep ⟨v,hv,hvω⟩ := hω.1.2 n hn
      exact Structure.SuccessorOf.eq hKP.1 hv ((succ n y).mp hy) ▸ hvω)
  exact_pack ⟨z,c,s,hω,hz,hc,fun n y => (ec n y).trans (and_congr_right fun _ => zero n y),
    hs,fun n y => (es n y).trans (and_congr_right fun _ => succ n y)⟩

/-- 满成员映射在源序数上已单射，不要求它在整个载体上单射。 -/
theorem Mc_map_d.ordinal_injective_l (hKP : M.Models KP) {Q B F a b y : M.Domain}
    (h : Mc_map_d Q B F) (ha : M.IsOrdinal a) (hb : M.IsOrdinal b)
    (ea : Rd_entry_d a y F) (eb : Rd_entry_d b y F) : a = b := by
  rcases ha.trichotomy hKP.1 hb (KP.difference_exists_d hKP) (KP.intersection_exists_d hKP a b) with eq | lt | gt
  · exact hKP.1.eq_of_same_members a b eq
  · exact (KP.mem_irrefl_d hKP y ((h.member a b y y ea eb).mp lt)).elim
  · exact (KP.mem_irrefl_d hKP y ((h.member b a y y eb ea).mp gt)).elim

/-- 像图只需包含正确的常零边与后继边，便强制自然数支撑完整。 -/
theorem Mc_map_d.naturals_l (hKP : M.Models KP) {Q B F ω z c s C S : M.Domain}
    (h : Mc_map_d Q B F) (ht : M.TransitiveSet B)
    (basis : Mc_nat_d ω z c s) (ec : Rd_entry_d c C F) (es : Rd_entry_d s S F)
    (hc : ∀ n, M.mem n ω → Rd_entry_d n z C)
    (hs : ∀ n, M.mem n ω → ∀ v, M.SuccessorOf v n → Rd_entry_d n v S) :
    M.MemberSubset ω Q ∧ ∀ n, M.mem n ω → Rd_entry_d n n F := by
  have hω := basis.omega
  have lift {r R i j : M.Domain} (fr : Fn0_d ω ω r) (er : Rd_entry_d r R F)
      (ij : Rd_entry_d i j R) (ne : i ≠ j) :
      ∃ n m, Rd_entry_d n m r ∧ Rd_entry_d n i F ∧ Rd_entry_d m j F := by
    obtain_dep ⟨q,pair,hq⟩ := ij
    obtain_dep ⟨p,ep⟩ := h.onto q (ht R (h.function.bound_l er).2 q hq)
    have hp := (h.member p r q R ep er).mpr hq
    obtain_dep ⟨n,_,m,_,original⟩ := fr.1 p hp
    obtain_dep ⟨_,_,en,em⟩ := h.kpair_preimage_l ht original pair ep ne
    exact ⟨n,m,⟨p,original,hp⟩,en,em⟩
  have zero : Rd_entry_d z z F := by
    obtain_dep ⟨e,he,heω⟩ := hω.1.1
    have ez : e = z := hKP.1.eq_of_same_members e z (fun a => iff_of_false (he a) (basis.empty a))
    subst e
    obtain_dep ⟨one,ho,hoω⟩ := hω.1.2 z heω
    have ne : one ≠ z := fun eq => basis.empty z (eq ▸ ho.predecessor_mem)
    obtain_dep ⟨n,m,nm,_,em⟩ := lift basis.constant ec (hc one hoω) ne
    exact ((basis.constant_entry n m).mp nm).2 ▸ em
  let ρ : Env M 1 := ⟨fun _ => F,fun _ => F⟩
  let φ : Delta0UnarySchema 1 := { code := closedₛ rd_entry0_m .newest .newest (.bound 1), delta0 := deltaₛ rd_entry0_delta_l .. }
  have sat n : φ.toUnarySchema.denote ρ n ↔ Rd_entry_d n n F := readₛ rd_entry0_sat_l hKP.1 ..
  obtain_dep ⟨D,hd⟩ := KP.separation_exists_d hKP φ ρ ω
  have all : ∀ n, M.mem n ω → Rd_entry_d n n F := hω.induction _
    ⟨D,fun n => (hd n).trans (and_congr_right fun _ => sat n)⟩
    (fun e he => by
      have eq := hKP.1.eq_of_same_members e z (fun a => iff_of_false (he a) (basis.empty a))
      exact eq.symm ▸ zero)
    (fun n hn en v hv => by
      have ne : n ≠ v := fun eq => KP.mem_irrefl_d hKP v (eq ▸ hv.predecessor_mem)
      obtain_dep ⟨k,l,kl,ek,el⟩ := lift basis.successor es (hs n hn v hv) ne
      have hk := (basis.successor.bound_l kl).1
      have eq := h.ordinal_injective_l hKP (hω.members_areOrdinals hKP k hk) (hω.members_areOrdinals hKP n hn) ek en
      subst k
      have ev := Structure.SuccessorOf.eq hKP.1 ((basis.successor_entry n l).mp kl).2 hv
      exact ev ▸ el)
  exact ⟨fun n hn => (h.function.bound_l (all n hn)).1,all⟩

end YesMetaZFC.SetTheory
end _merged_1_NaturalBasis
