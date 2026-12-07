import YesMetaZFC.Model.Forcing.Proper.Generic.Evaluation
import YesMetaZFC.Model.Forcing.Reflection.Criterion
import YesMetaZFC.Model.Forcing.Ground.Collapse
import YesMetaZFC.Model.Forcing.Functions.ValueIsomorphism
import YesMetaZFC.SetTheory.Notation.Predicate

/-! # 内部函数图的逐坐标名称装配

把地函数图中的 (i,s) 变为名称对 (check(i),s)，再赋予全部条件。
构造是原模型内唯一确定的集合运算，不枚举外部长度，也不选择泛型商类代表。
-/

namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u
variable (M : SetTheory.Structure.{u})

set_predicate Nseq_pair_d / nseq_pair_m (B b f i q) in M :=
  ⟪∃ s c, entry_sat_l(i, s, f) ∧ check_sat_l(b, i, c) ∧ nkpair_sat_l(B, c, s, q)⟫


set_predicate Nseq_d / nseq_m (B b f t) in M :=
  ⟪name_sat_l(B, t) ∧ (∀ q p, entry_sat_l(q, p, t) ↔ p ∈ B ∧ (∃ i, nseq_pair_sat_l(B, b, f, i, q)))⟫


/-- 任意实际函数图的名称值可逐项装配；不要求其定义域在外部有限。 -/
theorem nseq_exists_l (hZF : M.Models ZF) {B b f n X} (hb : M.mem b B)
    (hf : M.IsSetFunctionFromTo (kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))) f n X)
    (hs : ∀ i s, Entry_d M i s f → Name_d M B s) : ∃ t, Nseq_d M B b f t := by
  let ρ : Env M 3 := ((⟨fun _ => B, fun _ => B⟩ : Env M 1).push b).push f
  let φ : BinarySchema 3 := { code := closedₛ nseq_pair_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have hφ i q : φ.denote ρ i q ↔ Nseq_pair_d M B b f i q := readₛ nseq_pair_sat_l M hZF.1 _ _ _ _ _ _
  obtain ⟨T, hT⟩ := ZF.exists_functionalImage hZF φ ρ n (by
    intro i hi
    obtain_dep ⟨s, _, his⟩ := hf.2.2 i hi
    obtain_dep ⟨c, hc, _, _⟩ := zf_check_l M hZF hb i
    obtain_dep ⟨q, hq⟩ := nkpair_l M hZF B c s
    exact ⟨q, (hφ i q).mpr ⟨s, c, his, hc, hq⟩⟩) (by
    intro i q r hq hr
    obtain_dep ⟨s, c, his, hc, hq⟩ := (hφ i q).mp hq
    obtain_dep ⟨v, d, hiv, hd, hr⟩ := (hφ i r).mp hr
    have hvs := hf.1.2 i s v his hiv
    have hcd := check_unique_l M hZF.1 (check_ind_l M hZF) b i c d hc hd
    subst v d
    exact nkpair_unique_l M hZF.1 hq hr)
  have ht q : M.mem q T ↔ ∃ i, Nseq_pair_d M B b f i q := by
    rw [hT q]
    constructor
    · exact fun ⟨i, _, hi⟩ => ⟨i, (hφ i q).mp hi⟩
    · rintro ⟨i, hi⟩
      obtain_dep ⟨s, c, his, hc, hq⟩ := hi
      exact ⟨i, hf.input_mem_of_pairMember his, (hφ i q).mpr ⟨s, c, his, hc, hq⟩⟩
  have hn q (hq : M.mem q T) : Name_d M B q := by
    obtain_dep ⟨i, s, c, his, hc, hq⟩ := (ht q).mp hq
    exact nkpair_name_l M hZF (check_name_l M (check_range_l M hZF) hb hc) (hs i s his) hq
  obtain_dep ⟨t, htn⟩ := ng_name_exists_l M hZF B T
  refine ⟨t, htn.1, fun q p => (htn.2 q p).trans ?_⟩
  exact ⟨fun h => ⟨h.2.2, (ht q).mp h.1⟩, fun h => ⟨(ht q).mpr h.2, hn q ((ht q).mpr h.2), h.1⟩⟩

theorem nseq_unique_l (hE : Extensional M) {B b f s t}
    (hs : Nseq_d M B b f s) (ht : Nseq_d M B b f t) : s = t := by
  have rel {t} (ht : Name_d M B t) : ∀ p, M.mem p t → ∃ a b, KPair_d M p a b := by
    obtain_dep ⟨S, ht, hS⟩ := ht
    exact fun p hp => (hS t ht p hp).elim fun a h => h.elim fun b h => ⟨a, b, h.1⟩
  exact entry_ext_l M hE (rel hs.1) (rel ht.1) (fun q p => (hs.2 q p).trans (ht.2 q p).symm)

variable {M} {B R z : M.Domain} {U : M.Domain → Prop}
variable (O : Cond_order_d M B R z) (hZF : M.Models ZF) (hU : Generic_d M B R z U)
local_alias "E" => extension_l M hZF B R z U
include O hZF hU

/-- 装配名称的泛型值恰为逐坐标求值后的函数图。 -/
theorem nseq_value_l {b f t} {v : (E).Domain} (hb : M.mem b B) (ht : Nseq_d M B b f t)
    (hv : Qval_d M B R z U t v) (e : M.Domain → (E).Domain)
    (he : ∀ i c, Check_d M b i c → Qval_d M B R z U c (e i)) :
    (∀ p, p ∈ v → ∃ x y, KPair_d E p x y) ∧ ∀ x y, Entry_d E x y v ↔
      ∃ i s, Entry_d M i s f ∧ e i = x ∧ Qval_d M B R z U s y := by
  have members p : p ∈ v ↔ ∃ i s y, Entry_d M i s f ∧ Qval_d M B R z U s y ∧ KPair_d E p (e i) y := by
    rw [qval_mem_l O hZF hU hv]
    constructor
    · rintro ⟨q, r, hqr, _, hqp⟩
      obtain_dep ⟨_, i, s, c, his, hc, hq⟩ := (ht.2 q r).mp hqr
      obtain_dep ⟨ys, hy⟩ := name_value_l (R := R) (z := z) (U := U)
        (nkpair_components_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF)) hb (name_entry_l M ht.1 hqr).1 hq).2
      exact_pack ⟨i, s, ys, his, hy, nkpair_val_l O hZF hU hq (he i c hc) hy hqp⟩
    · rintro ⟨i, s, y, his, hy, hp⟩
      obtain_dep ⟨r, hr⟩ := hU.inhabited
      obtain_dep ⟨c, hc, _, _⟩ := zf_check_l M hZF hb i
      obtain_dep ⟨q, hq⟩ := nkpair_l M hZF B c s
      have hqr := (ht.2 q r).mpr ⟨(hU.proper r hr).1, i, s, c, his, hc, hq⟩
      obtain_dep ⟨p', hp'⟩ := name_value_l (R := R) (z := z) (U := U) (name_entry_l M ht.1 hqr).1
      have hEq := kpair_unique_l E (extension_ext_l O hZF hU) (nkpair_val_l O hZF hU hq (he i c hc) hy hp') hp
      exact ⟨q, r, hqr, hr, hEq ▸ hp'⟩
  refine ⟨fun p hp => (members p).mp hp |>.elim fun i h => h.elim fun _ h => h.elim fun y h => ⟨e i, y, h.2.2⟩, fun x y => ?_⟩
  constructor
  · rintro ⟨p, hp, hpv⟩
    obtain_dep ⟨i, s, y', his, hy, hp'⟩ := (members p).mp hpv
    obtain_dep ⟨hx, heq⟩ := kpair_injective_l E hp' hp
    exact ⟨i, s, his, hx, heq ▸ hy⟩
  · rintro ⟨i, s, his, rfl, hy⟩
    obtain_dep ⟨p, hp⟩ := (kpair_interpretation_l E (extension_ext_l O hZF hU) (internal_pair_l O hZF hU)).total (e i) y
    exact ⟨p, hp, (members p).mpr ⟨i, s, y, his, hy, hp⟩⟩

end YesMetaZFC.Model.Forcing.Internal

/-! ## 实际名称序列的同条件坐标读取

内部函数图的每个条目，在装配名称中以规范索引为输入；证明只需 ZF。
-/

namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u
variable {M : SetTheory.Structure.{u}} {B R z : M.Domain}

theorem nseq_entry_force_l (O : Cond_order_d M B R z) (hZF : M.Models ZF) {b f t i s c p}
    (hb : M.mem b B) (ht : Nseq_d M B b f t) (hic : Check_d M b i c)
    (hs : Name_d M B s) (his : Entry_d M i s f) (hp : Below_d M B R z p b) :
    Rel_force_d M B R z t p c s := by
  let ρ₀ : Env M 4 := (((⟨fun _ => B, fun _ => B⟩ : Env M 1).push R).push z).push b
  let ρ : Env M 10 := (((((ρ₀.push f).push t).push i).push s).push c).push p
  let φ : Formula 1 3 := entry_m (.bound 1) .newest (.bound 2)
  let e : Fin 3 → Term 10 := Fin.cases (.bound 2) (Fin.cases (.bound 1) (fun _ => .bound 4))
  let α : Formula 1 10 := .conj (.mem (.bound 6) (.bound 9))
    (.conj (below_m (.bound 9) (.bound 8) (.bound 7) .newest (.bound 6))
      (.conj (nseq_m (.bound 9) (.bound 6) (.bound 5) (.bound 4))
        (.conj (check_m (.bound 6) (.bound 3) (.bound 1)) (entry_m (.bound 3) (.bound 2) (.bound 5)))))
  have raw (N : SetTheory.Structure.{u}) (hE : Extensional N) (η : Env N 10) : Formula.satisfies η α ↔
      N.mem (η.bound 6) (η.bound 9) ∧ Below_d N (η.bound 9) (η.bound 8) (η.bound 7) (η.bound 0) (η.bound 6) ∧
      Nseq_d N (η.bound 9) (η.bound 6) (η.bound 5) (η.bound 4) ∧
      Check_d N (η.bound 6) (η.bound 3) (η.bound 1) ∧ Entry_d N (η.bound 3) (η.bound 2) (η.bound 5) := by
    simp only [α, Formula.satisfies_conj_iff, Formula.satisfies_mem_iff, below_sat_l N hE,
      nseq_sat_l N hE, check_sat_l N hE, entry_sat_l N hE]
    rfl
  have hh := forces_of_generics_l φ (entry_m_freeClosed _ _ _ rfl rfl rfl) α
    (by simp -implicitDefEqProofs [α, Definitional.Formula.FreeClosed]) e (.bound 9) (.bound 8) (.bound 7) .newest
    (Fin.cases rfl (Fin.cases rfl (fun _ => rfl))) rfl rfl rfl rfl
    (fun N hN η L _ _ _ ha U hU hpU ξ hξ => ?_) hZF ρ O
      (Fin.cases hs (Fin.cases (check_name_l M (check_range_l M hZF) hb hic) (fun _ => ht.1))) hp.1 hp.2.1
      ((raw M hZF.1 ρ).mpr ⟨hb, hp, ht, hic, his⟩)
  · exact (force_entry_l hZF.1 (⟨fun i => (e i).eval ρ, ρ.free⟩ : Env M 3)
      p (.bound 1) .newest (.bound 2)).mp hh
  · obtain_dep ⟨hb', hp', ht', hc', his'⟩ := (raw N hN.1 η).mp ha
    obtain_dep ⟨j, hv, _, _⟩ := check_map_l L hN hU (hU.upward _ _ hpU hb' hp'.2.2)
    have hci := qval_unique_l (hv _ _ hc') (hξ 1)
    exact (entry_sat_l _ (extension_ext_l L hN hU) ξ (.bound 1) .newest (.bound 2)).mpr
      (((nseq_value_l L hN hU hb' ht' (hξ 2) j hv).2 _ _).mpr ⟨_, _, his', hci, hξ 0⟩)

end YesMetaZFC.Model.Forcing.Internal
