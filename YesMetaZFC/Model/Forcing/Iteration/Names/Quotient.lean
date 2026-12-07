import YesMetaZFC.Model.Forcing.Iteration.Stage.Basic
import YesMetaZFC.Model.Forcing.Functions.Generic
import YesMetaZFC.SetTheory.Notation.Predicate

/-! # 任意阶段在指定前缀泛型下的旧条件名称

给 N 中的旧条件 r 的规范名称赋以 r↾α 为权重，得到真正的商条件集名称。
所有条件与名称均在原模型内取值；没有指定外部泛型或枚举 N。
-/

namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u
variable {M : SetTheory.Structure.{u}}

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Row_quot_d / row_quot_m (α B b D N K) in M using I :=
  ⟪name_sat_l(B, K) ∧ (∀ v a, entry_sat_l(v, a, K) ↔ a ∈ B ∧ (∃ r, r ∈ D ∧ r ∈ N ∧
    Formula.satisfies_isRestriction_iff(a, r, α) ∧ check_sat_l(b, r, v)))⟫


/-- 商条件名称由旧条件和前缀唯一确定，不需要选择名称或商代表。 -/
theorem row_quot_exists_l (hZF : M.Models ZF) {B b} (hb : M.mem b B) (α D N : M.Domain) :
    ∃ K, Row_quot_d (kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))) α B b D N K := by
  let I := kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))
  obtain_dep ⟨X, hX, hn⟩ := check_image_l hZF hb D
  let ρ : Env M 4 := (((⟨fun _ => α, fun _ => α⟩ : Env M 1).push b).push D).push N
  let φ : BinarySchema 4 := {
    code := closedₛ .existsE (.conj (.mem .newest (.bound 4)) (.conj (.mem .newest (.bound 3))
      (.conj (Formula.isRestriction kpair_convention_l (.bound 1) .newest (.bound 6))
        (check_m (.bound 5) .newest (.bound 2))))) }
  have hφ v a : φ.denote ρ v a ↔
      ∃ r, M.mem r D ∧ M.mem r N ∧ M.IsRestrictionOf I a r α ∧ Check_d M b r v := by
    simp only [schema_eval, φ, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
      Formula.satisfies_mem_iff, Formula.satisfies_isRestriction_iff I, check_sat_l M hZF.1]
    rfl
  obtain_dep ⟨K, hK, _, he⟩ := name_comp_l M hZF φ ρ B X hn
  refine ⟨K, hK, fun v a => (he v a).trans ?_⟩
  exact ⟨fun h => ⟨h.2.1, (hφ v a).mp h.2.2⟩, fun h =>
    ⟨(hX v).mpr (h.2.elim fun r h => ⟨r, h.1, h.2.2.2⟩),
      h.1, (hφ v a).mpr h.2⟩⟩

theorem row_quot_unique_l (hE : Extensional M) {I : kpair_convention_l.Interpretation M} {α B b D N K L}
    (hK : Row_quot_d I α B b D N K) (hL : Row_quot_d I α B b D N L) : K = L := by
  have rel {v} (hv : Name_d M B v) : ∀ x, M.mem x v → ∃ a b, KPair_d M x a b := by
    obtain_dep ⟨W, hv, hW⟩ := hv
    exact fun x hx => (hW v hv x hx).elim fun a h => h.elim fun b h => ⟨a, b, h.1⟩
  exact entry_ext_l M hE (rel hK.1) (rel hL.1) (fun v a => (hK.2 v a).trans (hL.2 v a).symm)

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Row_dec_d / row_dec_m (α B R b D N τ c r a v) in M using I :=
  ⟪r ∈ D ∧ r ∈ N ∧ a ∈ B ∧ Formula.satisfies_isRestriction_iff(a, r, α) ∧ check_sat_l(b, r, v) ∧
    below_sat_l(B, R, B, c, a) ∧ eq_force_sat_l(B, R, B, c, τ, v)⟫


/-- 任意阶段的商成员力迫直接给出稠密的旧条件决定分支。 -/
theorem row_quot_decide_l {I : kpair_convention_l.Interpretation M} {α B R b D N K τ p}
    (hK : Row_quot_d I α B b D N K) (hτ : Mem_force_d M B R B p τ K) :
    Dense_d M B R B (fun c => ∃ r a v, Row_dec_d I α B R b D N τ c r a v) p := by
  intro q hq
  obtain_dep ⟨c, v, a, hcq, hva, hca, he⟩ := hτ.2 q hq
  obtain_dep ⟨ha, r, hr, hrN, har, hv⟩ := (hK.2 v a).mp hva
  exact_pack ⟨c, hcq, r, a, v, hr, hrN, ha, har, hv, ⟨hcq.1, hcq.2.1, hca⟩, he⟩

/-- 旧条件的规范名称给出商条件名称的实际实例。 -/
theorem row_quot_check_l (hZF : M.Models ZF) {I : kpair_convention_l.Interpretation M} {α B R b D N K r a v p}
    (O : Cond_order_d M B R B) (hb : M.mem b B) (hK : Row_quot_d I α B b D N K)
    (hr : M.mem r D) (hrN : M.mem r N) (ha : M.mem a B) (har : M.IsRestrictionOf I a r α)
    (hv : Check_d M b r v) (hp : M.mem p B) (hpa : Entry_d M p a R) :
    Mem_force_d M B R B p v K :=
  mem_force_entry_l O hZF hp (check_name_l M (check_range_l M hZF) hb hv) ha
    ((hK.2 v a).mpr ⟨ha, r, hr, hrN, har, hv⟩) hpa

/-- 商条件名称被迫取值于每个包含 D∩N 的旧集合。 -/
theorem row_quot_subset_l (hZF : M.Models ZF) {I : kpair_convention_l.Interpretation M} {α B R b D N K X ν τ p}
    (O : Cond_order_d M B R B) (hb : M.mem b B) (hK : Row_quot_d I α B b D N K)
    (hX : ∀ r, M.mem r D → M.mem r N → M.mem r X)
    (hν : Check_d M b X ν) (hpb : Entry_d M p b R) (hτ : Mem_force_d M B R B p τ K) :
    Mem_force_d M B R B p τ ν := by
  refine ⟨hτ.1, fun q hq => ?_⟩
  obtain_dep ⟨r, t, a, hrq, hta, _, he⟩ := hτ.2 q hq
  obtain_dep ⟨_, s, hsD, hsN, _, hst⟩ := (hK.2 t a).mp hta
  have htb := (check_entry_l M hZF.1 (check_ind_l M hZF) (KP.exists_pair (ZF.modelsKP hZF)) hν t b).mpr
    ⟨rfl, s, hX s hsD hsN, hst⟩
  exact_pack ⟨r, t, b, hrq, htb, O.trans r p b hrq.1 hτ.1 hb (below_trans_l O hτ.1 hrq hq).2.2 hpb, he⟩

/-- 泛型值恰是 N 中前缀被该泛型接受的旧条件，没有额外条件混入。 -/
theorem row_quot_value_l (hZF : M.Models ZF) {I : kpair_convention_l.Interpretation M} {α B R b D N K U}
    (O : Cond_order_d M B R B) (hU : Generic_d M B R B U)
    (hK : Row_quot_d I α B b D N K)
    {Y : (extension_l M hZF B R B U).Domain} (hY : Qval_d M B R B U K Y)
    (e : M.Domain → (extension_l M hZF B R B U).Domain)
    (he : ∀ r v, Check_d M b r v → Qval_d M B R B U v (e r))
    (x : (extension_l M hZF B R B U).Domain) :
    x ∈ Y ↔ ∃ r a, M.mem r D ∧ M.mem r N ∧ M.IsRestrictionOf I a r α ∧ U a ∧ e r = x := by
  rw [qval_mem_l O hZF hU hY]
  constructor
  · rintro ⟨v, a, hva, ha, hv⟩
    obtain_dep ⟨_, r, hr, hrN, har, hrv⟩ := (hK.2 v a).mp hva
    exact_pack ⟨r, a, hr, hrN, har, ha, qval_unique_l (he r v hrv) hv⟩
  · rintro ⟨r, a, hr, hrN, har, ha, rfl⟩
    obtain_dep ⟨v, hv⟩ := check_exists_l M hZF.1 (check_ind_l M hZF) (check_ops_l M hZF) b r
    exact ⟨v, a, (hK.2 v a).mpr ⟨(hU.proper a ha).1, r, hr, hrN, har, hv⟩, ha, he r v hv⟩

/-- 真实后继表示反射任意已有追加的两个坐标及其成员力迫。 -/
theorem row_repr_decode_l (hZF : M.Models ZF) {α B R e A T t W C S D V r a s}
    (h : Row_stage_d M α B R e) (hStep : Two_step_d M B R B e A T W C S)
    (k : Row_repr_d M α t C S D V) (hr : M.mem r D) (ha : M.mem a B)
    (har : Row_append_d M α t a s r) :
    M.mem s W ∧ Mem_force_d M B R B a s A ∧ ∃ x, M.mem x C ∧ KPair_d M x a s := by
  obtain_dep ⟨x, hx, a', s', hxa, har'⟩ := (k.conditions r).mp hr
  have hh := (two_step_mem_l hStep hxa).mp hx
  obtain_dep ⟨he, hs⟩ := row_append_injective_l hZF.1 (KP.mem_irrefl_d (ZF.modelsKP hZF) α)
    (h.rows a ha) (h.rows a' hh.2.1.1) har har'
  subst a' s'
  exact ⟨hh.1, hh.2.2, x, hx, hxa⟩

end YesMetaZFC.Model.Forcing.Internal
