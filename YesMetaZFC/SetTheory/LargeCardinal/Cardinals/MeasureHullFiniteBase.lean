import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.MeasureHullEvaluation
import YesMetaZFC.Model.SetTheory.Source.Theory

/-! # 初等壳内有限构造的实际回拉

所有见证先在传递大环境中构造，再用完整初等性回拉。回拉保留大环境真值，
故有界公式的绝对性可直接读出真实配对和并集，不要求旧壳传递。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project Internal InnerModel
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

theorem mh_delta_witness_l (hZF : M.Models ZF) {ω c d H R X S : M.Domain}
    (hω : M.IsOmega ω) (ht : M.TransitiveSet H) (model : Smem_d I c H R)
    (sub : Ssub_d I c d H R X S) (elem : Selem_d I ω c d) {n}
    (φ : Delta0UnarySchema n) (ρ : Env M n) (hp : ∀ i, M.mem (ρ.bound i) X)
    {a : M.Domain} (ha : M.mem a H) (truth : φ.toUnarySchema.denote ρ a) :
    ∃ b, M.mem b X ∧ φ.toUnarySchema.denote ρ b := by
  obtain_dep ⟨e, he⟩ := sub.target.2.1
  let L := smdl_structure_l I (R := R) model.1.2.1
  let N := smdl_structure_l I (R := S) sub.target.2.1
  let σ : Env L n := ⟨fun i => ⟨ρ.bound i, sub.subset _ (hp i)⟩, fun _ => ⟨e, sub.subset e he⟩⟩
  let τ : Env N n := ⟨fun i => ⟨ρ.bound i, hp i⟩, fun _ => ⟨e, he⟩⟩
  have read (b : L.Domain) : φ.toUnarySchema.denote σ b ↔ φ.toUnarySchema.denote ρ b.val := by
    apply (UnarySchema.denote_iff φ.toUnarySchema σ b).trans
    apply Iff.trans _ (UnarySchema.denote_iff φ.toUnarySchema ρ b.val).symm
    exact (smem_delta_image_l I model ht φ.delta0 (σ.push b)).trans
      (Formula.closed_env_l φ.code.erase φ.code.closed (ρ := image_env_l Subtype.val (σ.push b)) (η := ρ.push b.val)
        (funext (Fin.cases rfl (fun _ => rfl))))
  obtain_dep ⟨b, hb⟩ := selem_witness_l I hZF hω sub elem φ.toUnarySchema σ τ (fun _ => rfl)
    ⟨⟨a, ha⟩, (read ⟨a, ha⟩).mpr truth⟩
  exact ⟨b.val, b.property, (read ⟨b.val, sub.subset b.val b.property⟩).mp hb⟩

end YesMetaZFC.SetTheory.LargeCardinal

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project Internal InnerModel
universe u
variable {M : Structure.{u}} (hZFC : M.Models ZFC)
local_alias "hZF" => ZFC.models_zf_l hZFC
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)

theorem mh_pair_l {ω χ c d H R X S a b : M.Domain}
    (hω : M.IsOmega ω) (hχ : M.IsRegularCardinal I χ) (hωχ : M.mem ω χ) (hH : H_d I χ H)
    (model : Smem_d I c H R) (sub : Ssub_d I c d H R X S) (elem : Selem_d I ω c d)
    (ha : M.mem a X) (hb : M.mem b X) : ∃ p, M.mem p X ∧ Pair_d M p a b := by
  obtain_dep ⟨p, hpH, hp⟩ := (sc_h_algebra_l hZFC hω hχ hωχ hH).pair a b (sub.subset a ha) (sub.subset b hb)
  let φ : Delta0UnarySchema 2 := { code := closedₛ pair0_m .newest (.bound 2) (.bound 1), delta0 := deltaₛ pair0_delta_l .. }
  let ρ : Env M 2 := ⟨Fin.cases b (fun _ => a), fun _ => a⟩
  have sat x : φ.denote ρ x ↔ Pair_d M x a b := readₛ pair0_sat_l hZF.1 ..
  obtain_dep ⟨q, hqX, hq⟩ := mh_delta_witness_l I hZF hω (ZF.h_transitive_l I hZF hH) model sub elem φ ρ
    (Fin.cases hb (fun _ => ha)) hpH ((sat p).mpr hp)
  exact ⟨q, hqX, (sat q).mp hq⟩

theorem mh_union_l {ω χ c d H R X S a : M.Domain}
    (hω : M.IsOmega ω) (hχ : M.IsRegularCardinal I χ) (hωχ : M.mem ω χ) (hH : H_d I χ H)
    (model : Smem_d I c H R) (sub : Ssub_d I c d H R X S) (elem : Selem_d I ω c d)
    (ha : M.mem a X) : ∃ p, M.mem p X ∧ M.IsUnionOf p a := by
  obtain_dep ⟨p, hpH, hp⟩ := (sc_h_algebra_l hZFC hω hχ hωχ hH).union a (sub.subset a ha)
  let φ : Delta0UnarySchema 1 := {
    code := closedₛ rd_graph_m .union (.bound 1) (.bound 1) (.bound 1) .newest
    delta0 := deltaₛ rd_graph_delta_l .. }
  let ρ : Env M 1 := ⟨fun _ => a, fun _ => a⟩
  have read q : φ.toUnarySchema.denote ρ q ↔ M.IsUnionOf q a :=
    readₛ rd_graph_sat_l (ZF.modelsKP hZF) (ρ.push q) .union (.bound 1) (.bound 1) (.bound 1) .newest
  obtain_dep ⟨q, hqX, hq⟩ := mh_delta_witness_l I hZF hω (ZF.h_transitive_l I hZF hH) model sub elem φ ρ
    (fun _ => ha) hpH ((read p).mpr hp)
  exact ⟨q, hqX, (read q).mp hq⟩

theorem mh_insert_l {ω χ c d H R X S A a : M.Domain}
    (hω : M.IsOmega ω) (hχ : M.IsRegularCardinal I χ) (hωχ : M.mem ω χ) (hH : H_d I χ H)
    (model : Smem_d I c H R) (sub : Ssub_d I c d H R X S) (elem : Selem_d I ω c d)
    (hA : M.mem A X) (ha : M.mem a X) :
    ∃ B, M.mem B X ∧ ∀ x, M.mem x B ↔ M.mem x A ∨ x = a := by
  obtain_dep ⟨T, hT, ht⟩ := mh_pair_l hZFC hω hχ hωχ hH model sub elem ha ha
  obtain_dep ⟨P, hP, hp⟩ := mh_pair_l hZFC hω hχ hωχ hH model sub elem hA hT
  obtain_dep ⟨B, hB, hb⟩ := mh_union_l hZFC hω hχ hωχ hH model sub elem hP
  refine ⟨B, hB, fun x => (hb x).trans ?_⟩
  constructor
  · rintro ⟨t, htP, hx⟩
    rcases (hp t).mp htP with rfl | rfl
    · exact Or.inl hx
    · exact Or.inr (((ht x).mp hx).elim id id)
  · rintro (hx | rfl)
    · exact ⟨A, (hp A).mpr (Or.inl rfl), hx⟩
    · exact ⟨T, (hp T).mpr (Or.inr rfl), (ht x).mpr (Or.inl rfl)⟩

theorem mh_kpair_l {ω χ c d H R X S a b : M.Domain}
    (hω : M.IsOmega ω) (hχ : M.IsRegularCardinal I χ) (hωχ : M.mem ω χ) (hH : H_d I χ H)
    (model : Smem_d I c H R) (sub : Ssub_d I c d H R X S) (elem : Selem_d I ω c d)
    (ha : M.mem a X) (hb : M.mem b X) : ∃ p, M.mem p X ∧ KPair_d M p a b := by
  obtain_dep ⟨s, hsX, hs⟩ := mh_pair_l hZFC hω hχ hωχ hH model sub elem ha ha
  obtain_dep ⟨t, htX, ht⟩ := mh_pair_l hZFC hω hχ hωχ hH model sub elem ha hb
  obtain_dep ⟨p, hpX, hp⟩ := mh_pair_l hZFC hω hχ hωχ hH model sub elem hsX htX
  exact_pack ⟨p, hpX, s, t, (fun x => (hs x).trans ⟨fun hx => hx.elim id id, Or.inl⟩), ht, hp⟩

theorem mh_empty_mem_l {ω χ c d H R X S e : M.Domain}
    (hω : M.IsOmega ω) (hχ : M.IsLimitOrdinal χ) (hH : H_d I χ H)
    (model : Smem_d I c H R) (sub : Ssub_d I c d H R X S) (elem : Selem_d I ω c d)
    (he : ∀ x, ¬ M.mem x e) : M.mem e X := by
  obtain_dep ⟨a, ha⟩ := sub.target.2.1
  have heH := ZF.h_subsets_l I hZF hχ hH (sub.subset a ha) e (fun x hx => (he x hx).elim)
  let φ : Delta0UnarySchema 0 := { code := closedₛ Formula.forallMem .newest .falsum, delta0 := deltaₛ .forallMem _ .falsum }
  let ρ : Env M 0 := ⟨Fin.elim0, fun _ => a⟩
  have read b : φ.toUnarySchema.denote ρ b ↔ ∀ x, ¬ M.mem x b := by
    simp only [φ, schema_eval, Formula.satisfies_forallMem_iff, Formula.satisfies_falsum_iff]
    rfl
  obtain_dep ⟨b, hbX, hb⟩ := mh_delta_witness_l I hZF hω (ZF.h_transitive_l I hZF hH) model sub elem φ ρ
    (fun i => Fin.elim0 i) heH ((read e).mpr he)
  have eq := hZF.1.eq_of_same_members b e fun x => iff_of_false ((read b).mp hb x) (he x)
  exact eq ▸ hbX

end YesMetaZFC.SetTheory.LargeCardinal
