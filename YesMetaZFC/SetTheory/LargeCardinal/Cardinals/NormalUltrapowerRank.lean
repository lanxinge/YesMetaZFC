import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.NormalUltrapowerCover

section _merged_0_NormalUltrapowerReflect
/-! # 原正规测度的种子判据与公式反射

恒等函数的类具有恰好 J″κ 的前驱。给定任意原公式，地面分离实际形成
反射集合 C，而 Łoś 精确给出种子处成立当且仅当 C∈U。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)

noncomputable def Nu_identity_d {κ : M.Domain} (f : Nu_rep_m I κ) : Prop :=
  ∀ ξ, M.mem ξ κ → Rd_entry_d ξ ξ f.graph

theorem nu_identity_exists_l (κ : M.Domain) : ∃ f : Nu_rep_m I κ, Nu_identity_d hZF f := by
  let ρ : Env M 0 := ⟨Fin.elim0, fun _ => κ⟩
  obtain_dep ⟨f, hf, graph⟩ := ZF.exists_setFunctionFromTo_of_denote hZF I BinarySchema.identityValue ρ
    (source := κ) (target := κ)
    (fun ξ _ => ⟨ξ, (Formula.denote_identityValue_iff hZF.1 ρ ξ ξ).mpr rfl⟩)
    (fun ξ _ y z hy hz => ((Formula.denote_identityValue_iff hZF.1 ρ ξ y).mp hy).symm.trans
      ((Formula.denote_identityValue_iff hZF.1 ρ ξ z).mp hz))
    (fun ξ y hξ h => (Formula.denote_identityValue_iff hZF.1 ρ ξ y).mp h ▸ hξ)
  exact ⟨⟨f, hf.1, hf.2.1⟩, fun ξ hξ => (graph ξ ξ).mpr
    ⟨hξ, (Formula.denote_identityValue_iff hZF.1 ρ ξ ξ).mpr rfl⟩⟩

theorem nu_identity_seed_l {κ U : M.Domain} (hκ : M.IsOrdinal κ)
    (hU : FilterZF.Maximal_d (ℳ := M) κ U) (hn : Ed_nonprincipal_d U)
    (complete : Ed_complete_d κ κ U) (normal : Nm_normal_d κ U)
    {s : Nu_rep_m I κ} (id : Nu_identity_d hZF s) : ∀ q : Nu_raw_m I hU.1,
      nu_member_d I hU.1 q (nu_class_l I hU.1 s) ↔ ∃ x, M.mem x κ ∧ Nu_image_d I hU.1 x q := by
  have same ξ x (h : Rd_entry_d ξ x s.graph) : x = ξ :=
    s.function.2 ξ x ξ h (id ξ ((s.domain ξ).mpr ⟨x, h⟩))
  have injection : M.IsSetInjectionFromTo I s.graph κ κ :=
    ⟨⟨s.function, s.domain, fun ξ hξ => ⟨ξ, hξ, id ξ hξ⟩⟩,
      fun ξ η x hξ hη => (same ξ x hξ).symm.trans (same η x hη)⟩
  have seed : Nu_seed_d hZF κ s.graph s := by
    intro ξ y hy x
    rw [same ξ y hy]
    exact ⟨fun hx => ⟨hκ.transitive ξ ((s.domain ξ).mpr ⟨y, hy⟩) x hx, x,
      id x (hκ.transitive ξ ((s.domain ξ).mpr ⟨y, hy⟩) x hx), hx⟩,
      fun ⟨_, β, hb, hβ⟩ => same x β hb ▸ hβ⟩
  intro q
  refine Quotient.inductionOn q (fun f => ?_)
  change Nu_mem_d I U f s ↔ ∃ x, M.mem x κ ∧ Nu_image_d I hU.1 x (nu_class_l I hU.1 f)
  refine (nu_seed_member_l hZF hκ hU hn complete normal injection (fun _ h => h) seed f).trans ?_
  exact ⟨fun ⟨x, hx, c, hc, eq⟩ => ⟨x, hx, c, hc, ((nu_class_eq_l I hU.1 f c).mpr eq).symm⟩,
    fun ⟨x, hx, c, hc, eq⟩ => ⟨x, hx, c, hc, (nu_class_eq_l I hU.1 f c).mp eq.symm⟩⟩

theorem nu_seed_measure_l {κ U C : M.Domain} (hU : FilterZF.Maximal_d (ℳ := M) κ U)
    (sub : M.MemberSubset C κ) {s : Nu_rep_m I κ} (id : Nu_identity_d hZF s)
    {q : Nu_raw_m I hU.1} (image : Nu_image_d I hU.1 C q) :
    nu_member_d I hU.1 (nu_class_l I hU.1 s) q ↔ M.mem C U := by
  obtain ⟨c, hc, rfl⟩ := image
  constructor
  · rintro ⟨A, hA, point⟩
    apply hU.1.2.2.1 A C hA _ sub
    intro ξ hξ
    obtain_dep ⟨x, y, hx, hy, hxy⟩ := point ξ hξ
    exact s.function.2 ξ x ξ hx (id ξ (hU.1.1 A hA ξ hξ)) ▸
      c.function.2 ξ y C hy (hc ξ (hU.1.1 A hA ξ hξ)) ▸ hxy
  · exact fun h => ⟨C, h, fun ξ hξ => ⟨ξ, C, id ξ (sub ξ hξ), hc ξ (sub ξ hξ), hξ⟩⟩

end YesMetaZFC.SetTheory.LargeCardinal

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (hZFC : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l hZFC
local_alias "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))
variable {κ U : M.Domain} (hU : FilterZF.Maximal_d (ℳ := M) κ U)
local_alias "N" => nu_structure_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) (And.left hU) (ZFC.models_zf_l hZFC)

/-- 全部原公式、任意有限参数的真实反射集合与同一 U 的精确判定。 -/
theorem nu_reflect_l {n : Nat} (φ : Formula 1 (n+1)) (hφ : φ.FreeClosed)
    (ρ : Env M n) (η : Env (N) n)
    (images : ∀ i, Nu_image_d I hU.1 (ρ.bound i) (η.bound i))
    {s : Nu_rep_m I κ} (id : Nu_identity_d Z s) : ∃ C,
      (∀ ξ, M.mem ξ C ↔ M.mem ξ κ ∧ Formula.satisfies (ρ.push ξ) φ) ∧
      (Formula.satisfies (η.push (nu_class_l I hU.1 s)) φ ↔ M.mem C U) := by
  obtain_dep ⟨C, cut⟩ := ZF.separation_exists_d Z (⟨closedₛ[hφ] φ⟩ : UnarySchema n) ρ κ
  have sep ξ : M.mem ξ C ↔ M.mem ξ κ ∧ Formula.satisfies (ρ.push ξ) φ :=
    (cut ξ).trans (and_congr_right fun _ => UnarySchema.read_open φ hφ ρ ξ)
  obtain_dep ⟨r, hr⟩ := wt_collect_l (α := Nu_rep_m I κ)
    (P := fun i r => Nu_const_d I (ρ.bound i) r ∧ nu_class_l I hU.1 r = η.bound i) images
  obtain ⟨o⟩ := M.nonempty
  let ψ := source_core_l φ
  have hψ := source_core_closed_l φ hφ
  have point ξ (hξ : M.mem ξ κ) : Nu_point_d (ZF.modelsKP Z) ψ (Fin.cases s r) o ξ ↔
      Formula.satisfies (ρ.push ξ) φ := by
    apply (nu_point_decode_l Z ψ (Fin.cases s r) o ξ (Fin.cases ξ ρ.bound)
      (Fin.cases (id ξ hξ) (fun i => (hr i).1 ξ hξ))).trans
    exact (pure_closed_env_l ψ hψ (ρ := (⟨Fin.cases ξ ρ.bound, fun _ => o⟩ : Env M (n+1)))
      (η := ρ.push ξ) (funext (Fin.cases rfl (fun _ => rfl)))).trans (source_core_sat_l φ _)
  refine ⟨C, sep, ?_⟩
  apply (source_core_sat_l φ _).symm.trans
    ((nu_los_l hZFC hU ψ hψ (Fin.cases s r) (η.push (nu_class_l I hU.1 s))
      (Fin.cases rfl (fun i => (hr i).2.symm)) o).trans ?_)
  constructor
  · rintro ⟨A, hA, truth⟩
    exact hU.1.2.2.1 A C hA (fun ξ hξ => (sep ξ).mpr ⟨hU.1.1 A hA ξ hξ,
      (point ξ (hU.1.1 A hA ξ hξ)).mp (truth ξ hξ)⟩) (fun ξ hξ => ((sep ξ).mp hξ).1)
  · intro hC
    exact ⟨C, hC, fun ξ hξ => (point ξ ((sep ξ).mp hξ).1).mpr ((sep ξ).mp hξ).2⟩

/-- 自然数对象沿同一个常值关系像实际保持。 -/
theorem nu_image_omega_l {ω : M.Domain} (hω : M.IsOmega ω)
    {w : (N).Domain} (image : Nu_image_d I hU.1 ω w) : (N).IsOmega w := by
  let φ : Formula 1 1 := Formula.isOmega .newest
  have tr := nu_project_elementary_l hZFC hU φ (by simp -implicitDefEqProofs [φ])
    (⟨fun _ => ω, fun _ => ω⟩ : Env M 1) (⟨fun _ => w, fun _ => w⟩ : Env (N) 1) (fun _ => image)
  exact (Formula.satisfies_isOmega_iff ..).mp (tr.mpr ((Formula.satisfies_isOmega_iff ..).mpr hω))

theorem nu_identity_ordinal_l (hκ : M.IsOrdinal κ) {s : Nu_rep_m I κ} (id : Nu_identity_d Z s) :
    (N).IsOrdinal (nu_class_l I hU.1 s) := by
  let φ : Formula 1 1 := Formula.isOrdinal .newest
  let ρ : Env M 0 := ⟨Fin.elim0, fun _ => κ⟩
  let η : Env (N) 0 := ⟨Fin.elim0, fun _ => nu_class_l I hU.1 s⟩
  obtain_dep ⟨C, sep, tr⟩ := nu_reflect_l hZFC hU φ (by simp -implicitDefEqProofs [φ]) ρ η (fun i => Fin.elim0 i) id
  apply (Formula.satisfies_isOrdinal_iff ..).mp (tr.mpr ?_)
  exact hU.1.2.2.1 κ C hU.1.2.1 (fun ξ hξ => (sep ξ).mpr
    ⟨hξ, (Formula.satisfies_isOrdinal_iff ..).mpr (hκ.mem hξ)⟩) (fun ξ hξ => ((sep ξ).mp hξ).1)

/-- 源极限序数的恒等种子仍为极限；证据逐个由全部前驱方程产生。 -/
theorem nu_identity_limit_l (hκ : M.IsLimitOrdinal κ) (hn : Ed_nonprincipal_d U)
    (complete : Ed_complete_d κ κ U) (normal : Nm_normal_d κ U)
    {s : Nu_rep_m I κ} (id : Nu_identity_d Z s) : (N).IsLimitOrdinal (nu_class_l I hU.1 s) := by
  have seed := nu_identity_seed_l Z hκ.1 hU hn complete normal id
  refine ⟨nu_identity_ordinal_l hZFC hU hκ.1 id, ?_, ?_⟩
  · obtain ⟨α, hα⟩ := hκ.2.1
    obtain_dep ⟨a, image⟩ := nu_image_total_l I hU.1 Z α
    exact ⟨a, (seed a).mpr ⟨α, hα, image⟩⟩
  · intro a ha
    obtain_dep ⟨α, hα, image⟩ := (seed a).mp ha
    obtain_dep ⟨β, hβ, hαβ⟩ := hκ.2.2 α hα
    obtain_dep ⟨b, image'⟩ := nu_image_total_l I hU.1 Z β
    exact ⟨b, (seed b).mpr ⟨β, hβ, image'⟩, (nu_image_member_l I hU.1 hU.2.1 image image').mpr hαβ⟩

theorem nu_identity_omega_above_l {ω : M.Domain} (hω : M.IsOmega ω) (hωκ : M.mem ω κ)
    (hκ : M.IsOrdinal κ) (hn : Ed_nonprincipal_d U) (complete : Ed_complete_d κ κ U)
    (normal : Nm_normal_d κ U) {s : Nu_rep_m I κ} (id : Nu_identity_d Z s)
    {w : (N).Domain} (image : Nu_image_d I hU.1 ω w) :
    (N).IsOmega w ∧ (N).mem w (nu_class_l I hU.1 s) :=
  ⟨nu_image_omega_l hZFC hU hω image, (nu_identity_seed_l Z hκ hU hn complete normal id w).mpr ⟨ω, hωκ, image⟩⟩

end YesMetaZFC.SetTheory.LargeCardinal
end _merged_0_NormalUltrapowerReflect

section _merged_1_NormalUltrapowerRank
/-! # 恒等种子处的真实累积秩层

原 Vκ 历史给代表 ξ↦Vξ。若 f(ξ)∈Vξ，其实际秩回归；正规性固定这个秩，
完备性再固定小秩层中的值。故该代表正是已构造的 Vκ 副本，Łoś 遂识别
目标中的实际 V_[id]，不将秩层一致性当作额外参数。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (hZFC : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l hZFC
local_alias "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))
variable {ω κ U V : M.Domain} (hU : FilterZF.Maximal_d (ℳ := M) κ U)
local_alias "N" => nu_structure_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) (And.left hU) (ZFC.models_zf_l hZFC)
local_alias "NI" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l (nu_models_zfc_l hZFC hU)))

noncomputable def Nu_level_d (f : Nu_rep_m I κ) : Prop := ∀ ξ y, Rd_entry_d ξ y f.graph → V_d I ξ y

theorem nu_level_exists_l (rank : V_d I κ V) : ∃ f : Nu_rep_m I κ, Nu_level_d hZFC f := by
  obtain_dep ⟨F, hf, _⟩ := rank
  exact ⟨⟨F, hf.1.2.1, hf.1.2.2⟩, fun ξ y h =>
    hf.recursionValue_of_pairMember (((hf.1.2.2 ξ).mpr ⟨y, h⟩)) h⟩

theorem nu_level_rank_l {s r : Nu_rep_m I κ} (id : Nu_identity_d Z s) (levels : Nu_level_d hZFC r) :
    V_d NI (nu_class_l I hU.1 s) (nu_class_l I hU.1 r) := by
  let φ : Formula 1 2 := v_m kpair_convention_l (.bound 1) (.bound 0)
  let η : Env (N) 2 := ⟨Fin.cases (nu_class_l I hU.1 r) (fun _ => nu_class_l I hU.1 s), fun _ => nu_class_l I hU.1 s⟩
  let f : Fin 2 → Nu_rep_m I κ := Fin.cases r (fun _ => s)
  obtain ⟨o⟩ := M.nonempty
  apply (v_sat_l NI (nu_extensional_l hZFC hU) η (.bound 1) (.bound 0)).mp
  apply (source_core_sat_l φ η).mp
  apply (nu_los_l hZFC hU (source_core_l φ) (source_core_closed_l φ (v_m_freeClosed _ _ _ rfl rfl)) f η
    (Fin.cases rfl (fun _ => rfl)) o).mpr
  refine ⟨κ, hU.1.2.1, fun ξ hξ => ?_⟩
  obtain_dep ⟨y, hy⟩ := r.total_l I hξ
  refine ⟨Fin.cases y (fun _ => ξ), Fin.cases hy (fun _ => id ξ hξ), ?_⟩
  exact (source_core_sat_l φ _).mpr ((v_sat_l I Z.1 _ (.bound 1) (.bound 0)).mpr (levels ξ y hy))

variable (hω : M.IsOmega ω) (hωκ : M.mem ω κ) (hκ : M.IsOrdinal κ)
  (hn : Ed_nonprincipal_d U) (complete : Ed_complete_d κ κ U) (normal : Nm_normal_d κ U)
  (rank : V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) κ V)
include hU hω hωκ hκ hn complete normal rank

theorem nu_level_member_l {r : Nu_rep_m I κ} (levels : Nu_level_d hZFC r) (f : Nu_rep_m I κ) :
    Nu_mem_d I U f r ↔ ∃ x, M.mem x V ∧ ∃ c : Nu_rep_m I κ,
      Nu_const_d I x c ∧ Nu_eq_d I U f c := by
  have measurable : Measurable_d I κ :=
    ⟨ed_cardinal_l I Z hκ hU hn complete, ω, U, hω, hωκ, hU, hn, complete⟩
  have regular := measurable.regular_l I Z
  constructor
  · rintro ⟨A, hA, all⟩
    have total ξ (hξ : M.mem ξ A) : ∃ x α, Rd_entry_d ξ x f.graph ∧ Rk_d I x α ∧ M.mem α ξ := by
      obtain_dep ⟨x, y, hx, hy, hxy⟩ := all ξ hξ
      obtain ⟨α, ha⟩ := ZF.rk_exists_l I Z x
      exact ⟨x, α, hx, ha, (ZF.rk_mem_l I Z ha (levels ξ y hy)).mp hxy⟩
    let φ : BinarySchema 2 := {
      code := closedₛ .disj
        (.conj (.mem (.bound 1) (.bound 3)) (.existsE (.conj
          (rd_entry0_m (.bound 2) .newest (.bound 3)) (rk_m (𝒞 := kpair_convention_l) .newest (.bound 1)))))
        (.conj (.neg (.mem (.bound 1) (.bound 3))) (Formula.extensionalEq .newest (.bound 1))) }
    let ρ : Env M 2 := ⟨Fin.cases f.graph (fun _ => A), fun _ => κ⟩
    have read ξ α : φ.denote ρ ξ α ↔
        (M.mem ξ A ∧ ∃ x, Rd_entry_d ξ x f.graph ∧ Rk_d I x α) ∨ (¬M.mem ξ A ∧ α = ξ) := by
      simp only [φ, schema_eval, Formula.satisfies_disj_iff, Formula.satisfies_conj_iff,
        Formula.satisfies_mem_iff, Formula.satisfies_exists_iff, rd_entry0_sat_l Z.1,
        rk_sat_l I Z.1, Formula.satisfies_neg_iff, Formula.satisfies_extensionalEq_iff_eq Z.1]
      rfl
    obtain_dep ⟨g, hg, graph⟩ := ZF.exists_setFunctionFromTo_of_denote Z I φ ρ (source := κ) (target := κ)
      (fun ξ _ => by
        by_cases hξ : M.mem ξ A
        · obtain_dep ⟨x, α, hx, ha, _⟩ := total ξ hξ
          exact ⟨α, (read ξ α).mpr (.inl ⟨hξ, x, hx, ha⟩)⟩
        · exact ⟨ξ, (read ξ ξ).mpr (.inr ⟨hξ, rfl⟩)⟩)
      (fun ξ _ α β ha hb => by
        rcases (read ξ α).mp ha with ⟨_, x, hx, rx⟩ | ⟨out, eq⟩ <;>
          rcases (read ξ β).mp hb with ⟨_, y, hy, ry⟩ | ⟨out', eq'⟩
        · exact rk_unique_l I Z.1 rx ((f.function.2 ξ y x hy hx) ▸ ry)
        · contradiction
        · contradiction
        · exact eq.trans eq'.symm)
      (fun ξ α hξ ha => by
        rcases (read ξ α).mp ha with ⟨hξA, x, hx, rx⟩ | ⟨_, eq⟩
        · obtain_dep ⟨y, β, hy, ry, hβξ⟩ := total ξ hξA
          have eq := rk_unique_l I Z.1 ((f.function.2 ξ x y hx hy) ▸ rx) ry
          exact eq.symm ▸ hκ.transitive ξ hξ β hβξ
        · exact eq.symm ▸ hξ)
    have back ξ α (hξ : M.mem ξ A) (h : Rd_entry_d ξ α g) :
        ∃ x, Rd_entry_d ξ x f.graph ∧ Rk_d I x α :=
      ((read ξ α).mp ((graph ξ α).mp h).2).elim And.right (fun h => (h.1 hξ).elim)
    obtain_dep ⟨α, C, hα, hC, fiber⟩ := normal A g hA (fn0_of_function_l (ZF.modelsKP Z) hg)
      (fun ξ β hξ hb => by
        obtain_dep ⟨x, hx, rx⟩ := back ξ β hξ hb
        obtain_dep ⟨y, γ, hy, ry, hγξ⟩ := total ξ hξ
        exact (rk_unique_l I Z.1 ry ((f.function.2 ξ x y hx hy) ▸ rx)) ▸ hγξ)
    obtain_dep ⟨β, hβ, hαβ⟩ := regular.isLimitOrdinal.2.2 α hα
    obtain_dep ⟨W, hw⟩ := ZF.v_exists_l I Z (hκ.mem hβ)
    obtain_dep ⟨c, constant⟩ := nu_const_exists_l I Z (κ := κ) W
    have bounded : Nu_mem_d I U f c := by
      refine ⟨C, hC, fun ξ hξ => ?_⟩
      obtain ⟨hξA, hξα⟩ := (fiber ξ).mp hξ
      obtain_dep ⟨x, hx, rx⟩ := back ξ α hξA hξα
      exact ⟨x, W, hx, constant ξ (hU.1.1 C hC ξ hξ), (ZF.rk_mem_l I Z rx hw).mpr hαβ⟩
    obtain_dep ⟨μ, hμ, e, small⟩ := ZFC.inaccessible_level_small_l I hZFC hω hωκ regular
      (measurable.strong_limit_l I hZFC) hβ hw
    obtain_dep ⟨x, hx, d, hd, eq⟩ := (nu_small_member_l Z hU complete hμ small constant f).mp bounded
    exact ⟨x, v_transitive_l I rank W (ZF.v_mem_l I Z hw rank hβ) x hx, d, hd, eq⟩
  · rintro ⟨x, hx, c, constant, eq⟩
    obtain ⟨α, ha⟩ := ZF.rk_exists_l I Z x
    obtain_dep ⟨A, hA, tail⟩ := nu_tail_l Z hκ hU hn complete ((ZF.rk_mem_l I Z ha rank).mp hx)
    have member : Nu_mem_d I U c r := by
      refine ⟨A, hA, fun ξ hξ => ?_⟩
      obtain ⟨hξκ, hαξ⟩ := (tail ξ).mp hξ
      obtain_dep ⟨y, hy⟩ := r.total_l I hξκ
      exact ⟨x, y, constant ξ hξκ, hy, (ZF.rk_mem_l I Z ha (levels ξ y hy)).mpr hαξ⟩
    exact member.left_l I hU.1 (eq.symm_l I)

theorem nu_level_copy_l {r : Nu_rep_m I κ} (levels : Nu_level_d hZFC r) :
    Nu_copy_d hZFC hU V (nu_class_l I hU.1 r) := by
  intro q
  refine Quotient.inductionOn q (fun f => ?_)
  change Nu_mem_d I U f r ↔ ∃ x, M.mem x V ∧ Nu_image_d I hU.1 x (nu_class_l I hU.1 f)
  refine (nu_level_member_l hZFC hU hω hωκ hκ hn complete normal rank levels f).trans ?_
  exact ⟨fun ⟨x, hx, c, hc, eq⟩ => ⟨x, hx, c, hc, ((nu_class_eq_l I hU.1 f c).mpr eq).symm⟩,
    fun ⟨x, hx, c, hc, eq⟩ => ⟨x, hx, c, hc, (nu_class_eq_l I hU.1 f c).mp eq.symm⟩⟩

/-- 已构造的任何 Vκ 副本，确实是目标在恒等种子处的累积层。 -/
theorem nu_rank_identify_l {s : Nu_rep_m I κ} (id : Nu_identity_d Z s)
    {B : (N).Domain} (copy : Nu_copy_d hZFC hU V B) : V_d NI (nu_class_l I hU.1 s) B := by
  obtain_dep ⟨r, levels⟩ := nu_level_exists_l hZFC rank
  have eq := (nu_level_copy_l hZFC hU hω hωκ hκ hn complete normal rank levels).unique_l hZFC hU copy
  exact eq ▸ nu_level_rank_l hZFC hU id levels

end YesMetaZFC.SetTheory.LargeCardinal
end _merged_1_NormalUltrapowerRank
