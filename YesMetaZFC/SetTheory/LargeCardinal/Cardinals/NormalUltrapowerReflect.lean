import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.NormalUltrapowerCover

/-! # 原正规测度的种子判据与公式反射

恒等函数的类具有恰好 J″κ 的前驱。给定任意原公式，地面分离实际形成
反射集合 C，而 Łoś 精确给出种子处成立当且仅当 C∈U。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)
local notation "I" => kp_pair_l (ZF.modelsKP hZF)

def Nu_identity_d {κ : M.Domain} (f : Nu_rep_m I κ) : Prop :=
  ∀ ξ, M.mem ξ κ → Rd_entry_d ξ ξ f.graph

theorem nu_identity_exists_l (κ : M.Domain) : ∃ f : Nu_rep_m I κ, Nu_identity_d hZF f := by
  let ρ : Env M 0 := ⟨Fin.elim0, fun _ => κ⟩
  obtain ⟨f, hf, graph⟩ := ZF.exists_setFunctionFromTo_of_denote hZF I BinarySchema.identityValue ρ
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
    obtain ⟨x, y, hx, hy, hxy⟩ := point ξ hξ
    exact s.function.2 ξ x ξ hx (id ξ (hU.1.1 A hA ξ hξ)) ▸
      c.function.2 ξ y C hy (hc ξ (hU.1.1 A hA ξ hξ)) ▸ hxy
  · exact fun h => ⟨C, h, fun ξ hξ => ⟨ξ, C, id ξ (sub ξ hξ), hc ξ (sub ξ hξ), hξ⟩⟩

end YesMetaZFC.SetTheory.LargeCardinal

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (hZFC : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l hZFC
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))
variable {κ U : M.Domain} (hU : FilterZF.Maximal_d (ℳ := M) κ U)
local notation "N" => nu_structure_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) (And.left hU) (ZFC.models_zf_l hZFC)

/-- 全部原公式、任意有限参数的真实反射集合与同一 U 的精确判定。 -/
theorem nu_reflect_l {n : Nat} (φ : Formula 1 (n+1)) (hφ : φ.FreeClosed)
    (ρ : Env M n) (η : Env (N) n)
    (images : ∀ i, Nu_image_d I hU.1 (ρ.bound i) (η.bound i))
    {s : Nu_rep_m I κ} (id : Nu_identity_d Z s) : ∃ C,
      (∀ ξ, M.mem ξ C ↔ M.mem ξ κ ∧ Formula.satisfies (ρ.push ξ) φ) ∧
      (Formula.satisfies (η.push (nu_class_l I hU.1 s)) φ ↔ M.mem C U) := by
  obtain ⟨C, cut⟩ := ZF.separation_exists_d Z (⟨closedₛ[hφ] φ⟩ : UnarySchema n) ρ κ
  have sep ξ : M.mem ξ C ↔ M.mem ξ κ ∧ Formula.satisfies (ρ.push ξ) φ :=
    (cut ξ).trans (and_congr_right fun _ => UnarySchema.read_open φ hφ ρ ξ)
  obtain ⟨r, hr⟩ := wt_collect_l (α := Nu_rep_m I κ)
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
  obtain ⟨C, sep, tr⟩ := nu_reflect_l hZFC hU φ (by simp -implicitDefEqProofs [φ]) ρ η (fun i => Fin.elim0 i) id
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
    obtain ⟨a, image⟩ := nu_image_total_l I hU.1 Z α
    exact ⟨a, (seed a).mpr ⟨α, hα, image⟩⟩
  · intro a ha
    obtain ⟨α, hα, image⟩ := (seed a).mp ha
    obtain ⟨β, hβ, hαβ⟩ := hκ.2.2 α hα
    obtain ⟨b, image'⟩ := nu_image_total_l I hU.1 Z β
    exact ⟨b, (seed b).mpr ⟨β, hβ, image'⟩, (nu_image_member_l I hU.1 hU.2.1 image image').mpr hαβ⟩

theorem nu_identity_omega_above_l {ω : M.Domain} (hω : M.IsOmega ω) (hωκ : M.mem ω κ)
    (hκ : M.IsOrdinal κ) (hn : Ed_nonprincipal_d U) (complete : Ed_complete_d κ κ U)
    (normal : Nm_normal_d κ U) {s : Nu_rep_m I κ} (id : Nu_identity_d Z s)
    {w : (N).Domain} (image : Nu_image_d I hU.1 ω w) :
    (N).IsOmega w ∧ (N).mem w (nu_class_l I hU.1 s) :=
  ⟨nu_image_omega_l hZFC hU hω image, (nu_identity_seed_l Z hκ hU hn complete normal id w).mpr ⟨ω, hωκ, image⟩⟩

end YesMetaZFC.SetTheory.LargeCardinal
