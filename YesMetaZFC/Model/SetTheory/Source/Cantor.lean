import YesMetaZFC.Model.SetTheory.Internal.UniformizationSource
import YesMetaZFC.SetTheory.Card.CantorBernstein

/-! # 源内 Cantor–Bernstein 构造

在源内所有闭集之间取最小闭集，再分段使用给定单射及反向单射的逆关系。
证明只需源的全分离与有界图构造；不假定源满足 ZF，也不要求相对幂集。
-/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)

theoremₛ sc_cantor_bernstein_l {ω c X R A B f g} (hω : M.IsOmega ω)
    (hX : M.TransitiveSet X) (hm : Smem_d I c X R) (theory : Sc_theory_d I ω X R)
    (hA : M.mem A X) (hB : M.mem B X) (hfX : M.mem f X) (hgX : M.mem g X)
    (hf : M.IsSetInjectionFromTo I f A B) (hg : M.IsSetInjectionFromTo I g B A) :
    ∃ k, M.mem k X ∧ M.IsSetBijectionFromTo I k A B := by
  let closed (C : M.Domain) := M.IsCantorBernsteinClosed I f g A B C
  let ρ := envₛ[g, f, B, A]
  let φ : UnarySchema 4 := {
    code := closedₛ set! (x s z u v) ⟪(∀ w ∈ v, ¬ (∃ r ∈ u, ⌜rd_entry0_m⌝ₚ(r, w, s)) → w ∈ x) ∧
      ∀ w ∈ x, ∀ r ∈ u, ∀ y ∈ v, ⌜rd_entry0_m⌝ₚ(w, r, z) → ⌜rd_entry0_m⌝ₚ(r, y, s) → y ∈ x⟫ }
  have delta : YesMetaZFC.SetTheory.Definitional.Project.Formula.IsDelta0 φ.code.erase := by
    simp only [schema_read, φ]
    exact .conj (.forallMem _ (.imp (.neg (.existsMem _ (rd_entry0_delta_l ..))) (.mem ..)))
      (.forallMem _ (.forallMem _ (.forallMem _ (.imp (rd_entry0_delta_l ..) (.imp (rd_entry0_delta_l ..) (.mem ..))))))
  have cs D : φ.denote ρ D ↔ closed D := by
    simp only [φ, schema_eval, closed, Structure.IsCantorBernsteinClosed, Formula.satisfies_conj_iff,
      Formula.satisfies_forallMem_iff, Formula.satisfies_existsMem_iff, Formula.satisfies_imp_iff,
      Formula.satisfies_neg_iff, Formula.satisfies_mem_iff, rd_entry0_sat_l hZF.1]
    exact ⟨fun h => ⟨h.1, fun a b x ha hab hbx => h.2 a ha b (hf.1.output_mem_of_pairMember hab)
      x (hg.1.output_mem_of_pairMember hbx) hab hbx⟩,
      fun h => ⟨h.1, fun a ha b _ x _ hab hbx => h.2 a b x ha hab hbx⟩⟩
  let ne : Nonempty {a // M.mem a X} := ⟨⟨A, hA⟩⟩
  let N := rt_model_l X ne
  have params : ∀ i, M.mem (ρ.bound i) X := by rowₛ
  let η : Env N 4 := ⟨fun i => ⟨ρ.bound i, params i⟩, fun _ => ⟨A, hA⟩⟩
  let e : Fin 5 → Fin 6 := Fin.cases 0 (fun i => i.succ.succ)
  let ψ : UnarySchema 4 := {
    code := closedₛ .forallE (.imp (φ.code.erase.rename e) (.mem (.bound 1) .newest)) }
  have point (a D : N.Domain) : Formula.satisfies ((η.push a).push D) (φ.code.erase.rename e) ↔ closed D.val := by
    apply (Formula.satisfies_rename ..).trans
    refine Iff.trans ?_ ((UnarySchema.denote_iff φ ρ D.val).symm.trans (cs D.val))
    transferₛ via hX using [φ.code.closed]
  have read (a : N.Domain) : ψ.denote η a ↔ ∀ D, M.mem D X → closed D → M.mem a.val D := by
    simp only [ψ, schema_eval, Formula.satisfies_forall_iff, Formula.satisfies_imp_iff, point, Formula.satisfies_mem_iff]
    exact ⟨fun h D hd => h ⟨D, hd⟩, fun h D => h D.val D.property⟩
  obtain_dep ⟨C, hC, ca, spec⟩ := sc_separate_relative_l I hZF hω hX hm theory ne ψ η hA
  have members a : M.mem a C ↔ M.mem a A ∧ ∀ D, M.mem D X → closed D → M.mem a D := by
    constructor
    · intro ha
      exact ⟨ca a ha, (read ⟨a, hX C hC a ha⟩).mp ((spec ⟨a, hX C hC a ha⟩).mp ha).2⟩
    · rintro ⟨ha, h⟩
      exact (spec ⟨a, hX A hA a ha⟩).mpr ⟨ha, (read ⟨a, hX A hA a ha⟩).mpr h⟩
  have cc : closed C := by
    refine ⟨fun a ha no => (members a).mpr ⟨ha, fun D _ hd => hd.1 a ha no⟩, ?_⟩
    intro a b x ha hab hbx
    exact (members x).mpr ⟨by chaseₛ,
      fun D hd closed => closed.2 a b x (((members a).mp ha).2 D hd closed) hab hbx⟩
  -- 最小闭集还满足 C = 无反向原像的点 ∪ (g ∘ f)''C；只需源内这个具体候选集。
  let θ : UnarySchema 4 := {
    code := closedₛ set! (y w z u v) ⟪¬ (∃ x ∈ u, ⌜rd_entry0_m⌝ₚ(x, y, w)) ∨ ∃ x ∈ v, ∃ r ∈ u,
      ⌜rd_entry0_m⌝ₚ(x, r, z) ∧ ⌜rd_entry0_m⌝ₚ(r, y, w)⟫ }
  let ξ := envₛ[g, f, B, C]
  have ts x : θ.denote ξ x ↔ (¬ ∃ b, M.mem b B ∧ Rd_entry_d b x g) ∨
      ∃ a, M.mem a C ∧ ∃ b, M.mem b B ∧ Rd_entry_d a b f ∧ Rd_entry_d b x g := by
    simp only [θ, schema_eval, Formula.satisfies_disj_iff, Formula.satisfies_neg_iff,
      Formula.satisfies_existsMem_iff, Formula.satisfies_conj_iff, rd_entry0_sat_l hZF.1]; rfl
  obtain_dep ⟨D, hD, ds⟩ := sc_separate_source_l I hZF hω hX hm theory θ
    (by
      simp only [schema_read, θ]
      exact .disj (.neg (.existsMem _ (rd_entry0_delta_l ..))) (.existsMem _ (.existsMem _ (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..)))))
    ξ (by rowₛ) hA
  have dc x (hx : M.mem x D) : M.mem x C := by
    obtain_dep ⟨ha, h⟩ := (ds x).mp hx
    exact ((ts x).mp h).elim (cc.1 x ha) (fun ⟨a, ha, b, _, hab, hbx⟩ => cc.2 a b x ha hab hbx)
  have dd : closed D := by
    refine ⟨fun x hx no => (ds x).mpr ⟨hx, (ts x).mpr (Or.inl no)⟩, ?_⟩
    intro a b x ha hab hbx
    exact (ds x).mpr ⟨by chaseₛ,
      (ts x).mpr (Or.inr ⟨a, dc a ha, b, by chaseₛ, hab, hbx⟩)⟩
  let value a b := M.IsCantorBernsteinValue I f g C a b
  have unique a b d (hb : value a b) (hd : value a d) : b = d := by
    rcases hb with ⟨hc, hb⟩ | ⟨hc, hb⟩ <;> rcases hd with ⟨hc', hd⟩ | ⟨hc', hd⟩
    · balance [hf.1.1.2]
    · exact (hc' hc).elim
    · exact (hc hc').elim
    · balance [hg.2]
  let χ : BinarySchema 3 := {
    code := closedₛ set! (y x z u v) ⟪x ∈ z ∧ ⌜rd_entry0_m⌝ₚ(x, y, u) ∨ x ∉ z ∧ ⌜rd_entry0_m⌝ₚ(y, x, v)⟫ }
  let ζ := envₛ[C, f, g]
  have vs a b : χ.denote ζ a b ↔ value a b := by
    simp only [χ, schema_eval, value, Structure.IsCantorBernsteinValue,
      Formula.satisfies_disj_iff, Formula.satisfies_conj_iff, Formula.satisfies_mem_iff,
      Formula.satisfies_neg_iff, rd_entry0_sat_l hZF.1]; rfl
  obtain_dep ⟨k, hk, fn, select⟩ := sc_uniform_source_l hZF hω hX hm theory χ
    (by
      simp only [schema_read, χ]
      exact .disj (.conj (.mem ..) (rd_entry0_delta_l ..)) (.conj (.neg (.mem ..)) (rd_entry0_delta_l ..)))
    ζ (by rowₛ) hA hB (fun a ha => by
      classical
      by_cases hc : M.mem a C
      · chaseₛ [hf] at a as ⟨b, hb, hab⟩
        exact ⟨b, hb, (vs a b).mpr (Or.inl ⟨hc, hab⟩)⟩
      · have pre : ∃ b, M.mem b B ∧ Rd_entry_d b a g := Classical.byContradiction (fun no => hc (cc.1 a ha no))
        obtain_dep ⟨b, hb, hba⟩ := pre
        exact ⟨b, hb, (vs a b).mpr (Or.inr ⟨hc, hba⟩)⟩)
  have realize a b (ha : M.mem a A) (hv : value a b) : Rd_entry_d a b k := by
    chaseₛ
  refine ⟨k, hk, ⟨by balance [fn0_function_l] , ?_⟩, ?_⟩
  · intro a d b ha hd
    rcases (vs a b).mp (select a b ha) with ⟨hc, hab⟩ | ⟨hc, hba⟩ <;>
      rcases (vs d b).mp (select d b hd) with ⟨hc', hdb⟩ | ⟨hc', hbd⟩
    · balance [hf.2]
    · exact (hc' (cc.2 a b d hc hab hbd)).elim
    · exact (hc (cc.2 d b a hc' hdb hba)).elim
    · balance [hg.1.1.2]
  · intro b hb
    chaseₛ [hg] at b as ⟨a, ha, hba⟩
    classical
    by_cases hc : M.mem a C
    · obtain_dep ⟨_, h⟩ := (ds a).mp (((members a).mp hc).2 D hD dd)
      rcases (ts a).mp h with no | ⟨x, hx, b', _, hxb, hb'a⟩
      · exact (no ⟨b, hb, hba⟩).elim
      · have eq := hg.2 b' b a hb'a hba
        subst b'
        exact ⟨x, ca x hx, realize x b (ca x hx) (Or.inl ⟨hx, hxb⟩)⟩
    · exact ⟨a, ha, realize a b ha (Or.inr ⟨hc, hba⟩)⟩

end YesMetaZFC.SetTheory.Internal
