import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateDeltaCompile
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateProofCodeCover
import YesMetaZFC.Model.SetTheory.Internal.SigmaOneProgram

/-! # 相对 Σ₁ 公式的内部编译

先生成实际有界矩阵，再追加存在量词。统一编译所得的相对构造码求值式
可直接用于以内部 Σ₁ 语法定义的 Skolem 函数和第一投影。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

def Pr_compile_d {d} (ω n F r : M.Domain) (v : Fin d → M.Domain) (p : Formula 1 d) : Prop :=
  ∀ {c X A R E f} (hs : Spred_d I c X A R), M.TransitiveSet X → M.IsFunctionSpace I E ω X →
    M.mem f E → ∀ ρ : Env (smdl_structure_l I (R := R) hs.1.2.1) d,
      (∀ i, M.PairMember I (v i) (ρ.bound i).val f) →
      (Ssat_d I X R E F n r f ↔ Formula.satisfies ρ p)

theorem Pr_compile_d.sat_l (Z : M.Models ZF) {d ω a n F r} {v : Fin d → M.Domain} {p : Formula 1 d}
    (h : Pr_compile_d I ω n F r v p) (ha : Sformula_d I ω a n F r)
    {e X A R f} (hs : Spred_d I e X A R) (tr : M.TransitiveSet X)
    (hf : M.IsSetFunctionFromTo I f ω X) (ρ : Env (smdl_structure_l I (R := R) hs.1.2.1) d)
    (par : ∀ i, M.PairMember I (v i) (ρ.bound i).val f) :
    Satisfies_d I ω e a f ↔ Formula.satisfies ρ p := by
  obtain_dep ⟨E, hE⟩ := ZF.exists_functionSpace Z I ω X
  exact (satisfies_decode_l I Z.1 hs.1 ha hE).trans (h hs tr hE ((hE f).mpr hf) ρ par)

private theorem pr_s1_build_l (Z : M.Models ZF) {ω} (hw : M.IsOmega ω) {d}
    {p : Formula 1 d} (hp : Pr_sigma1_d p) (hc : p.FreeClosed) {σ n F T}
    (v : Fin d → M.Domain) (hσ : M.mem σ ω) (hv : ∀ i, M.mem (v i) σ)
    (hF : Sfm_d I ω n F) (hT : Sb_roots_d I F n T) :
    ∃ m G r U V, Sbuild_d I ω n F m G r ∧ Ss1_roots_d I G m U V ∧
      M.mem r V ∧ Pr_compile_d I ω m G r v p := by
  induction hp generalizing σ n F T with
  | bounded hp =>
    obtain ⟨q, hq⟩ := pr_delta_src_l I (ZF.modelsKP Z) hp hc
    obtain_dep ⟨m, G, r, U, g, hU, _, hr, h⟩ := sb_src_build_l I Z hw q v hσ hv hF hT
    exact ⟨m, G, r, U, U, g, ⟨hU, hU.1, fun _ h => .inl h⟩, hr,
      fun hs tr hE hf ρ hρ => (h hs tr hE hf _ hρ).trans (hq hs tr ρ)⟩
  | @existsE d p hp ih =>
    obtain_dep ⟨τ, hτ, hτω⟩ := hw.1.2 σ hσ
    have hV : ∀ i, M.mem (Fin.cases σ v i) τ :=
      Fin.cases hτ.predecessor_mem (fun i => (hτ (v i)).mpr (.inl (hv i)))
    have ne i : v i ≠ σ := fun eq => KP.mem_irrefl_d (ZF.modelsKP Z) σ (eq ▸ hv i)
    obtain_dep ⟨m, G, r, U, V, g, hUV, hr, h⟩ := ih hc (Fin.cases σ v) hτω hV hF hT
    obtain_dep ⟨l, H, W, b, hUW, hm, e⟩ := ss1_ex_build_l I Z hw g.program hUV hσ hr
    refine ⟨l, H, m, U, W, g.comp I b, hUW, hm, fun {c X A R E f} hs tr hE hf ρ hρ => ?_⟩
    obtain_dep ⟨J, hJ⟩ := seval_exists_l I Z X R E H b.program.2.1.1
    obtain_dep ⟨o, ho, op⟩ := e
    rw [ssat_exists_l I Z b.program hJ ho op hf, Formula.satisfies_exists_iff]
    have read {x a} (hx : M.mem x X) (ha : Senv_update_d I f σ x a) :
        Ssat_d I X R E H l r a ↔ Formula.satisfies (ρ.push ⟨x, hx⟩) p := by
      have par : ∀ i, M.PairMember I (Fin.cases σ v i) ((ρ.push ⟨x, hx⟩).bound i).val a :=
        Fin.cases ((ha.2 σ x).mpr (.inl ⟨rfl, rfl⟩)) (fun i => (ha.2 _ _).mpr (.inr ⟨ne i, hρ i⟩))
      exact (b.sat_l I Z g.program g.root X R E a).symm.trans
        (h hs tr hE ((hE a).mpr (ha.function_l I ((hE f).mp hf) hσ hx)) _ par)
    constructor
    · rintro ⟨x, a, hx, ha, sat⟩
      exact ⟨⟨x, hx⟩, (read hx ha).mp sat⟩
    · rintro ⟨x, sat⟩
      obtain_dep ⟨a, ha, _⟩ := senv_update_exists_l I Z ((hE f).mp hf) hσ x.property
      exact ⟨x.val, a, x.property, ha, (read x.property ha).mpr sat⟩

private theorem pr_num_slots_l (K : M.Models KP) (d : Nat) : ∃ v : Fin d → M.Domain, ∀ i, Num_d i.val (v i) := by
  induction d with
  | zero => exact ⟨Fin.elim0, fun i => i.elim0⟩
  | succ d ih =>
    obtain ⟨v, hv⟩ := ih
    obtain_dep ⟨n, hn⟩ := num_exists_l K d
    refine ⟨Fin.lastCases n v, fun i => Fin.lastCases ?_ (fun j => ?_) i⟩
    · simpa only [Fin.lastCases_last, Fin.val_last] using hn
    · simpa only [Fin.lastCases_castSucc, Fin.val_castSucc] using hv j

/-- 内部有界矩阵的标记和标准自由槽可以直接用于后续的证书编译。 -/
theorem pr_delta_code_l (Z : M.Models ZF) {ω} (hw : M.IsOmega ω) {d}
    {p : Formula 1 d} (hp : Pr_delta_d p) (hc : p.FreeClosed) :
    ∃ n F r T, ∃ v : Fin d → M.Domain, Sfm_d I ω n F ∧ Sb_roots_d I F n T ∧ M.mem r T ∧
      (∀ i, Num_d i.val (v i)) ∧ Pr_compile_d I ω n F r v p := by
  let K := ZF.modelsKP Z
  obtain ⟨v, hv⟩ := pr_num_slots_l K d
  obtain_dep ⟨σ, hσ⟩ := num_exists_l K d
  obtain_dep ⟨z, hF, hT⟩ := sb_empty_l I K hw
  obtain ⟨q, hq⟩ := pr_delta_src_l I K hp hc
  obtain_dep ⟨m, G, r, U, g, hU, _, hr, h⟩ := sb_src_build_l I Z hw q v (num_mem_l Z.1 hw hσ)
    (fun i => num_lt_l Z.1 (hv i) hσ i.isLt) hF hT
  exact ⟨m,G,r,U,v,g.program,hU,hr,hv,fun hs tr hE hf ρ args => (h hs tr hE hf _ args).trans (hq hs tr ρ)⟩

/-- 把闭于自由名字的相对 Σ₁ 公式编成单一内部码，参数使用原标准编号。 -/
theorem pr_s1_code_l (Z : M.Models ZF) {ω} (hw : M.IsOmega ω) {d}
    {p : Formula 1 d} (hp : Pr_sigma1_d p) (hc : p.FreeClosed) :
    ∃ a n F r, ∃ v : Fin d → M.Domain,
      Ss1_formula_d I ω a n F r ∧ (∀ i, Num_d i.val (v i)) ∧ Pr_compile_d I ω n F r v p := by
  let K := ZF.modelsKP Z
  obtain ⟨v, hv⟩ := pr_num_slots_l K d
  obtain_dep ⟨σ, hσ⟩ := num_exists_l K d
  obtain_dep ⟨o, hF, hT⟩ := sb_empty_l I K hw
  obtain_dep ⟨n, F, r, U, V, g, hUV, hr, h⟩ := pr_s1_build_l I Z hw hp hc v (num_mem_l Z.1 hw hσ)
    (fun i => num_lt_l Z.1 (hv i) hσ i.isLt) hF hT
  obtain_dep ⟨a, ha⟩ := I.total F r
  exact_pack ⟨a, n, F, r, v, ⟨⟨ha, g.program, g.root⟩, U, V, hUV, hr⟩, hv, h⟩

/-- 相对构造证书的求值由一个内部 Σ₁ 公式统一读取，变量零是值，变量一是构造码。 -/
theorem pr_pc_internal_l (Z : M.Models ZF) {ω} (hw : M.IsOmega ω) :
    ∃ a n F r u v, Ss1_formula_d I ω a n F r ∧ Num_d 0 u ∧ Num_d 1 v ∧
      ∀ {s C A R f b x}, Spred_d I s C A R → M.TransitiveSet C → Ra_closed_d A C →
        M.IsSetFunctionFromTo I f ω C → M.PairMember I v b f → M.PairMember I u x f →
        (Satisfies_d I ω s a f ↔ ∃ T, M.mem T C ∧ ∃ G k, Ra_pc_cert_d A G T ∧ Pc_at_d G k b x) := by
  obtain_dep ⟨a, n, F, r, v, ha, hv, h⟩ := pr_s1_code_l I Z hw pr_pc_sigma1_l pr_pc_closed_l
  refine ⟨a, n, F, r, v 0, v 1, ha, hv 0, hv 1, fun {s C A R f b x} hs tr cl hf hb hx => ?_⟩
  let y : {z // M.mem z C} := ⟨x, hf.output_mem_of_pairMember hx⟩
  let z : {z // M.mem z C} := ⟨b, hf.output_mem_of_pairMember hb⟩
  let ρ : Env (smdl_structure_l I (R := R) hs.1.2.1) 2 := ⟨Fin.cases y (fun _ => z), fun _ => y⟩
  have par : ∀ i, M.PairMember I (v i) (ρ.bound i).val f :=
    Fin.cases hx (Fin.cases hb (fun i => Fin.elim0 i))
  exact (h.sat_l I Z ha.1 hs tr hf ρ par).trans (pr_pc_sat_l I Z hs tr cl ρ)

end YesMetaZFC.SetTheory.InnerModel
