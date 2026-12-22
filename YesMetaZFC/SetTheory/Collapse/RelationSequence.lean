import YesMetaZFC.SetTheory.Collapse.RelationSyntax
import YesMetaZFC.Model.SetTheory.DependentChoice
import YesMetaZFC.SetTheory.InnerModel.Recursion.Composition

/-! # 内部良基性、下降序列与关系保持映射

良基性排除内部 ω 下降序列只用 ZF；反向使用原 DC 句子的实际解释。
所有序列均为模型内部的函数图，因而不要求模型外良基或 ω 标准。
-/
namespace YesMetaZFC.SetTheory
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}}

noncomputable def Wf_desc_d (R f : M.Domain) : Prop := ∀ i j x y, M.SuccessorOf j i →
  Rd_entry_d i x f → Rd_entry_d j y f → Rd_entry_d y x R

/-- 对一条实际下降图作内部归纳，保持由既有关系图编码的不变量。 -/
theoremₛ wf_desc_invariant_l (hZF : M.Models ZF) {ω C R f W H z x₀} (hω : M.IsOmega ω)
    (fn : Fn0_d ω C f) (desc : Wf_desc_d R f) (hz : ∀ x, ¬ M.mem x z)
    (h₀ : Rd_entry_d z x₀ f) (initial : Rd_entry_d x₀ H W)
    (closed : ∀ x y, M.mem x C → M.mem y C → Rd_entry_d x y R → Rd_entry_d y H W → Rd_entry_d x H W) :
    ∀ i x, Rd_entry_d i x f → Rd_entry_d x H W := by
  let ρ := envₛ[f, H, W]
  let φ : UnarySchema 3 := { code := closedₛ set! (x z y u) ⟪∀ v, ⌜rd_entry0_m⌝ₚ(x, v, z) →
    ⌜rd_entry0_m⌝ₚ(v, y, u)⟫ }
  have sat i : φ.denote ρ i ↔ ∀ x, Rd_entry_d i x f → Rd_entry_d x H W := by
    simp only [φ, schema_eval, Formula.satisfies_forall_iff, Formula.satisfies_imp_iff, rd_entry0_sat_l hZF.1]; rfl
  have all : ∀ i, M.mem i ω → φ.denote ρ i := by
    apply hω.induction (fun i => φ.denote ρ i) (ZF.separation_exists_d hZF φ ρ ω)
    · intro z' hz'
      have eq := hZF.1.eq_of_same_members z' z (fun x => iff_of_false (hz' x) (hz x))
      subst z'
      exact (sat z).mpr (fun x hx => (fn0_function_l (ZF.modelsKP hZF) fn).1.2 z x x₀ hx h₀ |>.symm ▸ initial)
    · intro i hi ih k hik
      apply (sat k).mpr
      intro x hkx
      chaseₛ [fn] at i as ⟨y, hy, hiy⟩
      balance [closed, ((sat i).mp ih y hiy), (fn.bound_l hkx).2, desc]
  chaseₛ

theoremₛ wf_no_desc_sep_l (hE : Extensional M) (sep : Sep_schema_d M) {ω X R f} (hω)
    (hw : Wf_rel_d X R) (hf : Fn0_d ω X f) : ¬ Wf_desc_d R f := by
  intro hd
  obtainₛ Y, spec := ⟪x ∈ X | ∃ i, rd_entry0_sat_l(i, x, f)⟫ via sep
  have hY x : M.mem x Y ↔ ∃ i, Rd_entry_d i x f := (spec x).trans
    ⟨And.right,fun ⟨i,e⟩ => ⟨(hf.bound_l e).2,i,e⟩⟩
  obtain_dep ⟨z, _, hzω⟩ := hω.1.1
  chaseₛ [hf] at z as ⟨x, _, hzx⟩
  obtain_dep ⟨a, ha, hm⟩ := hw Y (fun y hy => ((hY y).mp hy).elim fun _ hh => (hf.bound_l hh).2)
    ⟨x, (hY x).mpr ⟨z, hzx⟩⟩
  obtain ⟨i, hia⟩ := (hY a).mp ha
  obtain_dep ⟨j, hij, hjω⟩ := hω.1.2 i (hf.bound_l hia).1
  chaseₛ [hf] at j as ⟨b, _, hjb⟩
  exact hm b ((hY b).mpr ⟨j, hjb⟩) (hd i j a b hij hia hjb)

theoremₛ wf_no_desc_l (hZF) .. (hω hw hf) : ¬ Wf_desc_d R f :=
  wf_no_desc_sep_l hZF.1 (ZF.separates_l hZF) hω hw hf

theoremₛ wf_of_no_desc_l (hZF) {ω X R}
    (hDC : Dc_d (kp_pair_l (ZF.modelsKP hZF)) ω)
    (hn : ∀ f, Fn0_d ω X f → ¬ Wf_desc_d R f) : Wf_rel_d X R := by
  classical
  intro Y hY hne
  apply Classical.byContradiction
  intro hmin
  let I := kp_pair_l (ZF.modelsKP hZF)
  obtainₛ S, _rel, spec := ⟪x, y ∈ Y | Rd_entry_d(y, x, R)⟫ using I
  obtainₛ a from hne
  obtain_dep ⟨f, hf, _, hd⟩ := hDC Y S a ha (fun x hx => by
    have : ∃ y, M.mem y Y ∧ Rd_entry_d y x R := by
      apply Classical.byContradiction
      intro hh
      exact hmin ⟨x, hx, fun y hy hyx => hh ⟨y, hy, hyx⟩⟩
    balance [this.imp])
  exact hn f ((fn0_of_function_l (ZF.modelsKP hZF) hf).mono_target_l hY)
    (fun i j x y hij hx hy => ((spec x y).mp (hd i j x y hij hx hy)).2.2)

/-- 沿实际关系保持映射回拉良基性；无需单射，也无需选择。 -/
theoremₛ wf_of_map_l (hZF) {X R Y S f : M.Domain} (hw : Wf_rel_d Y S)
    (hf : Fn0_d X Y f)
    (he : ∀ a b x y, Rd_entry_d a b R → Rd_entry_d a x f → Rd_entry_d b y f → Rd_entry_d x y S) :
    Wf_rel_d X R := by
  intro B hB hne
  let I := kp_pair_l (ZF.modelsKP hZF)
  letₛ g := ⟪f ↾ B⟫ using I
  have fn := hg.isSetFunctionFromTo (fn0_function_l (ZF.modelsKP hZF) hf) hB
  letₛ C := ⟪ranₛ(g)⟫
  obtainₛ a from hne
  chaseₛ [fn] at a as ⟨x, _, hax⟩
  obtain_dep ⟨x, hx, hm⟩ := hw C (fun y hy => ((hC y).mp hy).elim fun _ hh => by chaseₛ)
    ⟨x, (hC x).mpr ⟨a, hax⟩⟩
  obtain ⟨a, hax⟩ := (hC x).mp hx
  refine ⟨a, by chaseₛ, fun b hb hba => ?_⟩
  chaseₛ [fn] at b as ⟨y, _, hby⟩
  exact hm y ((hC y).mpr ⟨b, hby⟩) (he b a y x hba ((hg.2 b y).mp hby).2 ((hg.2 a x).mp hax).2)

/-- 满射商的关系由任意代表读取时，商与代表关系具有相同的内部良基性。 -/
theoremₛ wf_quotient_l (hZF) {A P C S q} (hq : Fn0_d A C q)
    (hr : ∀ B, M.mem B C → ∃ x, Rd_entry_d x B q)
    (he : ∀ x y B D, Rd_entry_d x B q → Rd_entry_d y D q → (Rd_entry_d B D S ↔ Rd_entry_d x y P)) :
    Wf_rel_d C S ↔ Wf_rel_d A P := by
  refine ⟨fun hw => wf_of_map_l hZF hw hq (fun x y B D hxy hx hy => (he x y B D hx hy).mpr hxy),
    fun hw Y hY hne => ?_⟩
  obtainₛ B, spec := ⟪x ∈ A | ∃ D ∈ Y, Rd_entry_d(x, D, q)⟫
  obtainₛ D from hne
  obtainₛ x from hr D (hY D hD)
  obtain_dep ⟨a, ha, hm⟩ := hw B (fun x hx => ((spec x).mp hx).1)
    ⟨x, (spec x).mpr ⟨(hq.bound_l hx).1, D, hD, hx⟩⟩
  obtain_dep ⟨_, D, hDY, haD⟩ := (spec a).mp ha
  refine ⟨D, hDY, fun E hE hED => ?_⟩
  obtain ⟨b, hbE⟩ := hr E (hY E hE)
  exact hm b ((spec b).mpr ⟨(hq.bound_l hbE).1, E, hE, hbE⟩) ((he b a E D hbE haD).mp hED)

end YesMetaZFC.SetTheory
