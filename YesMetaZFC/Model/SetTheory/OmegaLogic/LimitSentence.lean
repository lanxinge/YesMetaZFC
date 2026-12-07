import YesMetaZFC.Model.SetTheory.OmegaLogic.Rank
import YesMetaZFC.Model.SetTheory.Internal.FiniteSource
import YesMetaZFC.Model.SetTheory.Internal.TruthImage

/-! # 秩层无最大隶属元素的闭句

对非空秩层，这条句子等价于层高为极限序数。固定五条内部指令，
各条指令沿规范地模型嵌入保持，所以两侧读取的是同一个闭句代码。
-/
namespace YesMetaZFC.SetTheory.OmegaLogic
open Definitional.Project Internal InnerModel Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

private noncomputable def Ol_line_d (k : Nat) (F r i j : M.Domain) : Prop :=
  ∃ c, M.PairMember I r c F ∧ Sop_d I k c i j

noncomputable def Ol_limit_code_d (ω a : M.Domain) : Prop :=
  ∃ m F r₀ r₁ r₂ r₃ r₄ i j, Sformula_d I ω a m F r₄ ∧ M.mem i ω ∧ M.mem j ω ∧ i ≠ j ∧
    Ol_line_d I 0 F r₀ i j ∧ Ol_line_d I 3 F r₁ j r₀ ∧ Ol_line_d I 2 F r₂ r₁ r₁ ∧
    Ol_line_d I 3 F r₃ i r₂ ∧ Ol_line_d I 2 F r₄ r₃ r₃

private theorem ol_line_keep_l {ω n F m G k r i j : M.Domain} {tag : Nat}
    (h : Sbuild_d I ω n F m G k) (row : Ol_line_d I tag F r i j) : Ol_line_d I tag G r i j :=
  row.imp (fun c h₂ => ⟨((h.cut.2 r c).mp h₂.1).2, h₂.2⟩)

private theorem ol_line_exists_l (hZF : M.Models ZF) {ω m F i r : M.Domain}
    (hω : M.IsOmega ω) (hF : Sfm_d I ω m F) (hi : M.mem i ω) (hr : M.mem r m) :
    ∃ n G, Sbuild_d I ω m F n G m ∧ Ol_line_d I 3 G m i r := by
  obtain_dep ⟨c, hc⟩ := sop_exists_l I (ZF.modelsKP hZF) 3 i r
  obtain_dep ⟨n, G, h, hrow⟩ := sfm_node_build_l I hZF hω hF (Or.inr (Or.inr (Or.inr ⟨i, r, hc, hi, hr⟩)))
  exact_pack ⟨n, G, h, c, hrow, hc⟩

private theorem ol_line_neg_l (hZF : M.Models ZF) {ω m F r : M.Domain}
    (hω : M.IsOmega ω) (hF : Sfm_d I ω m F) (hr : M.mem r m) :
    ∃ n G, Sbuild_d I ω m F n G m ∧ Ol_line_d I 2 G m r r := by
  obtain_dep ⟨c, hc⟩ := sop_exists_l I (ZF.modelsKP hZF) 2 r r
  obtain_dep ⟨n, G, h, hrow⟩ := sfm_node_build_l I hZF hω hF (Or.inr (Or.inr (Or.inl ⟨r, r, hc, hr, hr⟩)))
  exact_pack ⟨n, G, h, c, hrow, hc⟩

theorem ol_limit_code_l (hZF : M.Models ZF) {ω : M.Domain} (hω : M.IsOmega ω) :
    ∃ a, Ol_limit_code_d I ω a := by
  obtain_dep ⟨i, empty, hi⟩ := hω.1.1
  obtain_dep ⟨j, step, hj⟩ := hω.1.2 i hi
  have ne : i ≠ j := fun e => empty i (e.symm ▸ step.predecessor_mem)
  have hF : Sfm_d I ω i i := ⟨hi, Structure.IsSequenceOfLength.empty I empty,
    fun _ _ h => h.elim fun p hp => (empty p hp.2).elim⟩
  obtain_dep ⟨c, hc⟩ := sop_exists_l I (ZF.modelsKP hZF) 0 i j
  obtain_dep ⟨n₁, F₁, h₁, p₀⟩ := sfm_node_build_l I hZF hω hF (Or.inl ⟨i, j, hc, hi, hj⟩)
  obtain_dep ⟨n₂, F₂, h₂, p₁⟩ := ol_line_exists_l I hZF hω h₁.program hj h₁.root
  obtain_dep ⟨n₃, F₃, h₃, p₂⟩ := ol_line_neg_l I hZF hω h₂.program h₂.root
  obtain_dep ⟨n₄, F₄, h₄, p₃⟩ := ol_line_exists_l I hZF hω h₃.program hi h₃.root
  obtain_dep ⟨m, F, h₅, p₄⟩ := ol_line_neg_l I hZF hω h₄.program h₄.root
  obtain_dep ⟨a, ha⟩ := I.total F n₄
  exact_pack ⟨a, m, F, i, n₁, n₂, n₃, n₄, i, j, ⟨ha, h₅.program, h₅.root⟩, hi, hj, ne,
    ol_line_keep_l I (((h₂.comp I h₃).comp I h₄).comp I h₅) ⟨c, p₀, hc⟩,
    ol_line_keep_l I ((h₃.comp I h₄).comp I h₅) p₁,
    ol_line_keep_l I (h₄.comp I h₅) p₂, ol_line_keep_l I h₅ p₃, p₄⟩

theorem ol_limit_code_image_l {N : Structure.{v}} (hZF : M.Models ZF) (hN : N.Models ZF)
    (e : M.Domain → N.Domain) (inj : Function.Injective e)
    (full : ∀ a y, N.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    {ω a} (hω : M.IsOmega ω) (hw : N.IsOmega (e ω))
    (code : Ol_limit_code_d (kp_pair_l (ZF.modelsKP hZF)) ω a) :
    Ol_limit_code_d (kp_pair_l (ZF.modelsKP hN)) (e ω) (e a) := by
  obtain_dep ⟨m, F, r₀, r₁, r₂, r₃, r₄, i, j, ⟨code, prog, root⟩, hi, hj, ne, p₀, p₁, p₂, p₃, p₄⟩ := code
  have mem := @image_member_l M N e inj full
  have line k r i j (h : Ol_line_d (kp_pair_l (ZF.modelsKP hZF)) k F r i j) :
      Ol_line_d (kp_pair_l (ZF.modelsKP hN)) k (e F) (e r) (e i) (e j) := by
    obtain_dep ⟨c, hc, hr⟩ := h
    exact ⟨e c, (image_entry_iff_l e inj full (KP.exists_pair (ZF.modelsKP hZF)) hN.1 r c F).mp hc,
      (image_sop_l e inj full (ZF.modelsKP hZF) (ZF.modelsKP hN) k c i j).mp hr⟩
  exact_pack ⟨e m, e F, e r₀, e r₁, e r₂, e r₃, e r₄, e i, e j,
    ⟨image_kpair_l e full code, (image_sfm_l e inj full hZF hN hω hw).mp prog, mem.mpr root⟩,
    mem.mpr hi, mem.mpr hj, fun eq => ne (inj eq), line _ _ _ _ p₀, line _ _ _ _ p₁,
    line _ _ _ _ p₂, line _ _ _ _ p₃, line _ _ _ _ p₄⟩

private theorem ol_limit_code_read_l (hZF : M.Models ZF) {ω X c R E a : M.Domain}
    (hX : Smem_d I c X R) (hE : M.IsFunctionSpace I E ω X) (code : Ol_limit_code_d I ω a) :
    (∃ m F r, Sformula_d I ω a m F r) ∧ ∀ f, M.mem f E →
      (Satisfies_d I ω c a f ↔ ∀ x, M.mem x X → ∃ y, M.mem y X ∧ M.mem x y) := by
  obtain_dep ⟨m, F, r₀, r₁, r₂, r₃, r₄, i, j, code, hi, hj, ne,
    ⟨c₀, p₀, h₀⟩, ⟨c₁, p₁, h₁⟩, ⟨c₂, p₂, h₂⟩, ⟨c₃, p₃, h₃⟩, ⟨c₄, p₄, h₄⟩⟩ := code
  obtain_dep ⟨H, hH⟩ := seval_exists_l I hZF X R E F code.2.1.2.1.1
  have neg {p c r f} (hp : M.PairMember I p c F) (tag : Sop_d I 2 c r r) (hf : M.mem f E) :
      Ssat_d I X R E F m p f ↔ ¬ Ssat_d I X R E F m r f :=
    (ssat_nor_l I hZF code.2.1 hH hp tag hf).trans (not_congr ⟨fun h => h.elim id id, Or.inl⟩)
  have find f x (hf : M.mem f E) (hx : M.mem x X) (ix : M.PairMember I i x f) :
      Ssat_d I X R E F m r₁ f ↔ ∃ y, M.mem y X ∧ M.mem x y := by
    rw [ssat_exists_l I hZF code.2.1 hH p₁ h₁ hf]
    have read {y g} (hy : M.mem y X) (up : Senv_update_d I f j y g) :
        Ssat_d I X R E F m r₀ g ↔ M.mem x y :=
      (ssat_rel_l I hZF code.2.1 hH p₀ h₀ hE ((hE g).mpr (up.function_l I ((hE f).mp hf) hj hy))
        ((up.2 i x).mpr (Or.inr ⟨ne, ix⟩)) ((up.2 j y).mpr (Or.inl ⟨rfl, rfl⟩))).trans
        ((hX.2 x y).trans (by simp only [hx, hy, true_and]))
    constructor
    · rintro ⟨y, g, hy, up, h⟩
      exact ⟨y, hy, (read hy up).mp h⟩
    · rintro ⟨y, hy, h⟩
      obtain_dep ⟨g, up, _⟩ := senv_update_exists_l I hZF ((hE f).mp hf) hj hy
      exact ⟨y, g, hy, up, (read hy up).mpr h⟩
  refine ⟨⟨m, F, r₄, code⟩, fun f hf => ?_⟩
  rw [satisfies_decode_l I hZF.1 hX.1 code hE, neg p₄ h₄ hf, ssat_exists_l I hZF code.2.1 hH p₃ h₃ hf]
  have read {x g} (hx : M.mem x X) (up : Senv_update_d I f i x g) :
      Ssat_d I X R E F m r₂ g ↔ ¬ ∃ y, M.mem y X ∧ M.mem x y := by
    have hg := (hE g).mpr (up.function_l I ((hE f).mp hf) hi hx)
    exact (neg p₂ h₂ hg).trans (not_congr (find g x hg hx ((up.2 i x).mpr (Or.inl ⟨rfl, rfl⟩))))
  constructor
  · intro h x hx
    obtain_dep ⟨g, up, _⟩ := senv_update_exists_l I hZF ((hE f).mp hf) hi hx
    exact Classical.byContradiction fun no => h ⟨x, g, hx, up, (read hx up).mpr no⟩
  · rintro h ⟨x, g, hx, up, no⟩
    exact (read hx up).mp no (h x hx)

theorem ol_limit_sentence_l (hZF : M.Models ZF) {ω α : M.Domain} (hω : M.IsOmega ω)
    {a : M.Domain} (code : Ol_limit_code_d I ω a) :
    Ol_sentence_d I ω α a ↔ M.IsLimitOrdinal α := by
  have at_rank {X c R E} (hX : Smem_d I c X R) (hV : V_d I α X) (hE : M.IsFunctionSpace I E ω X) :
      Ol_sentence_d I ω α a ↔ ∀ x, M.mem x X → ∃ y, M.mem y X ∧ M.mem x y := by
    obtain_dep ⟨form, each⟩ := ol_limit_code_read_l I hZF hX hE code
    obtain_dep ⟨x, hx⟩ := hX.1.2.1
    obtain_dep ⟨f, hf, _⟩ := ZF.exists_constantFunction hZF I (source := ω) hx
    exact (ol_sentence_codes_l I hZF hω hV hX hE).trans
      ⟨fun h => (each f ((hE f).mpr hf)).mp (h.2 f ((hE f).mpr hf)),
        fun h => ⟨form, fun g hg => (each g hg).mpr h⟩⟩
  constructor
  · intro h
    have h' := h
    obtain_dep ⟨T, _, X, c, R, hV, hX, _⟩ := h'
    obtain_dep ⟨E, hE, _⟩ := senv_space_l I hZF ω hX.1.2.1
    have ord := v_ordinal_l I hV
    rcases ord.classify hZF.1 with empty | ⟨β, ob, suc⟩ | lim
    · obtain_dep ⟨x, hx⟩ := hX.1.2.1
      exact (v_empty_l I empty hV x hx).elim
    · obtain_dep ⟨Y, hY⟩ := ZF.v_exists_l I hZF ob
      obtain_dep ⟨y, hy, yy⟩ := (at_rank hX hV hE).mp h Y (ZF.v_mem_l I hZF hY hV suc.predecessor_mem)
      exact (KP.mem_irrefl_d (ZF.modelsKP hZF) Y ((ZF.v_successor_l I hZF hY hV suc y).mp hy Y yy)).elim
    · exact lim
  · intro lim
    obtain_dep ⟨X, hV⟩ := ZF.v_exists_l I hZF lim.1
    have ne : ∃ x, M.mem x X := lim.2.1.imp (fun _ h => ZF.v_ordinal_mem_l I hZF hV h)
    obtain_dep ⟨c, R, model, read⟩ := smdl_membership_l I hZF ne
    obtain_dep ⟨E, hE, _⟩ := senv_space_l I hZF ω ne
    apply (at_rank ⟨model, read⟩ hV hE).mpr
    intro x hx
    obtain_dep ⟨β, Y, hb, hY, hy⟩ := (ZF.v_limit_mem_l I hZF hV lim.2.2 x).mp hx
    exact ⟨Y, ZF.v_mem_l I hZF hY hV hb, hy⟩

end YesMetaZFC.SetTheory.OmegaLogic
