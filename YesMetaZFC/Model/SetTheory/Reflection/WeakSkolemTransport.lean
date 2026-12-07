import YesMetaZFC.Model.SetTheory.Reflection.WeakSkolem
import YesMetaZFC.Model.SetTheory.Internal.Isomorphism
import YesMetaZFC.Model.SetTheory.Internal.Support

/-! # 内部初等图保持唯一值弱 Skolem 运算

有限参数先填成完整赋值，随后同步更新见证坐标。唯一性的全称断言由实际
公式程序构造，存在性的回拉也通过量词指令完成；初等图不必满射。
-/

namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

/-- 默认点也沿图映射时，有限参数的对应延伸到全部坐标。 -/
theorem Smap_assign_d.fill_l {ω n j s t u v f g}
    (h : Smap_assign_d I n j s t) (hj : M.IsSetFunction I j)
    (hu : M.PairMember I u v j) (hf : Senv_fill_d I ω u n s f)
    (hg : Senv_fill_d I ω v n t g) : Smap_assign_d I ω j f g := by
  intro i hi x y hx hy
  rcases ((hf.2 i x).mp hx).2 with ⟨hin, hx⟩ | ⟨hin, rfl⟩
  · exact (hg.2 i y).mpr ⟨hi, Or.inl ⟨hin, h i hin x y hx hy⟩⟩
  · exact (hg.2 i y).mpr ⟨hi, Or.inr ⟨hin, hj.2 _ y v hy hu⟩⟩

/-- 有限参数下的公式见证直接由统一满足关系转移。 -/
theorem Smap_d.wsk_wit_l (hZF : M.Models ZF) {ω c d X Y j a i n F r l s t u v x y}
    (h : Smap_d I ω c d X Y j) (ha : Sformula_d I ω a l F r)
    (hi : M.mem i ω) (hn : M.mem n ω)
    (hs : M.IsSetFunctionFromTo I s n X) (ht : M.IsSetFunctionFromTo I t n Y)
    (hst : Smap_assign_d I n j s t) (hu : M.PairMember I u v j) (hx : M.PairMember I x y j) :
    Ssk_wit_d I ω c X u a i s x ↔ Ssk_wit_d I ω d Y v a i t y := by
  obtain_dep ⟨f, hf, hff⟩ := senv_fill_exists_l I hZF hs (h.1.1.input_mem_of_pairMember hu)
  obtain_dep ⟨g, hg, hgg⟩ := senv_fill_exists_l I hZF ht (h.1.1.output_mem_of_pairMember hu)
  obtain_dep ⟨f', hf', hff'⟩ := senv_update_exists_l I hZF hff hi (h.1.1.input_mem_of_pairMember hx)
  obtain_dep ⟨g', hg', hgg'⟩ := senv_update_exists_l I hZF hgg hi (h.1.1.output_mem_of_pairMember hx)
  obtain_dep ⟨C, hC, he⟩ := h.2
  exact (ssk_wit_decode_l I hZF.1 hn hs hf hf').trans
    ((he a f' g' ((hC a).mpr ⟨l, F, r, ha⟩) hff' hgg'
      ((hst.fill_l I h.1.1.1 hu hf hg).update_l I h.1.1.1 hx hf' hg')).trans
        (ssk_wit_decode_l I hZF.1 hn ht hg hg').symm)

/-- 给定一个程序及见证坐标，构造支撑外且不同于该坐标的新变量。 -/
private theorem wsk_fresh_l (hZF : M.Models ZF) {ω n F i} (hω : M.IsOmega ω)
    (hF : Sfm_d I ω n F) (hi : M.mem i ω) :
    ∃ b k, Sbound_d I F b ∧ M.mem k ω ∧ ¬ M.mem k b ∧ k ≠ i := by
  obtain_dep ⟨b, hb, hB⟩ := sbound_exists_l I hZF hω hF
  have upper : ∃ k, M.mem k ω ∧ M.mem b k ∧ M.mem i k := by
    rcases (hω.isOrdinal (ZF.modelsKP hZF)).wellOrder.linear.compare b hb i hi with he | hbi | hib
    · have he := hZF.1.eq_of_same_members b i he
      subst b
      obtain_dep ⟨k, hk, hkω⟩ := hω.1.2 i hi
      exact ⟨k, hkω, hk.predecessor_mem, hk.predecessor_mem⟩
    · obtain_dep ⟨k, hk, hkω⟩ := hω.1.2 i hi
      exact ⟨k, hkω, (hk b).mpr (Or.inl hbi), hk.predecessor_mem⟩
    · obtain_dep ⟨k, hk, hkω⟩ := hω.1.2 b hb
      exact ⟨k, hkω, hk.predecessor_mem, (hk i).mpr (Or.inl hib)⟩
  obtain_dep ⟨k, hk, hbk, hik⟩ := upper
  exact_pack ⟨b, k, hB, hk,
    fun hkb => KP.mem_irrefl_d (ZF.modelsKP hZF) k
      ((hω.members_areOrdinals (ZF.modelsKP hZF) k hk).transitive b hbk k hkb),
    fun he => KP.mem_irrefl_d (ZF.modelsKP hZF) i (he ▸ hik)⟩

/-- 实际构造 ∀i(φ→i=k)，其新坐标存放指定候选值。 -/
theorem sfm_atmost_l (hZF : M.Models ZF) {ω n F i r} (hω : M.IsOmega ω)
    (hF : Sfm_d I ω n F) (hi : M.mem i ω) (hr : M.mem r n) : ∃ k m G l,
    M.mem k ω ∧ Sbuild_d I ω n F m G l ∧ ∀ X R E f x q,
      M.IsFunctionSpace I E ω X → M.mem f E → M.mem x X → Senv_update_d I f k x q →
      (Ssat_d I X R E G m l q ↔ ∀ z h, M.mem z X → Senv_update_d I f i z h →
        Ssat_d I X R E F n r h → z = x) := by
  obtain_dep ⟨b, k, hb, hk, hkb, hki⟩ := wsk_fresh_l I hZF hω hF hi
  obtain_dep ⟨n₁, F₁, b₁, e₁⟩ := sfm_eq_l I hZF hω hF hi hk
  obtain_dep ⟨n₂, F₂, r₂, b₂, e₂⟩ := sfm_imp_l I hZF hω b₁.program (b₁.span r hr) b₁.root
  obtain_dep ⟨n₃, F₃, r₃, b₃, e₃⟩ := sfm_all_l I hZF hω b₂.program hi b₂.root
  refine_pack ⟨k, n₃, F₃, r₃, hk, (b₁.comp I b₂).comp I b₃, ?_⟩
  intro X R E f x q hE hf hx hq
  have hqE := (hE q).mpr (hq.function_l I ((hE f).mp hf) hk hx)
  have read {z h v} (hz : M.mem z X) (hh : Senv_update_d I f i z h)
      (hv : Senv_update_d I q i z v) :
      Ssat_d I X R E F₂ n₂ r₂ v ↔ (Ssat_d I X R E F n r h → z = x) := by
    have hhE := (hE h).mpr (hh.function_l I ((hE f).mp hf) hi hz)
    have hvE := (hE v).mpr (hv.function_l I ((hE q).mp hqE) hi hz)
    rw [e₂ X R E v hvE, ← b₁.sat_l I hZF hF hr X R E v,
      e₁ X R E v z x hE hvE ((hv.2 i z).mpr (Or.inl ⟨rfl, rfl⟩))
        ((hv.2 k x).mpr (Or.inr ⟨hki, (hq.2 k x).mpr (Or.inl ⟨rfl, rfl⟩)⟩))]
    exact imp_congr_left (ssat_agree_l I hZF hF hb hE hr hhE hvE
      ((hq.agree_l I hkb).update_l I hh hv)).symm
  rw [e₃ X R E q hE hqE]
  constructor
  · intro h z v hz hv hvT
    obtain_dep ⟨w, hw, _⟩ := senv_update_exists_l I hZF ((hE q).mp hqE) hi hz
    exact (read hz hv hw).mp (h z w hz hw) hvT
  · intro h z v hz hv
    obtain_dep ⟨w, hw, _⟩ := senv_update_exists_l I hZF ((hE f).mp hf) hi hz
    exact (read hz hw hv).mpr (h z w hz hw)

/-- 唯一见证沿任意内部初等图保持；正向使用全称程序，逆向只用单射性。 -/
theorem Smap_d.wsk_unique_l (hZF : M.Models ZF) {ω c d X R Y S j a i n F r l s t u v x y}
    (hω : M.IsOmega ω) (h : Smap_d I ω c d X Y j)
    (hX : Smdl_d I c X R) (hY : Smdl_d I d Y S) (ha : Sformula_d I ω a l F r)
    (hi : M.mem i ω) (hn : M.mem n ω)
    (hs : M.IsSetFunctionFromTo I s n X) (ht : M.IsSetFunctionFromTo I t n Y)
    (hst : Smap_assign_d I n j s t) (hu : M.PairMember I u v j) (hx : M.PairMember I x y j) :
    Wsk_unique_d I ω c X u a i s x ↔ Wsk_unique_d I ω d Y v a i t y := by
  have wit {z w} (hz : M.PairMember I z w j) := h.wsk_wit_l I hZF ha hi hn hs ht hst hu hz
  constructor
  · intro H
    obtain_dep ⟨E, hE⟩ := ZF.exists_functionSpace hZF I ω X
    obtain_dep ⟨K, hK⟩ := ZF.exists_functionSpace hZF I ω Y
    obtain_dep ⟨f, hf, hff⟩ := senv_fill_exists_l I hZF hs (h.1.1.input_mem_of_pairMember hu)
    obtain_dep ⟨g, hg, hgg⟩ := senv_fill_exists_l I hZF ht (h.1.1.output_mem_of_pairMember hu)
    obtain_dep ⟨k, m, G, z, hk, hb, he⟩ := sfm_atmost_l I hZF hω ha.2.1 hi ha.2.2
    obtain_dep ⟨f', hf', hff'⟩ := senv_update_exists_l I hZF hff hk H.1
    obtain_dep ⟨g', hg', hgg'⟩ := senv_update_exists_l I hZF hgg hk (h.1.1.output_mem_of_pairMember hx)
    have source : Ssat_d I X R E G m z f' := (he X R E f x f' hE ((hE f).mpr hff) H.1 hf').mpr (by
      intro z w hz hw hT
      exact H.2.2 z hz ((ssk_wit_decode_l I hZF.1 hn hs hf hw).mpr
        ((satisfies_decode_l I hZF.1 hX ha hE).mpr hT)))
    have target := (h.ssat_l I hZF.1 hX hY hb.program hb.root hE hK
      ((hE f').mpr hff') ((hK g').mpr hgg')
      ((hst.fill_l I h.1.1.1 hu hf hg).update_l I h.1.1.1 hx hf' hg')).mp source
    refine ⟨h.1.1.output_mem_of_pairMember hx, (wit hx).mp H.2.1, ?_⟩
    intro z hz hT
    obtain_dep ⟨w, hw, _⟩ := senv_update_exists_l I hZF hgg hi hz
    exact (he Y S K g y g' hK ((hK g).mpr hgg) (h.1.1.output_mem_of_pairMember hx) hg').mp target
      z w hz hw ((satisfies_decode_l I hZF.1 hY ha hK).mp
        ((ssk_wit_decode_l I hZF.1 hn ht hg hw).mp hT))
  · intro H
    refine ⟨h.1.1.input_mem_of_pairMember hx, (wit hx).mpr H.2.1, ?_⟩
    intro z hz hT
    obtain_dep ⟨w, hw, hzw⟩ := h.1.1.2.2 z hz
    have he := H.2.2 w hw ((wit hzw).mp hT)
    exact h.1.2 z x y (he ▸ hzw) hx

/-- 即使目标的唯一值起初未知属于像，存在量词也将它拉回源结构。 -/
theorem Smap_d.wsk_unique_exists_l (hZF : M.Models ZF) {ω c d X R Y S j a i n F r l s t u v}
    (hω : M.IsOmega ω) (h : Smap_d I ω c d X Y j)
    (hX : Smdl_d I c X R) (hY : Smdl_d I d Y S) (ha : Sformula_d I ω a l F r)
    (hi : M.mem i ω) (hn : M.mem n ω)
    (hs : M.IsSetFunctionFromTo I s n X) (ht : M.IsSetFunctionFromTo I t n Y)
    (hst : Smap_assign_d I n j s t) (hu : M.PairMember I u v j) :
    (∃ x, Wsk_unique_d I ω c X u a i s x) ↔ ∃ y, Wsk_unique_d I ω d Y v a i t y := by
  constructor
  · rintro ⟨x, hx⟩
    obtain_dep ⟨y, _, hxy⟩ := h.1.1.2.2 x hx.1
    exact ⟨y, (h.wsk_unique_l I hZF hω hX hY ha hi hn hs ht hst hu hxy).mp hx⟩
  · rintro ⟨y, hy⟩
    obtain_dep ⟨E, hE⟩ := ZF.exists_functionSpace hZF I ω X
    obtain_dep ⟨K, hK⟩ := ZF.exists_functionSpace hZF I ω Y
    obtain_dep ⟨f, hf, hff⟩ := senv_fill_exists_l I hZF hs (h.1.1.input_mem_of_pairMember hu)
    obtain_dep ⟨g, hg, hgg⟩ := senv_fill_exists_l I hZF ht (h.1.1.output_mem_of_pairMember hu)
    obtain_dep ⟨g', hg', _⟩ := senv_update_exists_l I hZF hgg hi hy.1
    obtain_dep ⟨m, G, z, hb, he⟩ := sfm_ex_l I hZF hω ha.2.1 hi ha.2.2
    have target : Ssat_d I Y S K G m z g := (he Y S K g ((hK g).mpr hgg)).mpr
      ⟨y, g', hy.1, hg', (satisfies_decode_l I hZF.1 hY ha hK).mp
        ((ssk_wit_decode_l I hZF.1 hn ht hg hg').mp hy.2.1)⟩
    have source := (h.ssat_l I hZF.1 hX hY hb.program hb.root hE hK
      ((hE f).mpr hff) ((hK g).mpr hgg) (hst.fill_l I h.1.1.1 hu hf hg)).mpr target
    obtain_dep ⟨x, f', hx, hf', hT⟩ := (he X R E f ((hE f).mpr hff)).mp source
    have hw := (ssk_wit_decode_l I hZF.1 hn hs hf hf').mpr
      ((satisfies_decode_l I hZF.1 hX ha hE).mpr hT)
    obtain_dep ⟨y', hy', hxy⟩ := h.1.1.2.2 x hx
    have eq := hy.2.2 y' hy' ((h.wsk_wit_l I hZF ha hi hn hs ht hst hu hxy).mp hw)
    exact ⟨x, (h.wsk_unique_l I hZF hω hX hY ha hi hn hs ht hst hu (eq ▸ hxy)).mpr hy⟩

/-- 唯一值与默认值两分支均由初等性推出，不增加任何 Skolem 保持前提。 -/
theorem Smap_d.wsk_value_l (hZF : M.Models ZF) {ω c d X R Y S j a i n F r l s t u v x y}
    (hω : M.IsOmega ω) (h : Smap_d I ω c d X Y j)
    (hX : Smdl_d I c X R) (hY : Smdl_d I d Y S) (ha : Sformula_d I ω a l F r)
    (hi : M.mem i ω) (hn : M.mem n ω)
    (hs : M.IsSetFunctionFromTo I s n X) (ht : M.IsSetFunctionFromTo I t n Y)
    (hst : Smap_assign_d I n j s t) (hu : M.PairMember I u v j) (hx : M.PairMember I x y j) :
    Wsk_value_d I ω c X u a i s x ↔ Wsk_value_d I ω d Y v a i t y := by
  have eq : x = u ↔ y = v := ⟨fun he => h.1.1.1.2 u y v (he ▸ hx) hu,
    fun he => h.1.2 x u v (he ▸ hx) hu⟩
  exact or_congr (h.wsk_unique_l I hZF hω hX hY ha hi hn hs ht hst hu hx)
    (and_congr (not_congr (h.wsk_unique_exists_l I hZF hω hX hY ha hi hn hs ht hst hu)) eq)

/-- 两张实际弱 Skolem 函数图的取值方程；输入域条件从代码及参数图自动推出。 -/
theorem Wsk_d.map_l (hZF : M.Models ZF)
    {ω c d X R Y S j a i n F r l s t u v x y C A T D K C' A' T' D' K' b p q}
    (hω : M.IsOmega ω) (h : Smap_d I ω c d X Y j)
    (hX : Smdl_d I c X R) (hY : Smdl_d I d Y S)
    (hK : Wsk_d I ω c X u C A T D K) (hK' : Wsk_d I ω d Y v C' A' T' D' K')
    (ha : Sformula_d I ω a l F r) (hi : M.mem i ω) (hn : M.mem n ω)
    (hs : M.IsSetFunctionFromTo I s n X) (ht : M.IsSetFunctionFromTo I t n Y)
    (hst : Smap_assign_d I n j s t) (hu : M.PairMember I u v j) (hx : M.PairMember I x y j)
    (hb : I.Codes b a i) (hp : I.Codes p b s) (hq : I.Codes q b t) :
    M.PairMember I p x K ↔ M.PairMember I q y K' := by
  have hd : M.mem p D := (hK.domain p).mpr
    ⟨b, (hK.labels b).mpr ⟨a, (hK.codes a).mpr ⟨l, F, r, ha⟩, i, hi, hb⟩,
      s, (hK.params s).mpr ⟨n, hn, hs⟩, hp⟩
  have hd' : M.mem q D' := (hK'.domain q).mpr
    ⟨b, (hK'.labels b).mpr ⟨a, (hK'.codes a).mpr ⟨l, F, r, ha⟩, i, hi, hb⟩,
      t, (hK'.params t).mpr ⟨n, hn, ht⟩, hq⟩
  exact (hK.value_l I hb hp).trans ((and_iff_right hd).trans
    ((h.wsk_value_l I hZF hω hX hY ha hi hn hs ht hst hu hx).trans
      ((and_iff_right hd').symm.trans (hK'.value_l I hb hq).symm)))

end YesMetaZFC.SetTheory.Internal
