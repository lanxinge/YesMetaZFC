import YesMetaZFC.Model.SetTheory.EM.FiniteTerm
import YesMetaZFC.Model.SetTheory.Internal.Hereditary

/-! # 有限嵌套项的外部商模型及良基性

真实弱 Skolem 图给每个递归项唯一值。商载体保留项的等价类，取值仍为关系，
不为商选择代表，不把存在唯一值提取为不可计算函数。项之间的等号、成员关系
与实际值完全相同；外部良基性直接沿实际值回拉。
这里交付有真实实现的项模型，蓝图 B_N 的不可分辨元真值识别另行证明。
-/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project
universe u v
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
variable {G : Type v} {T : M.Domain}

/-- 等价只比较真实取值；随后由唯一值定理识别为相同的值。 -/
noncomputable def wt_setoid_l (K : M.Domain) (ρ : G → M.Domain) : Setoid (Wt_term_m G {l // M.mem l T}) where
  r s t := ∀ x, Wt_eval_d I K ρ s x ↔ Wt_eval_d I K ρ t x
  iseqv := ⟨fun _ _ => Iff.rfl, fun h x => (h x).symm, fun h k x => (h x).trans (k x)⟩

noncomputable abbrev Wt_carrier_l (K : M.Domain) (ρ : G → M.Domain) := Quotient (wt_setoid_l I (T := T) K ρ)

noncomputable def wt_class_l (K : M.Domain) (ρ : G → M.Domain) (t : Wt_term_m G {l // M.mem l T}) :
    Wt_carrier_l I (T := T) K ρ := Quotient.mk _ t

/-- 命题值沿商下降；无需选取项代表。 -/
noncomputable def Wt_value_d (K : M.Domain) (ρ : G → M.Domain) (q : Wt_carrier_l I (T := T) K ρ)
    (x : M.Domain) : Prop :=
  Quotient.lift (s := wt_setoid_l I (T := T) K ρ)
    (fun t => Wt_eval_d I K ρ t x) (fun _ _ h => propext (h x)) q

theorem wt_value_unique_l (hE : Extensional M) {K : M.Domain} (hK : M.IsSetFunction I K)
    (ρ : G → M.Domain) (q : Wt_carrier_l I (T := T) K ρ) {x y}
    (hx : Wt_value_d I K ρ q x) (hy : Wt_value_d I K ρ q y) : x = y := by
  induction q using Quotient.inductionOn with
  | h t => exact wt_eval_unique_l I hE hK ρ t hx hy

theorem wt_value_total_l (hKP : M.Models KP) {ω c X u C S T D K : M.Domain}
    (hω : M.IsOmega ω) (h : Wsk_d I ω c X u C S T D K)
    (ρ : G → M.Domain) (hρ : ∀ a, M.mem (ρ a) X) (q : Wt_carrier_l I (T := T) K ρ) :
    ∃ x, M.mem x X ∧ Wt_value_d I K ρ q x := by
  induction q using Quotient.inductionOn with
  | h t => exact wt_eval_total_l I hKP hω h ρ hρ t

/-- 两个商类相同恰好等于它们的实际值相同。 -/
theorem wt_value_eq_l (hE : Extensional M) {K : M.Domain} (hK : M.IsSetFunction I K)
    (ρ : G → M.Domain) (q r : Wt_carrier_l I (T := T) K ρ) {x y}
    (hx : Wt_value_d I K ρ q x) (hy : Wt_value_d I K ρ r y) : q = r ↔ x = y := by
  refine ⟨fun e => wt_value_unique_l I hE hK ρ r (e ▸ hx) hy, ?_⟩
  intro e
  subst y
  induction q using Quotient.inductionOn with
  | h s =>
    induction r using Quotient.inductionOn with
    | h t =>
      apply Quotient.sound
      intro z
      exact ⟨fun hs => (wt_eval_unique_l I hE hK ρ s hx hs) ▸ hy,
        fun ht => (wt_eval_unique_l I hE hK ρ t hy ht) ▸ hx⟩

/-- 无函数符号的实际项商结构；非空性只要求确实有一个项。 -/
noncomputable def wt_structure_l (K R : M.Domain) (ρ : G → M.Domain)
    (hne : Nonempty (Wt_term_m G {l // M.mem l T})) : Structure.{max u v} where
  Domain := Wt_carrier_l I (T := T) K ρ
  nonempty := hne.elim fun t => ⟨wt_class_l I K ρ t⟩
  mem q r := ∃ x y, Wt_value_d I K ρ q x ∧ Wt_value_d I K ρ r y ∧ M.PairMember I x y R

theorem wt_member_iff_l (hE : Extensional M) {K R : M.Domain} (hK : M.IsSetFunction I K)
    (ρ : G → M.Domain) (hne : Nonempty (Wt_term_m G {l // M.mem l T}))
    (q r : Wt_carrier_l I (T := T) K ρ) {x y}
    (hx : Wt_value_d I K ρ q x) (hy : Wt_value_d I K ρ r y) :
    (wt_structure_l I K R ρ hne).mem q r ↔ M.PairMember I x y R := by
  constructor
  · rintro ⟨a, b, ha, hb, hab⟩
    have ex := wt_value_unique_l I hE hK ρ q ha hx
    have ey := wt_value_unique_l I hE hK ρ r hb hy
    exact ex ▸ ey ▸ hab
  · exact fun h => ⟨x, y, hx, hy, h⟩

/-- 生成元的等号由给定实际生成族精确读取，允许生成族有重复。 -/
theorem wt_generator_eq_l (hE : Extensional M) {K : M.Domain} (hK : M.IsSetFunction I K)
    (ρ : G → M.Domain) (a b : G) :
    wt_class_l I (T := T) K ρ (.gen a) = wt_class_l I K ρ (.gen b) ↔ ρ a = ρ b :=
  wt_value_eq_l I hE hK ρ _ _ (x := ρ a) (y := ρ b) rfl rfl

/-- 真正有限项的值域；保留有限语法见证，不预设目标由种子生成。 -/
noncomputable def Wt_range_d (K : M.Domain) (ρ : G → M.Domain) (x : M.Domain) : Prop :=
  ∃ t : Wt_term_m G {l // M.mem l T}, Wt_eval_d I K ρ t x

/-- 对同一张实际运算图的所有外部有限参数应用封闭。 -/
noncomputable def Wt_closed_d (T K : M.Domain) (P : M.Domain → Prop) : Prop :=
  ∀ (n : Nat) (l : {l // M.mem l T}) (a : Fin n → M.Domain) (s p x : M.Domain),
    (∀ i, P (a i)) → Wt_seq_d I a s → I.Codes p l.val s → M.PairMember I p x K → P x

theorem wt_range_closed_l (K : M.Domain) (ρ : G → M.Domain) :
    Wt_closed_d I T K (Wt_range_d I (T := T) K ρ) := by
  have collect {n : Nat} (a : Fin n → M.Domain)
      (h : ∀ i, Wt_range_d I (T := T) K ρ (a i)) :
      ∃ t : Fin n → Wt_term_m G {l // M.mem l T}, ∀ i, Wt_eval_d I K ρ (t i) (a i) := by
    induction n with
    | zero => exact ⟨Fin.elim0, fun i => Fin.elim0 i⟩
    | succ n ih =>
      obtain ⟨s, hs⟩ := h 0
      obtain ⟨t, ht⟩ := ih (fun i => a i.succ) (fun i => h i.succ)
      exact ⟨Fin.cases s t, Fin.cases hs ht⟩
  intro n l a s p x ha hs hp hx
  obtain ⟨t, ht⟩ := collect a ha
  exact_pack ⟨.app l n t, a, s, p, ht, hs, hp, hx⟩

/-- 项值域就是包含生成元的最小有限运算闭包。 -/
theorem wt_range_least_l {K : M.Domain} (ρ : G → M.Domain) {P : M.Domain → Prop}
    (seed : ∀ a, P (ρ a)) (closed : Wt_closed_d I T K P) {x}
    (hx : Wt_range_d I (T := T) K ρ x) : P x := by
  obtain ⟨t, hx⟩ := hx
  induction t generalizing x with
  | gen a => exact hx ▸ seed a
  | app l n t ih =>
    obtain_dep ⟨a, s, p, ha, hs, hp, hx⟩ := hx
    exact closed n l a s p x (fun i => ih i (ha i)) hs hp hx

theorem wt_quotient_range_l (K : M.Domain) (ρ : G → M.Domain) (x : M.Domain) :
    (∃ q : Wt_carrier_l I (T := T) K ρ, Wt_value_d I K ρ q x) ↔ Wt_range_d I (T := T) K ρ x := by
  constructor
  · rintro ⟨q, hq⟩
    induction q using Quotient.inductionOn with
    | h t => exact ⟨t, hq⟩
  · rintro ⟨t, ht⟩
    exact ⟨wt_class_l I K ρ t, ht⟩

/-- 源关系外部良基时，真实有限嵌套项的商也外部良基。 -/
theorem wt_external_wf_l (hKP : M.Models KP) {ω c X u C S T D K R : M.Domain}
    (hω : M.IsOmega ω) (h : Wsk_d I ω c X u C S T D K)
    (ρ : G → M.Domain) (hρ : ∀ a, M.mem (ρ a) X)
    (hne : Nonempty (Wt_term_m G {l // M.mem l T}))
    (hw : _root_.WellFounded (fun a b : {x : M.Domain // M.mem x X} => M.PairMember I a.val b.val R)) :
    _root_.WellFounded (wt_structure_l I K R ρ hne).mem := by
  have lift (x : {x : M.Domain // M.mem x X})
      (hx : Acc (fun a b => M.PairMember I a.val b.val R) x) :
      ∀ q : Wt_carrier_l I (T := T) K ρ, Wt_value_d I K ρ q x.val →
        Acc (wt_structure_l I K R ρ hne).mem q := by
    induction hx with
    | intro x hx ih =>
      intro q hq
      constructor
      intro r hrq
      obtain_dep ⟨y, hy, hry⟩ := wt_value_total_l I hKP hω h ρ hρ r
      exact ih ⟨y, hy⟩ ((wt_member_iff_l I hKP.1 h.graph.1 ρ hne r q hry hq).mp hrq) r hry
  constructor
  intro q
  obtain_dep ⟨x, hx, hqx⟩ := wt_value_total_l I hKP hω h ρ hρ q
  exact lift ⟨x, hx⟩ (hw.apply ⟨x, hx⟩) q hqx

/-- 完整实例：实际成员结构、真实弱 Skolem 图及其非空有限项商一起产生。 -/
theorem wt_membership_exists_l (hZF : M.Models ZF) {ω X u B : M.Domain}
    (hω : M.IsOmega ω) (hu : M.mem u B) (hB : M.MemberSubset B X) :
    ∃ c R C S T D K, Smem_d I c X R ∧ Wsk_d I ω c X u C S T D K ∧
      ∃ hn : Nonempty (Wt_term_m {x : M.Domain // M.mem x B} {l : M.Domain // M.mem l T}),
      _root_.WellFounded M.mem →
        _root_.WellFounded (wt_structure_l I K R (fun x : {x : M.Domain // M.mem x B} => x.val) hn).mem := by
  obtain_dep ⟨c, R, hc, hr⟩ := smdl_membership_l I hZF (X := X) ⟨u, hB u hu⟩
  obtain_dep ⟨C, S, T, D, K, h⟩ := wsk_exists_l I hZF hω c (hB u hu)
  have hn : Nonempty (Wt_term_m {x : M.Domain // M.mem x B} {l : M.Domain // M.mem l T}) :=
    ⟨.gen ⟨u, hu⟩⟩
  refine_pack ⟨c, R, C, S, T, D, K, ⟨hc, hr⟩, h, hn, fun hw => ?_⟩
  apply wt_external_wf_l I (ZF.modelsKP hZF) hω h Subtype.val (fun a => hB a.val a.property) hn
  have lift (x : M.Domain) (hx : Acc M.mem x) :
      ∀ h : M.mem x X, Acc (fun a b : {x : M.Domain // M.mem x X} => M.PairMember I a.val b.val R) ⟨x, h⟩ := by
    induction hx with
    | intro x hx ih =>
      intro h
      constructor
      intro a ha
      exact ih a.val ((hr a.val x).mp ha).2.2 a.property
  exact ⟨fun a => lift a.val (hw.apply a.val) a.property⟩

end YesMetaZFC.SetTheory.Internal
