import YesMetaZFC.Tactic.DSL.SetTheory.Predicate
import YesMetaZFC.Tactic.Witness.Let
import YesMetaZFC.Model.Forcing.Atomic.Recursion
import YesMetaZFC.Model.Forcing.Boolean.Internal
import YesMetaZFC.SetTheory.Foundation
import YesMetaZFC.SetTheory.Definitional.Project.Predicate

/-! # 模型内条件序与外部泛型滤子

泛型性只量化地模型中的集合 D；相对稠密版本直接服务于真值证明。
零元以下没有非零条件，其余部分只需预序，不要求宿主完备代数。
-/

namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project SmallGraph
universe u
variable (M : SetTheory.Structure.{u})

structure Cond_order_d (B R z : M.Domain) : Prop where
  refl : ∀ p, M.mem p B → Entry_d M p p R
  trans : ∀ p q r, M.mem p B → M.mem q B → M.mem r B →
    Entry_d M p q R → Entry_d M q r R → Entry_d M p r R
  zero : ∀ p, M.mem p B → Entry_d M p z R → p = z

theoremₛ cond_order_l (hE : Extensional M) (hP : ∀ a b, ∃ p, Pair_d M p a b)
    {B R z} (h : BooleanZF.Boolean_d (kpair_interpretation_l M hE hP) B R z) :
    Cond_order_d M B R z :=
  ⟨h.order.refl, h.order.trans, fun p hp hz =>
    h.order.antisymm p z hp h.bot_mem hz (h.bot_le p hp)⟩

noncomputable def Dense_d (B R z : M.Domain) (P : M.Domain → Prop) (p : M.Domain) : Prop :=
  ∀ q, Below_d M B R z q p → ∃ r, Below_d M B R z r q ∧ P r

noncomputable def Neg_d (B R z : M.Domain) (P : M.Domain → Prop) (p : M.Domain) : Prop :=
  ∀ q, Below_d M B R z q p → ¬ P q

noncomputable def Lower_d (B R z : M.Domain) (P : M.Domain → Prop) : Prop :=
  ∀ p q, M.mem p B → Below_d M B R z q p → P p → P q

structure Generic_d (B R z : M.Domain) (U : M.Domain → Prop) : Prop where
  proper : ∀ p, U p → M.mem p B ∧ p ≠ z
  inhabited : ∃ p, U p
  upward : ∀ p q, U p → M.mem q B → Entry_d M p q R → U q
  directed : ∀ p q, U p → U q → ∃ r, U r ∧ Entry_d M r p R ∧ Entry_d M r q R
  meets : ∀ p, U p → ∀ D, Dense_d M B R z (fun q => M.mem q D) p →
    ∃ q, U q ∧ M.mem q D

variable {M} {B R z : M.Domain} (O : Cond_order_d M B R z)
include O

theoremₛ below_refl_l {p} (hp : M.mem p B) (hn : p ≠ z) : Below_d M B R z p p :=
  ⟨hp, hn, O.refl p hp⟩

theoremₛ below_trans_l {p q r} (hp)
    (h : Below_d M B R z r q) (k : Below_d M B R z q p) : Below_d M B R z r p :=
  ⟨h.1, h.2.1, O.trans r q p h.1 k.1 hp h.2.2 k.2.2⟩

theoremₛ dense_lower_l (P : M.Domain → Prop) : Lower_d M B R z (Dense_d M B R z P) :=
  fun _ _ hp hq h r hr => h r (below_trans_l O hp hr hq)

theoremₛ neg_lower_l (P) : Lower_d M B R z (Neg_d M B R z P) :=
  fun _ _ hp hq h r hr => h r (below_trans_l O hp hr hq)

theoremₛ dense_intro_l {P} (h : Lower_d M B R z P)
    {p} (hp) (hP : P p) : Dense_d M B R z P p :=
  fun q hq => ⟨q, below_refl_l O hq.1 hq.2.1, h p q hp hq hP⟩

theoremₛ dense_idem_l {P} {p}
    (h : Dense_d M B R z (Dense_d M B R z P) p) : Dense_d M B R z P p := by
  intro q hq
  obtain_dep ⟨r, hr, hd⟩ := h q hq
  obtain_dep ⟨s, hs, hP⟩ := hd r (below_refl_l O hr.1 hr.2.1)
  exact ⟨s, below_trans_l O hq.1 hs hr, hP⟩

/-- 原子条件的主滤子给出实际泛型实例：任意模型内稠密集都必须遇到该原子。 -/
theoremₛ generic_atom_l {a} (ha : M.mem a B) (hn : a ≠ z)
    (hA : ∀ q, Below_d M B R z q a → Entry_d M a q R) :
    Generic_d M B R z (fun q => M.mem q B ∧ Entry_d M a q R) where
  proper q hq := ⟨hq.1, fun he => hn (O.zero a ha (he ▸ hq.2))⟩
  inhabited := ⟨a, ha, O.refl a ha⟩
  upward p q hp hq h := ⟨hq, O.trans a p q ha hp.1 hq hp.2 h⟩
  directed p q hp hq := ⟨a, ⟨ha, O.refl a ha⟩, hp.2, hq.2⟩
  meets p hp D hd := by
    obtain_dep ⟨q, hq, hD⟩ := hd a ⟨ha, hn, hp.2⟩
    exact ⟨q, ⟨hq.1, hA q hq⟩, hD⟩

omit O in
/-- 任意内部集合族按反向包含排序；族自身作为排除值。 -/
theoremₛ subset_order_l (M : SetTheory.Structure.{u}) (hZF : M.Models ZF) (B : M.Domain) : ∃ R,
    (∀ p q, Entry_d M p q R ↔ M.mem p B ∧ M.mem q B ∧ M.MemberSubset q p) ∧ Cond_order_d M B R B ∧
      (∀ v, M.mem v R → ∃ p q, KPair_d M v p q) := by
  let I := kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))
  letₛ R := ⟪p, q ∈ B | q ⊆ p⟫ using I with hGraph, hr
  exact ⟨R, hr, ⟨fun p hp => (hr p p).mpr ⟨hp, hp, fun _ h => h⟩,
    fun p q r hp _ hr' hpq hqr => (hr p r).mpr
      ⟨hp, hr', fun x hx => ((hr p q).mp hpq).2.2 x (((hr q r).mp hqr).2.2 x hx)⟩,
    fun p _ hp => False.elim (KP.mem_irrefl_d (ZF.modelsKP hZF) B ((hr p B).mp hp).2.1)⟩, hGraph.1⟩

omit O in
theoremₛ subset_below_l (hZF) {B R p q}
    (hR : ∀ p q, Entry_d M p q R ↔ M.mem p B ∧ M.mem q B ∧ M.MemberSubset q p)
    (hp) (hq : M.mem q B) (h : M.MemberSubset p q) : Below_d M B R B q p :=
  ⟨hq, fun he => KP.mem_irrefl_d (ZF.modelsKP hZF) B (he ▸ hq), (hR q p).mpr ⟨hq, hp, h⟩⟩

/-- 等号力迫在加强条件下保持；证明消费已构造的递归方程。 -/
theoremₛ eq_force_lower_weak_l (kp : M.Models KP) (sep : Sep_schema_d M)
    {s t}
    (hs : Name_d M B s) (ht : Name_d M B t) :
    Lower_d M B R z (fun p => Eq_force_d M B R z p s t) := by
  intro p q hp hq h
  obtain_dep ⟨_, hl, hr⟩ := (eq_force_unfold_weak_l M kp sep hs ht).mp h
  refine_balance [Iff.mpr, eq_force_unfold_weak_l]
  exact ⟨hq.1, fun a b hab r hr' => hl a b hab r (below_trans_l O hp hr' hq),
    fun a b hab r hr' => hr a b hab r (below_trans_l O hp hr' hq)⟩

theoremₛ eq_force_lower_l (hZF) ..
    (hs ht) : Lower_d M B R z (fun p => Eq_force_d M B R z p s t) := by
  balance [eq_force_lower_weak_l, ZF.modelsKP, ZF.separates_l]

/-- 等号力迫在稠密成立处成立，只用有界双模拟的递归方程。 -/
theoremₛ eq_force_dense_weak_l (kp sep)
    ..
    (hs ht hp)
    (h : Dense_d M B R z (fun q => Eq_force_d M B R z q s t) p) :
    Eq_force_d M B R z p s t := by
  refine_balance [Iff.mpr, eq_force_unfold_weak_l]
  have hm (k : Bool) {a b} (ha : Name_d M B a)
      (pick : ∀ {r}, Eq_force_d M B R z r s t → Eq_match_d M k B R z r a b) :
      Eq_match_d M k B R z p a b := by
    intro u v huv q hq hqb
    obtain_dep ⟨r, hr, he⟩ := h q hq
    obtain_dep ⟨w, d, c, hv, hd, hvc, he⟩ := (pick he) u v huv r (below_refl_l O hr.1 hr.2.1)
      (O.trans r q v hr.1 hq.1 (name_entry_l M ha huv).2 hr.2.2 hqb)
    exact_pack ⟨w, d, c, below_trans_l O hq.1 hv hr, hd, hvc, he⟩
  exact ⟨hp, hm false hs fun he => ((eq_force_unfold_weak_l M kp sep hs ht).mp he).2.1,
    hm true ht fun he => ((eq_force_unfold_weak_l M kp sep hs ht).mp he).2.2⟩

theoremₛ eq_force_dense_l (hZF) ..
    (hs ht hp h) :
    Eq_force_d M B R z p s t := by balance [eq_force_dense_weak_l, ZF.modelsKP, ZF.separates_l]

end YesMetaZFC.Model.Forcing.Internal

/-! ## 实际公式的可定义条件集与泛型取见证

可定义性证书携带原 UnarySchema、参数环境及逐值语义证明。泛型引理先应用原分离
公理形成模型集合，再消费泛型性；不对任意外部谓词假定模型内分离。
-/

namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u
variable (M : SetTheory.Structure.{u})

noncomputable def Defined_d (P : M.Domain → Prop) : Prop :=
  ∃ n, ∃ φ : UnarySchema n, ∃ ρ : Env M n, ∀ p, φ.denote ρ p ↔ P p

section
variable {M : SetTheory.Structure.{u}} {n : Nat} (φ : UnarySchema n)

private set_predicate Decide_pred_d / decide_pred_m (e:assign[n] B R z p) in M :=
  ⟪pred_sat_l[φ] (e, p) ∨ ∀ q, below_sat_l(B, R, z, q, p) → ¬ pred_sat_l[φ] (e, q)⟫

end

private theoremₛ defined_force5_l
    {P : M.Domain → M.Domain → M.Domain → M.Domain → M.Domain → M.Domain → Prop}
    (φ : Formula 1 6) (hc : φ.FreeClosed)
    (hsat : ∀ ρ : Env M 6, Formula.satisfies ρ φ ↔
      P ((.bound 5 : Term 6).eval ρ) ((.bound 4 : Term 6).eval ρ) ((.bound 3 : Term 6).eval ρ)
        ((.bound 0 : Term 6).eval ρ) ((.bound 2 : Term 6).eval ρ) ((.bound 1 : Term 6).eval ρ))
    (B R z s t : M.Domain) : Defined_d M (fun p => P B R z p s t) :=
  let ρ : Env M 5 := ((((⟨fun _ => B, fun _ => B⟩ : Env M 1).push R).push z).push s).push t
  ⟨5, { code := closedₛ[hc] φ }, ρ, fun p => readₛ (hsat (ρ.push p))⟩

theoremₛ defined_set_sep_l (sep : Sep_schema_d M) {P} (h : Defined_d M P) (B : M.Domain) :
    ∃ D, ∀ p, M.mem p D ↔ M.mem p B ∧ P p := by
  obtain_dep ⟨n, φ, ρ, hφ⟩ := h
  obtain_dep ⟨D, hD⟩ := sep φ ρ B
  exact ⟨D, fun p => (hD p).trans (and_congr_right fun _ => hφ p)⟩

theoremₛ defined_set_l (hZF : M.Models ZF) {P} (h B) :
    ∃ D, ∀ p, M.mem p D ↔ M.mem p B ∧ P p :=
  defined_set_sep_l M (ZF.separates_l hZF) h B

/-- 判定集使用同一正文与其加强否定，三项条件参数显式加入原参数环境。 -/
theoremₛ defined_decide_l (hE : Extensional M) ..
    (h) (B R z : M.Domain) :
    Defined_d M (fun p => P p ∨ Neg_d M B R z P p) := by
  obtain_dep ⟨n, φ, ρ, hφ⟩ := h
  let e : Fin n → Term (n + 4) := fun i => .bound ⟨i.val + 4, by omega⟩
  let η := ((ρ.push B).push R).push z
  refine ⟨n + 3, { code := closedₛ[(decide_pred_m_freeClosed φ e (.bound 3) (.bound 2) (.bound 1) (.bound 0)
      (fun _ => rfl) rfl rfl rfl rfl)]
      (decide_pred_m φ e (.bound 3) (.bound 2) (.bound 1) (.bound 0)) }, η, fun p => ?_⟩
  have he : (⟨fun i => (e i).eval (η.push p), (η.push p).free⟩ : Env M n) = ρ := by
    cases ρ; rfl
  simp only [schema_read, decide_pred_sat_l φ hE, he]
  exact or_congr (hφ p) (forall_congr' fun q => imp_congr_right fun _ => not_congr (hφ q))

theoremₛ eq_force_defined_l (hE) (B R z s t : M.Domain) :
    Defined_d M (fun p => Eq_force_d M B R z p s t) :=
  defined_force5_l M (eq_force_m (.bound 5) (.bound 4) (.bound 3) (.bound 0) (.bound 2) (.bound 1))
    (eq_force_m_freeClosed _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl)
    (fun ρ => eq_force_sat_l M hE ρ _ _ _ _ _ _) B R z s t

theoremₛ mem_force_defined_l (hE B R z s t) :
    Defined_d M (fun p => Mem_force_d M B R z p s t) :=
  defined_force5_l M (mem_force_m (.bound 5) (.bound 4) (.bound 3) (.bound 0) (.bound 2) (.bound 1))
    (mem_force_m_freeClosed _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl)
    (fun ρ => mem_force_sat_l M hE ρ _ _ _ _ _ _) B R z s t

variable {M} {B R z : M.Domain} {U : M.Domain → Prop}

theoremₛ generic_pick_sep_l (sep) (hU : Generic_d M B R z U)
    {P} (hP : Defined_d M P) {p} (hp : U p)
    (hd : Dense_d M B R z P p) : ∃ q, U q ∧ P q := by
  obtain_dep ⟨D, hD⟩ := defined_set_sep_l M sep hP B
  obtain_dep ⟨q, hq, hqD⟩ := hU.meets p hp D (fun q hq => by
    obtain_dep ⟨r, hr, hP⟩ := hd q hq
    exact ⟨r, hr, (hD r).mpr ⟨hr.1, hP⟩⟩)
  exact ⟨q, hq, ((hD q).mp hqD).2⟩

theoremₛ generic_pick_l (hZF hU)
    .. (hP) (hp hd) : ∃ q, U q ∧ P q := by balance [generic_pick_sep_l, ZF.separates_l]

theoremₛ generic_decide_sep_l (O : Cond_order_d M B R z) (hE sep hU) .. (hP) :
    (∃ p, U p ∧ P p) ∨ (∃ p, U p ∧ Neg_d M B R z P p) := by
  classical
  obtain_dep ⟨p, hp⟩ := hU.inhabited
  obtain_dep ⟨q, hq, hd⟩ := generic_pick_sep_l sep hU (defined_decide_l M hE hP B R z) hp (by
    intro q hq
    by_cases h : ∃ r, Below_d M B R z r q ∧ P r
    · obtain_dep ⟨r, hr, hP⟩ := h
      exact ⟨r, hr, Or.inl hP⟩
    · exact ⟨q, below_refl_l O hq.1 hq.2.1, Or.inr (fun r hr hP => h ⟨r, hr, hP⟩)⟩)
  exact hd.elim (fun h => Or.inl ⟨q, hq, h⟩) (fun h => Or.inr ⟨q, hq, h⟩)

theoremₛ generic_decide_l (O hZF hU) .. (hP) :
    (∃ p, U p ∧ P p) ∨ (∃ p, U p ∧ Neg_d M B R z P p) :=
  generic_decide_sep_l O hZF.1 (ZF.separates_l hZF) hU hP

theoremₛ generic_neg_sep_l (O hE sep hU) ..
    (hP) (hl : Lower_d M B R z P) :
    (∃ p, U p ∧ Neg_d M B R z P p) ↔ ¬ ∃ p, U p ∧ P p := by
  constructor
  · rintro ⟨p, hp, hn⟩ ⟨q, hq, hP⟩
    obtain_dep ⟨r, hr, hrp, hrq⟩ := hU.directed p q hp hq
    have hr' := hU.proper r hr
    exact hn r ⟨hr'.1, hr'.2, hrp⟩ (hl q r (hU.proper q hq).1 ⟨hr'.1, hr'.2, hrq⟩ hP)
  · exact fun h => (generic_decide_sep_l O hE sep hU hP).elim (False.elim ∘ h) id

theoremₛ generic_neg_l (O hZF hU) .. (hP hl) :
    (∃ p, U p ∧ Neg_d M B R z P p) ↔ ¬ ∃ p, U p ∧ P p := by
  balance [generic_neg_sep_l, ZF.separates_l, hZF.1]

end YesMetaZFC.Model.Forcing.Internal
