import YesMetaZFC.SetTheory.Notation.Predicate
import YesMetaZFC.Model.SetTheory.EM.FiniteTerm
import YesMetaZFC.Model.SetTheory.Internal.FiniteSource
import YesMetaZFC.Model.SetTheory.Internal.Hereditary

/-! # 标准原公式的真实弱 Skolem 标签

标准公式的末槽是输出变量；其内部编译证书由现有原 AST 编译器实际生成。
先把 Ssk_wit 精确还原为源结构的原公式，再在源语言中表达唯一值与默认点。
源公式不含外部的模型码、载体或弱 Skolem 图。
-/

namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

noncomputable def St_code_d {n : Nat} (ω : M.Domain) (φ : Formula 0 (n+1)) (a i : M.Domain) : Prop :=
  ∃ l F r, ∃ v : Fin (n+1) → M.Domain, Sformula_d I ω a l F r ∧
    (∀ j, Num_d j.val (v j)) ∧ Num_d n i ∧ Scompile_d I ω l F r v φ

/-- 编译标签是实际存在的内部对象，不从存在证明中提取宿主标签函数。 -/
theorem st_code_exists_l (hZF : M.Models ZF) {ω : M.Domain} (hω : M.IsOmega ω)
    {n : Nat} (φ : Formula 0 (n+1)) (hφ : φ.FreeClosed) : ∃ a i, St_code_d I ω φ a i := by
  obtain_dep ⟨a, l, F, r, v, ha, hv, compile⟩ := source_compile_l I hZF hω φ hφ
  exact_pack ⟨a, v (Fin.last n), l, F, r, v, ha, hv, hv (Fin.last n), compile⟩

/-- 输入在首 n 槽，输出在末槽；自由赋值保留为任意给定环境。 -/
noncomputable def St_env_m {N : Structure.{u}} {n : Nat} (e : FreeVarId → N.Domain)
    (w : Fin n → N.Domain) (x : N.Domain) : Env N (n+1) := ⟨Fin.lastCases x w, e⟩

noncomputable def St_pred_d {N : Structure.{u}} {n : Nat} (φ : Formula 0 (n+1))
    (e : FreeVarId → N.Domain) (w : Fin n → N.Domain) (x : N.Domain) : Prop :=
  Definitional.Semantics.satisfies Semantics.interpretation (St_env_m e w x) φ

noncomputable def St_unique_d {N : Structure.{u}} {n : Nat} (φ : Formula 0 (n+1))
    (e : FreeVarId → N.Domain) (w : Fin n → N.Domain) (x : N.Domain) : Prop :=
  St_pred_d φ e w x ∧ ∀ y, St_pred_d φ e w y → y = x

noncomputable def St_value_d {N : Structure.{u}} {n : Nat} (φ : Formula 0 (n+1))
    (e : FreeVarId → N.Domain) (w : Fin n → N.Domain) (u x : N.Domain) : Prop :=
  St_unique_d φ e w x ∨ ((¬ ∃ y, St_unique_d φ e w y) ∧ x = u)

/-- 标签只读取自己的前 n 个输入槽；缺项按原 fill 运算取默认点。 -/
noncomputable def St_pad_m {α : Type u} {n m : Nat} (u : α) (w : Fin m → α) : Fin n → α :=
  fun j => if h : j.val < m then w ⟨j.val, h⟩ else u

theorem st_pad_self_l {α : Type u} {n : Nat} (u : α) (w : Fin n → α) : St_pad_m u w = w := by
  funext j
  simp [St_pad_m, j.isLt]

section Model
variable (hZF : M.Models ZF) {ω c X R : M.Domain} (hω : M.IsOmega ω) (hM : Smdl_d I c X R)
local_alias "N" => smdl_structure_l I (R := R) (And.left (And.right hM))
include hZF hω

/-- 固定末槽的实际内部见证关系与标准原公式逐项一致。 -/
theorem St_code_d.witness_l {n m : Nat} {φ : Formula 0 (n+1)} {a i s : M.Domain}
    (code : St_code_d I ω φ a i) (u x : (N).Domain) (w : Fin m → (N).Domain)
    (e : FreeVarId → (N).Domain) (seq : Wt_seq_d I (fun j => (w j).val) s) :
    Ssk_wit_d I ω c X u.val a i s x.val ↔ St_pred_d φ e (St_pad_m u w) x := by
  obtain_dep ⟨l, F, r, v, ha, hv, hi, compile⟩ := code
  obtain_dep ⟨b, hb⟩ := num_exists_l (ZF.modelsKP hZF) m
  have hs := seq.function_l I (ZF.modelsKP hZF) hb (fun j => (w j).property)
  obtain_dep ⟨f, hf, hff⟩ := senv_fill_exists_l I hZF hs u.property
  obtain_dep ⟨g, hg, hgg⟩ := senv_update_exists_l I hZF hff (num_mem_l hZF.1 hω hi) x.property
  obtain_dep ⟨E, hE⟩ := ZF.exists_functionSpace hZF I ω X
  have params : ∀ j, M.PairMember I (v j) ((St_env_m e (St_pad_m u w) x).bound j).val g := by
    refine Fin.lastCases ?_ (fun j => ?_)
    · have he := num_unique_l hZF.1 (hv (Fin.last n)) hi
      simpa [St_env_m] using he.symm ▸ (hg.2 i x.val).mpr (Or.inl ⟨rfl, rfl⟩)
    · have hj : M.mem (v j.castSucc) i := num_lt_l hZF.1 (hv j.castSucc) hi j.isLt
      have hne : v j.castSucc ≠ i := fun he => KP.mem_irrefl_d (ZF.modelsKP hZF) i (he ▸ hj)
      simp only [St_env_m, Fin.lastCases_castSucc]
      apply (hg.2 _ _).mpr (Or.inr ⟨hne, ?_⟩)
      apply (hf.2 _ _).mpr ⟨num_mem_l hZF.1 hω (hv j.castSucc), ?_⟩
      by_cases hm : j.val < m
      · exact Or.inl ⟨num_lt_l hZF.1 (hv j.castSucc) hb hm,
          (seq.entries _ _).mpr ⟨⟨j.val, hm⟩, hv j.castSucc, by simp [St_pad_m, hm]⟩⟩
      · refine Or.inr ⟨?_, by simp [St_pad_m, hm]⟩
        intro hjb
        obtain_dep ⟨y, _, hy⟩ := hs.2.2 _ hjb
        obtain_dep ⟨k, hk, _⟩ := (seq.entries _ y).mp hy
        exact hm ((num_injective_l (ZF.modelsKP hZF) (hv j.castSucc) hk).symm ▸ k.isLt)
  exact (ssk_wit_decode_l I hZF.1 (num_mem_l hZF.1 hω hb) hs hf hg).trans
    ((satisfies_decode_l I hZF.1 hM ha hE).trans
      (compile X R hM.2.1 E hE g ((hE g).mpr hgg) (St_env_m e (St_pad_m u w) x) params))

theorem St_code_d.unique_l {n m : Nat} {φ : Formula 0 (n+1)} {a i s : M.Domain}
    (code : St_code_d I ω φ a i) (u x : (N).Domain) (w : Fin m → (N).Domain)
    (e : FreeVarId → (N).Domain) (seq : Wt_seq_d I (fun j => (w j).val) s) :
    Wsk_unique_d I ω c X u.val a i s x.val ↔ St_unique_d φ e (St_pad_m u w) x := by
  constructor
  · intro hx
    refine ⟨(code.witness_l I hZF hω hM u x w e seq).mp hx.2.1, ?_⟩
    intro y hy
    exact Subtype.ext (hx.2.2 y.val y.property ((code.witness_l I hZF hω hM u y w e seq).mpr hy))
  · intro hx
    refine ⟨x.property, (code.witness_l I hZF hω hM u x w e seq).mpr hx.1, ?_⟩
    intro y hy ht
    exact congrArg Subtype.val (hx.2 ⟨y, hy⟩ ((code.witness_l I hZF hω hM u ⟨y, hy⟩ w e seq).mp ht))

theorem St_code_d.value_l {n m : Nat} {φ : Formula 0 (n+1)} {a i s : M.Domain}
    (code : St_code_d I ω φ a i) (u x : (N).Domain) (w : Fin m → (N).Domain)
    (e : FreeVarId → (N).Domain) (seq : Wt_seq_d I (fun j => (w j).val) s) :
    Wsk_value_d I ω c X u.val a i s x.val ↔ St_value_d φ e (St_pad_m u w) u x := by
  have exists_unique : (∃ y, Wsk_unique_d I ω c X u.val a i s y) ↔ ∃ y, St_unique_d φ e (St_pad_m u w) y := by
    constructor
    · rintro ⟨y, hy⟩
      exact ⟨⟨y, hy.1⟩, (code.unique_l I hZF hω hM u ⟨y, hy.1⟩ w e seq).mp hy⟩
    · rintro ⟨y, hy⟩
      exact ⟨y.val, (code.unique_l I hZF hω hM u y w e seq).mpr hy⟩
  exact or_congr (code.unique_l I hZF hω hM u x w e seq)
    (and_congr (not_congr exists_unique) ⟨Subtype.ext, congrArg Subtype.val⟩)

end Model

/-- 真正的源语言等号正文；外延性只在语义定理中使用。 -/
noncomputable def st_eq_m {d} (x y : Term d) : Formula 0 d := source_core_l (Formula.extensionalEq x y)

theorem st_eq_closed_l {d} (x y : Term d) (hx : x.freeSupport = []) (hy : y.freeSupport = []) :
    (st_eq_m x y).FreeClosed := source_core_closed_l _ (by simp -implicitDefEqProofs [hx, hy])

theorem st_eq_sat_l {N : Structure.{u}} (hE : Extensional N) {d} (ρ : Env N d) (x y : Term d) :
    Definitional.Semantics.satisfies Semantics.interpretation ρ (st_eq_m x y) ↔ x.eval ρ = y.eval ρ :=
  (source_core_sat_l _ ρ).trans (Formula.satisfies_extensionalEq_iff_eq hE ρ x y)

noncomputable def st_apply_m {n d} (φ : Formula 0 (n+1)) (v : Fin n → Term d) (x : Term d) : Formula 0 d :=
  φ.bind (Fin.lastCases x v)

theorem st_apply_closed_l {n d} (φ : Formula 0 (n+1)) (hφ : φ.FreeClosed)
    (v : Fin n → Term d) (hv : ∀ i, (v i).freeSupport = []) (x : Term d) (hx : x.freeSupport = []) :
    (st_apply_m φ v x).FreeClosed := by
  apply (Definitional.Formula.freeClosed_bind_iff_of_closed _ ?_ φ).mpr hφ
  intro j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simpa using hx
  · simpa using hv i

theorem st_apply_sat_l {N : Structure.{u}} {n d} (ρ : Env N d) (φ : Formula 0 (n+1))
    (v : Fin n → Term d) (x : Term d) :
    Definitional.Semantics.satisfies Semantics.interpretation ρ (st_apply_m φ v x) ↔
      St_pred_d φ ρ.free (fun i => (v i).eval ρ) (x.eval ρ) := by
  rw [st_apply_m, Definitional.Semantics.satisfies_bind]
  have he : Definitional.Env.substitute ρ (Fin.lastCases x v) =
      St_env_m ρ.free (fun i => (v i).eval ρ) (x.eval ρ) := by
    apply congrArg (fun b => (⟨b, ρ.free⟩ : Env N (n+1)))
    funext j
    refine Fin.lastCases ?_ (fun i => ?_) j <;> simp [Definitional.Term.eval]
  exact he ▸ Iff.rfl

section
variable {N : Structure.{u}} {n : Nat} (φ : Formula 0 (n+1))

attribute [local simp] st_apply_closed_l st_eq_closed_l

set_predicate St_unique_formula_d / st_unique_m (v:assign[n] x) in N at_stage 0
    using φ satisfies st_unique_formula_l :=
  ⟪st_apply_sat_l(v,x) ∧ (∀ y, st_apply_sat_l(v,y) → st_eq_sat_l(y,x))⟫

set_predicate St_value_formula_d / st_value_m (v:assign[n] u x) in N at_stage 0
    using φ satisfies st_value_formula_l :=
  ⟪st_unique_formula_l(v,x) ∨ (¬ (∃ y, st_unique_formula_l(v,y)) ∧ st_eq_sat_l(x,u))⟫

end

theorem st_unique_closed_l {n d} (φ : Formula 0 (n+1)) (hφ : φ.FreeClosed)
    (v : Fin n → Term d) (hv : ∀ i, (v i).freeSupport = []) (x : Term d) (hx : x.freeSupport = []) :
    (st_unique_m φ v x).FreeClosed := by
  exact ⟨st_apply_closed_l φ hφ v hv x hx,
    st_apply_closed_l φ hφ _ (fun i => (Definitional.Term.freeSupport_weaken _).trans (hv i)) _ rfl,
    st_eq_closed_l _ _ rfl ((Definitional.Term.freeSupport_weaken _).trans hx)⟩

theorem st_value_closed_l {n d} (φ : Formula 0 (n+1)) (hφ : φ.FreeClosed)
    (v : Fin n → Term d) (hv : ∀ i, (v i).freeSupport = []) (u x : Term d)
    (hu : u.freeSupport = []) (hx : x.freeSupport = []) : (st_value_m φ v u x).FreeClosed :=
  ⟨st_unique_closed_l φ hφ v hv x hx,
    st_unique_closed_l φ hφ _ (fun i => (Definitional.Term.freeSupport_weaken _).trans (hv i)) _ rfl,
    st_eq_closed_l _ _ hx hu⟩

theorem st_unique_sat_l {N : Structure.{u}} (hE : Extensional N) {n d} (ρ : Env N d)
    (φ : Formula 0 (n+1)) (v : Fin n → Term d) (x : Term d) :
    Definitional.Semantics.satisfies Semantics.interpretation ρ (st_unique_m φ v x) ↔
      St_unique_d φ ρ.free (fun i => (v i).eval ρ) (x.eval ρ) := by
  simp only [st_unique_m, Definitional.Semantics.satisfies, st_apply_sat_l, st_eq_sat_l hE,
    Definitional.Term.eval_weaken, Definitional.Term.eval_newest]
  rfl

theorem st_value_sat_l {N : Structure.{u}} (hE : Extensional N) {n d} (ρ : Env N d)
    (φ : Formula 0 (n+1)) (v : Fin n → Term d) (u x : Term d) :
    Definitional.Semantics.satisfies Semantics.interpretation ρ (st_value_m φ v u x) ↔
      St_value_d φ ρ.free (fun i => (v i).eval ρ) (u.eval ρ) (x.eval ρ) := by
  simp only [st_value_m, Definitional.Semantics.satisfies, st_unique_sat_l hE, st_eq_sat_l hE,
    Definitional.Term.eval_weaken, Definitional.Term.eval_newest]
  rfl

end YesMetaZFC.SetTheory.Internal
