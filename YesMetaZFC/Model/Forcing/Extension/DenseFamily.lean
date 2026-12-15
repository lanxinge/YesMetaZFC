import YesMetaZFC.Model.Forcing.Maximum.UniqueRules
import YesMetaZFC.Model.Forcing.Reflection.Criterion
import YesMetaZFC.Model.Forcing.Proper.Master.Syntax
import YesMetaZFC.Model.Forcing.TwoStep.Basic
import YesMetaZFC.Tactic.DSL.SetTheory.Predicate
import YesMetaZFC.Tactic.Witness.Let

/-! # 7.23 所需的地模型稠密集名称库

先在地模型中取条件集名称的混合闭库，再分离全局被迫为稠密集的名称。
任意泛型扩张中的稠密集先正规化到该库，再用条件集本身作后备见证修补。
因此同一个地模型集合覆盖所有扩张中的稠密集；不枚举整个地模型，也不使用
宿主幂集代替模型幂集。
-/
namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}} {B R z A T : M.Domain}

noncomputable def dn_s : UnarySchema 2 := {
  code := closedₛ dense_set_m (.bound 1) (.bound 2) (.bound 1) .newest }

/-- 条件域本身是稠密集；排除值取域本身，由基础公理保证它不是条件。 -/
theoremₛ dense_full_force_l (O : Cond_order_d M B R z) (hZF : M.Models ZF)
    (hA : Name_d M B A) (hT : Name_d M B T) {p} (hp : M.mem p B) (hz : p ≠ z)
    (pre : Forces_d M B R z (preord_m .newest (.bound 1)) (ord_env_l M A T) p) :
    Forces_d M B R z dn_s.code.erase ((ord_env_l M A T).push A) p := by
  let φ : Formula 1 2 := preord_m .newest (.bound 1)
  let e : Fin 2 → Term 3 := Fin.cases (.bound 1) (fun _ => .bound 2)
  let ψ := φ.bind e
  let ρ := (ord_env_l M A T).push A
  have hc : ψ.FreeClosed := (Definitional.Formula.freeClosed_bind_iff_of_closed _
    (Fin.cases rfl (fun _ => rfl)) _).mpr (preord_m_freeClosed _ _ rfl rfl)
  have names : ∀ a : Term 3, Name_d M B (a.eval ρ) := by
    intro a
    cases a with
    | free _ => exact hT
    | bound i => exact Fin.cases hA (Fin.cases hA (fun _ => hT)) i
  have forced : Forces_d M B R z ψ ρ p := (forces_bind_l hZF.1 φ e ρ p).mpr
    ((forces_env_l hZF.1 φ (preord_m_freeClosed _ _ rfl rfl) (ord_env_l M A T)
      (Definitional.Env.substitute ρ e) (Fin.cases rfl (fun _ => rfl)) p).mp pre)
  let α : Formula 1 3 := .conj ψ (Formula.extensionalEq .newest (.bound 1))
  have hcα : α.FreeClosed := ⟨hc, fun | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl⟩
  have hα : Forces_d M B R z α ρ p := (forces_conj_l _ _ _ _).mpr
    ⟨forced, (code_eq_l M hZF.1 B R z .newest (.bound 1) ρ p).mpr (fillₛ eq_force_refl_l via [hp, hA])⟩
  have rule := forces_zf_valid_l O hZF (.imp α dn_s.code.erase) ⟨hcα, dn_s.code.closed⟩
    (fun N hN η => by
      simp only [schema_read, Formula.satisfies_imp_iff, α, Formula.satisfies_conj_iff, ψ, Formula.satisfies_bind,
        φ, preord_sat_l hN.1, Formula.satisfies_extensionalEq_iff_eq hN.1, dn_s, dense_set_sat_l N hN.1]
      intro ⟨h, eq⟩
      rw [eq]
      exact ⟨fun q hq => ⟨hq, fun eq => KP.mem_irrefl_d (ZF.modelsKP hN) _ (eq ▸ hq)⟩,
        fun q hq hz => ⟨q, ⟨hq, hz, h.1 q hq⟩, hq⟩⟩)
    ρ (fun i => names (.bound i)) hp hz
  balance [forces_mp_l, (forces_regular_l O hZF α ρ names).1, forces_regular_l, hZF.1]

section
variable (hE : Extensional M)

private set_predicate Dn_member_d / dn_member_m (B R z A T s) in M using hE :=
  ⟪force_all_anchor_sat_l[⟨dn_s.code.erase, dn_s.code.closed⟩] (rowₛ[s, A, T], B, R, z)⟫

end

private theoremₛ dn_row_iff_l (hE : Extensional M) (B R z A T s : M.Domain)
    {f : Fin 3 → M.Domain} (hf0 : f 0 = s) (hf1 : f 1 = A) (hf2 : f 2 = T) :
    (∀ p, M.mem p B → p ≠ z →
      Forces_d M B R z dn_s.code.erase ⟨f, fun _ => B⟩ p) ↔
    ∀ p, M.mem p B → p ≠ z →
      Forces_d M B R z dn_s.code.erase ((ord_env_l M A T).push s) p := by
  apply forall_congr'; intro p
  apply imp_congr_right; intro _
  apply imp_congr_right; intro _
  exact forces_env_l hE dn_s.code.erase dn_s.code.closed _ _
    (Fin.cases hf0 (Fin.cases hf1 (Fin.cases hf2 (fun i => Fin.elim0 i)))) p

/-- 一次在地模型中装配名称库，并证明它覆盖任意实际泛型扩张中的全部稠密集。 -/
theoremₛ dense_names_l (O hZF hA hT)
    (pre : ∀ p, M.mem p B → p ≠ z →
      Forces_d M B R z (preord_m .newest (.bound 1)) (ord_env_l M A T) p) :
    ∃ W D, Name_pool_d M B A A W ∧
      (∀ s, M.mem s D ↔ M.mem s W ∧ ∀ p, M.mem p B → p ≠ z →
        Forces_d M B R z dn_s.code.erase ((ord_env_l M A T).push s) p) ∧
      ∀ U, Generic_d M B R z U → ∀ C S K : (extension_l M hZF B R z U).Domain,
        Qval_d M B R z U A C → Qval_d M B R z U T S →
        Dense_set_d (extension_l M hZF B R z U) C S C K →
        ∃ s, M.mem s D ∧ Qval_d M B R z U s K := by
  let ρ := ord_env_l M A T
  have fallback p hp hz := dense_full_force_l O hZF hA hT hp hz (pre p hp hz)
  obtain_dep ⟨W, pool⟩ := name_pool_exists_l M hZF hA hA
  letₛ D := ⟪s ∈ W | dn_member_sat_l(B, R, z, A, T, s)⟫
  have hd' s : M.mem s D ↔ M.mem s W ∧ ∀ p, M.mem p B → p ≠ z →
      Forces_d M B R z dn_s.code.erase (ρ.push s) p :=
    (hD s).trans (and_congr_right fun _ => dn_row_iff_l hZF.1 B R z A T s rfl rfl rfl)
  refine ⟨W, D, pool, hd', ?_⟩
  intro U generic C S K valueA valueT dense
  obtain_dep ⟨s, _, value⟩ := value_name_l K
  have ⟨H, hull, bound⟩ := pool
  obtain_dep ⟨q, _, hq, _, valueq⟩ := normalize_name_l O hZF generic hull.closed hull.left value valueA
    (fun x hx => (dense.1 x hx).1)
  have hqW : M.mem q W := (bound q).mpr (fun p hp => by
    obtain_dep ⟨a, b, ha, hb, pair⟩ := hq p hp
    exact ⟨a, b, pair, ha, hb⟩)
  let E := extension_l M hZF B R z U
  let η : Env E 3 := (ord_env_l E C S).push K
  have values : Env_val_d hZF (ρ.push q) η := by
    intro a
    cases a with
    | free _ => exact valueT
    | bound i => exact Fin.cases valueq (Fin.cases valueA (fun _ => valueT)) i
  have truth : Formula.satisfies η dn_s.code.erase := by
    simp only [schema_read, dn_s]
    balance [Iff.mpr _ dense, dense_set_sat_l, extension_ext_l]
  obtain_dep ⟨p, hp, forced⟩ := (forcing_truth_l O hZF generic dn_s.code.erase dn_s.code.closed (ρ.push q) η values).mpr truth
  obtain_dep ⟨a, ha, all, eq⟩ := name_pool_patch_l O hZF dn_s ρ (Fin.cases hA (fun _ => hT))
    pool hqW pool.left fallback
  obtain_dep ⟨V, hv⟩ := name_value_l (R := R) (z := z) (U := U) (show Name_d M B a from ⟨W, ha, pool.closed⟩)
  have same : V = K := (qval_eq_l O hZF generic hv valueq).mp ⟨p, hp, eq p (generic.proper p hp).1 forced⟩
  exact ⟨a, (hd' a).mpr ⟨ha, all⟩, same ▸ hv⟩

end YesMetaZFC.Model.Forcing.Internal

/-! ## 固定规范名字族的覆盖及完整一阶规格

名字库与全局稠密名字子族均由成员方程唯一确定。故已有库与子族可直接
复用稠密名字构造的覆盖定理，无须重新假设扩张中的覆盖。
-/
namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}}

noncomputable def Dn_family_d (B R z A T W D : M.Domain) : Prop := ∀ s, M.mem s D ↔ M.mem s W ∧
  ∀ p, M.mem p B → p ≠ z → Forces_d M B R z dn_s.code.erase ((ord_env_l M A T).push s) p

set_predicate Dn_family_check_d / dn_family_m (B R z A T W D) in M satisfies dn_family_read_l :=
  ⟪∀ s, s ∈ D ↔ s ∈ W ∧
    force_all_anchor_sat_l[⟨dn_s.code.erase,dn_s.code.closed⟩] (rowₛ[s,A,T], B, R, z)⟫

@[simp] theoremₛ dn_family_closed_l {n} (B R z A T W D : Term n)
    (hB : B.freeSupport = []) (hR : R.freeSupport = []) (hz : z.freeSupport = [])
    (hA : A.freeSupport = []) (hT : T.freeSupport = []) (hW : W.freeSupport = []) (hD : D.freeSupport = []) :
    (dn_family_m B R z A T W D).FreeClosed := by balance [dn_family_m_freeClosed]

theoremₛ dn_family_sat_l (hE : Extensional M) .. (ρ : Env M n) (B R z A T W D) :
    Formula.satisfies ρ (dn_family_m B R z A T W D) ↔
      Dn_family_d (B.eval ρ) (R.eval ρ) (z.eval ρ) (A.eval ρ) (T.eval ρ) (W.eval ρ) (D.eval ρ) := by
  simp only [dn_family_read_l hE, Dn_family_check_d, Dn_family_d]
  exact forall_congr' fun s => iff_congr Iff.rfl (and_congr_right fun _ =>
    dn_row_iff_l hE _ _ _ _ _ s rfl rfl rfl)

theoremₛ Name_pool_d.dense_cover_l {B R z A T W D : M.Domain}
    (O : Cond_order_d M B R z) (hZF : M.Models ZF) (pool : Name_pool_d M B A A W)
    (hT : Name_d M B T) (pre : ∀ p, M.mem p B → p ≠ z →
      Forces_d M B R z (preord_m .newest (.bound 1)) (ord_env_l M A T) p)
    (family : Dn_family_d B R z A T W D)
    {G : M.Domain → Prop} (generic : Generic_d M B R z G)
    {P U K : (extension_l M hZF B R z G).Domain}
    (valueA : Qval_d M B R z G A P) (valueT : Qval_d M B R z G T U)
    (dense : Dense_set_d (extension_l M hZF B R z G) P U P K) :
    ∃ s, M.mem s D ∧ Qval_d M B R z G s K := by
  obtain_dep ⟨W',D',pool',family',cover⟩ := dense_names_l O hZF ⟨W,pool.left,pool.closed⟩ hT pre
  have eq := name_pool_unique_l M hZF.1 pool' pool
  subst W'
  have eq := hZF.1.eq_of_same_members D' D (fun s => (family' s).trans (family s).symm)
  exact eq ▸ cover G generic P U K valueA valueT dense

end YesMetaZFC.Model.Forcing.Internal
