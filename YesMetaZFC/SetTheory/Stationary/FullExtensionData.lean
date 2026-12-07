import YesMetaZFC.SetTheory.Stationary.FullTowerValue
import YesMetaZFC.Model.Forcing.Extension.GenericSet
import YesMetaZFC.SetTheory.Notation
import YesMetaZFC.Model.SetTheory.ProjectBounded
import YesMetaZFC.Model.SetTheory.Internal.Quotient

section _merged_0_FullExtensionSyntax
/-! # 有界原始塔商的实际地面比较表

比较在地模型中完成，然后把全部比较条件集收集成真实函数表。扩张只读取
这张地面表与真实泛型集合的交，不把地面平稳性或满足关系误当作向上绝对。
-/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}}

section
variable (hE : Extensional M) (k : Bool)

set_predicate Fe_rel_d / fe_rel_m (x y) in M using hE :=
  ⟪if k then Formula.satisfies_extensionalEq_iff_eq(x, y) else x ∈ y⟫

end

@[simp] theorem fe_rel_closed_l (k : Bool) {d} (x y : Term d)
    (hx : x.freeSupport = []) (hy : y.freeSupport = []) : (fe_rel_m k x y).FreeClosed := by
  cases k <;> simp -implicitDefEqProofs [fe_rel_m, Formula.extensionalEq,
    Definitional.Formula.FreeClosed, hx, hy]

private theorem fe_eval_sat_l (hZF : M.Models ZF) {d} (ρ : Env M d) (X F z x : Term d) :
    Formula.satisfies ρ (ft_eval_m (𝒞 := kpair_convention_l) X F z x) ↔
      ∃ t, Sp_inter_d (X.eval ρ) (z.eval ρ) t ∧ Rd_entry_d t (x.eval ρ) (F.eval ρ) :=
  ft_eval_sat_l (kp_pair_l (ZF.modelsKP hZF)) ρ X F z x

section
variable (hZF : M.Models ZF) (k : Bool)

set_predicate Fe_at_d / fe_at_m (X Y f g a) in M using hZF, hZF.1 :=
  ⟪∀ z, z ∈ a → ∃ x y, fe_eval_sat_l(X, f, z, x) ∧ fe_eval_sat_l(Y, g, z, y) ∧ fe_rel_sat_l[k] (x, y)⟫

end

section
variable (hZF : M.Models ZF) (k : Bool)

set_predicate Fe_compare_d / fe_compare_m (V a f g) in M using hZF, hZF.1 :=
  ⟪∃ A B X Y,
    fn0_sat_l(A, V, f) ∧ fn0_sat_l(B, V, g) ∧
    Formula.satisfies_isUnion_iff(X, A) ∧ Formula.satisfies_isUnion_iff(Y, B) ∧
    Ft_le_d(a, A) ∧ Ft_le_d(a, B) ∧ Fe_at_d[k] (X, Y, f, g, a)⟫

end

/-- 给定两张真实有界代表图，比较表的定义正好恢复原始商的逐点证书。 -/
theorem fe_compare_read_l (hZF : M.Models ZF) {G : M.Domain → Prop}
    {r s : Ft_rep_m (kp_pair_l (ZF.modelsKP hZF)) G} {V a : M.Domain} (k : Bool)
    (fr : Fn0_d r.condition V r.graph) (fs : Fn0_d s.condition V s.graph) :
    Fe_compare_d k V a r.graph s.graph ↔ Ft_le_d (M := M) a r.condition ∧
      Ft_le_d (M := M) a s.condition ∧ Ft_at_d (kp_pair_l (ZF.modelsKP hZF)) (Fe_rel_d k) a r s := by
  constructor
  · rintro ⟨A, B, X, Y, hA, hB, hX, hY, ar, bs, truth⟩
    have ea := hA.domain_eq_l hZF.1 fr
    have eb := hB.domain_eq_l hZF.1 fs
    subst A B
    have ex := hX.eq hZF.1 r.union
    have ey := hY.eq hZF.1 s.union
    subst X Y
    exact ⟨ar, bs, truth⟩
  · rintro ⟨ar, bs, truth⟩
    exact_pack ⟨r.condition, s.condition, r.support, s.support, fr, fs, r.union, s.union, ar, bs, truth⟩

/-- 每对有界地面图的全部比较条件，是真实地面集合。 -/
theorem fe_comparison_set_l (hZF : M.Models ZF) (k : Bool) (V P f g : M.Domain) : ∃ D,
    ∀ a, M.mem a D ↔ M.mem a P ∧ Fe_compare_d k V a f g := by
  let ρ : Env M 3 := ⟨Fin.cases g (Fin.cases f (fun _ => V)), fun _ => P⟩
  let φ : UnarySchema 3 := { code := closedₛ fe_compare_m k (.bound 3) .newest (.bound 2) (.bound 1) }
  obtain_dep ⟨D, sep⟩ := ZF.separation_exists_d hZF φ ρ P
  exact ⟨D, fun a => (sep a).trans (and_congr_right fun _ => readₛ fe_compare_sat_l hZF k ..)⟩

noncomputable def Fe_table_d (k : Bool) (V P J W Q T : M.Domain) : Prop :=
  (∀ w, M.mem w W ↔ ∃ f, M.mem f J ∧ ∃ g, M.mem g J ∧ KPair_d M w f g) ∧
  M.IsPowerSetOf Q P ∧ Fn0_d W Q T ∧ ∀ w D, Rd_entry_d w D T →
    ∀ a, M.mem a D ↔ M.mem a P ∧ ∃ f g, KPair_d M w f g ∧ Fe_compare_d k V a f g

section
variable (hZF : M.Models ZF) (k : Bool)

set_predicate fe_table_value_native_d / fe_table_value_m (V P w D) in M using hZF, hZF.1 satisfies fe_table_value_native_sat_l :=
  ⟪∀ a,
    a ∈ D ↔ (a ∈ P ∧ (∃ f g,
    KPair_d(w, f, g) ∧ Fe_compare_d[k] (V, a, f, g)))⟫

end

theorem fe_table_value_sat_l (hZF : M.Models ZF) (k : Bool) {d} (ρ : Env M d) (V P w D : Term d) :
    Formula.satisfies ρ (fe_table_value_m k V P w D) ↔ ∀ a,
      M.mem a (D.eval ρ) ↔ M.mem a (P.eval ρ) ∧ ∃ f g,
        KPair_d M (w.eval ρ) f g ∧ Fe_compare_d k (V.eval ρ) a f g :=
  fe_table_value_native_sat_l hZF k ρ V P w D

/-- 所有有界地面代表的比较条件集收集成同一张真实函数表。 -/
theorem fe_table_exists_l (hZF : M.Models ZF) (k : Bool) (V P J : M.Domain) :
    ∃ W Q T, Fe_table_d k V P J W Q T := by
  let I := kp_pair_l (ZF.modelsKP hZF)
  obtain_dep ⟨W, product⟩ := ZF.exists_cartesianProduct hZF I J J
  obtain_dep ⟨Q, power⟩ := ZF.exists_powerSet hZF P
  let ρ : Env M 2 := ⟨Fin.cases P (fun _ => V), fun _ => V⟩
  let φ : BinarySchema 2 := { code := closedₛ fe_table_value_m k (.bound 3) (.bound 2) (.bound 1) .newest }
  have sat w D : φ.denote ρ w D ↔ ∀ a,
      M.mem a D ↔ M.mem a P ∧ ∃ f g, KPair_d M w f g ∧ Fe_compare_d k V a f g :=
    readₛ fe_table_value_sat_l hZF k ..
  have total w (hw : M.mem w W) : ∃ D, φ.denote ρ w D := by
    obtain_dep ⟨f, _, g, _, code⟩ := (product w).mp hw
    obtain_dep ⟨D, read⟩ := fe_comparison_set_l hZF k V P f g
    refine ⟨D, (sat w D).mpr (fun a => (read a).trans (and_congr_right fun _ => ?_))⟩
    exact ⟨fun h => ⟨f, g, code, h⟩, fun ⟨f', g', code', h⟩ => by
      obtain ⟨rfl, rfl⟩ := I.injective code code'
      exact h⟩
  obtain_dep ⟨T, fn, graph⟩ := ZF.exists_setFunctionFromTo_of_denote hZF I φ ρ total
    (fun w _ D E hD hE => hZF.1.eq_of_same_members D E (fun a =>
      ((sat w D).mp hD a).trans ((sat w E).mp hE a).symm))
    (fun w D _ hD => (power D).mpr (fun a ha => (((sat w D).mp hD a).mp ha).1))
  exact_pack ⟨W, Q, T, product, power, fn0_of_function_l (ZF.modelsKP hZF) fn,
    fun w D edge => (sat w D).mp ((graph w D).mp edge).2⟩

set_predicate_rule fe_pair := kpair_sat_l

/-- 扩张只检查地面比较表的值是否遇到真实泛型集合。 -/
set_predicate Fe_selected_d / fe_selected_m (H T f g) in M :=
  ⟪∃ w D a, fe_pair(w, f, g) ∧ st_entry(w, D, T) ∧ a ∈ H ∧ a ∈ D⟫

theorem fe_selected_relation_l (hZF : M.Models ZF) (A H T : M.Domain) : ∃ R,
    M.IsSetRelationOn (kp_pair_l (ZF.modelsKP hZF)) R A ∧ ∀ f g,
      Rd_entry_d f g R ↔ M.mem f A ∧ M.mem g A ∧ Fe_selected_d H T f g := by
  let ρ : Env M 2 := ⟨Fin.cases T (fun _ => H), fun _ => A⟩
  let φ : BinarySchema 2 := { code := closedₛ fe_selected_m (.bound 3) (.bound 2) (.bound 1) .newest }
  obtain_dep ⟨R, rel, read⟩ := ZF.exists_setRelationOn_of_denote hZF (kp_pair_l (ZF.modelsKP hZF)) φ ρ A
  exact ⟨R, rel, fun f g => (read f g).trans
    (and_congr_right fun _ => and_congr_right fun _ => readₛ fe_selected_sat_l hZF.1 ..)⟩

end YesMetaZFC.SetTheory.Stationary
end _merged_0_FullExtensionSyntax

section _merged_1_FullExtensionData
/-! # 泛型扩张中的真实有界代表集

地面比较表保留全部非绝对信息；扩张内的代表、比较关系和等价类均由实际
分离与替换产生。规范嵌入的完整成员方程保证没有混入新的地面函数图。
-/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal
open YesMetaZFC.Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {E : Structure.{v}}

theorem fe_fn_image_l (hM : Extensional M) (hE : Extensional E)
    (e : M.Domain → E.Domain) (inj : Function.Injective e)
    (full : ∀ a y, E.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y) (a V f : M.Domain) :
    Fn0_d a V f ↔ Fn0_d (e a) (e V) (e f) := by
  let ρ : Env M 3 := ⟨fun i => [a,V,f].get i,fun _ => a⟩
  exact (fn0_sat_l hM ρ (.bound 0) (.bound 1) (.bound 2)).symm.trans
    ((delta0_image_l e inj full (fn0_delta_l ..) ρ).trans (fn0_sat_l hE _ _ _ _))

noncomputable def Fe_allowed_d (J V H A : E.Domain) : Prop := ∀ f,
  E.mem f A ↔ E.mem f J ∧ ∃ a, E.mem a H ∧ Fn0_d a V f

theorem fe_allowed_exists_l (hZF : E.Models ZF) (J V H : E.Domain) :
    ∃ A, Fe_allowed_d J V H A := by
  let ρ : Env E 2 := ⟨Fin.cases H (fun _ => V), fun _ => V⟩
  let φ : UnarySchema 2 := { code := closedₛ .existsE (.conj (.mem .newest (.bound 2))
    (fn0_m .newest (.bound 3) (.bound 1))) }
  obtain_dep ⟨A, read⟩ := ZF.separation_exists_d hZF φ ρ J
  refine ⟨A, fun f => (read f).trans (and_congr_right fun _ => ?_)⟩
  simp only [schema_read, φ, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
    Formula.satisfies_mem_iff, fn0_sat_l hZF.1]
  rfl

theorem fe_allowed_read_l (hM : Extensional M) (hE : Extensional E)
    (e : M.Domain → E.Domain) (inj : Function.Injective e)
    (full : ∀ a y, E.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    {G : M.Domain → Prop} {J V : M.Domain} {H A : E.Domain}
    (generic : ∀ y, E.mem y H ↔ ∃ a, G a ∧ e a = y) (allowed : Fe_allowed_d (e J) (e V) H A)
    (f : M.Domain) : E.mem (e f) A ↔ M.mem f J ∧ ∃ a, G a ∧ Fn0_d a V f := by
  rw [allowed, image_member_l e inj full]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨b, hb, fn⟩
    obtain ⟨a, ha, rfl⟩ := (generic b).mp hb
    exact ⟨a, ha, (fe_fn_image_l hM hE e inj full a V f).mpr fn⟩
  · rintro ⟨a, ha, fn⟩
    exact ⟨e a, (generic (e a)).mpr ⟨a, ha, rfl⟩, (fe_fn_image_l hM hE e inj full a V f).mp fn⟩

theorem fe_selected_read_l (hZF : M.Models ZF) (hE : Extensional E)
    (e : M.Domain → E.Domain) (inj : Function.Injective e)
    (full : ∀ a y, E.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    {G : M.Domain → Prop} {H : E.Domain} (generic : ∀ y, E.mem y H ↔ ∃ a, G a ∧ e a = y)
    {k : Bool} {V P J W Q T f g : M.Domain} (table : Fe_table_d k V P J W Q T)
    (proper : ∀ a, G a → M.mem a P) (hf : M.mem f J) (hg : M.mem g J) :
    Fe_selected_d H (e T) (e f) (e g) ↔ ∃ a, G a ∧ Fe_compare_d k V a f g := by
  let I := kp_pair_l (ZF.modelsKP hZF)
  have entries := image_entries_l e full (fn0_function_l (ZF.modelsKP hZF) table.2.2.1).1.1
  have read {w D} (code : KPair_d M w f g) (edge : Rd_entry_d w D T) (a) :
      M.mem a D ↔ M.mem a P ∧ Fe_compare_d k V a f g := by
    apply (table.2.2.2 w D edge a).trans
    exact and_congr_right fun _ =>
      ⟨fun ⟨f',g',code',h⟩ => by
        obtain ⟨rfl,rfl⟩ := I.injective code code'
        exact h, fun h => ⟨f,g,code,h⟩⟩
  constructor
  · rintro ⟨w,D,b,code,edge,hb,bd⟩
    obtain_dep ⟨w₀,D₀,edge₀,rfl,rfl⟩ := (entries w D).mp edge
    obtain ⟨a,ha,rfl⟩ := (generic b).mp hb
    obtain_dep ⟨f₀,_,g₀,_,code₀⟩ := (table.1 w₀).mp (table.2.2.1.bound_l edge₀).1
    obtain_dep ⟨ef,eg⟩ := kpair_injective_l E (image_kpair_l e full code₀) code
    have ef := inj ef
    have eg := inj eg
    subst f₀ g₀
    exact ⟨a,ha,((read code₀ edge₀ a).mp ((image_member_l e inj full).mp bd)).2⟩
  · rintro ⟨a,ha,comp⟩
    obtain_dep ⟨w,code⟩ := I.total f g
    have hw := (table.1 w).mpr ⟨f,hf,g,hg,code⟩
    obtain_dep ⟨D,_,edge⟩ := table.2.2.1.2.1 w hw
    exact_pack ⟨e w,e D,e a,image_kpair_l e full code,
      (image_entry_iff_l e inj full (KP.exists_pair (ZF.modelsKP hZF)) hE w D T).mp edge,
      (generic (e a)).mpr ⟨a,ha,rfl⟩,
      (image_member_l e inj full).mpr ((read code edge a).mpr ⟨proper a ha,comp⟩)⟩

/-- 允许的实际图给出原始塔代表，不从存在性选择全局代表函数。 -/
theorem fe_allowed_rep_l (hZF : M.Models ZF) (hE : Extensional E)
    (e : M.Domain → E.Domain) (inj : Function.Injective e)
    (full : ∀ a y, E.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    {G : M.Domain → Prop} {J V : M.Domain} {H A : E.Domain}
    (generic : ∀ y, E.mem y H ↔ ∃ a, G a ∧ e a = y) (allowed : Fe_allowed_d (e J) (e V) H A)
    {x : E.Domain} (hx : E.mem x A) : ∃ r : Ft_rep_m (kp_pair_l (ZF.modelsKP hZF)) G,
      M.mem r.graph J ∧ Fn0_d r.condition V r.graph ∧ e r.graph = x := by
  obtain ⟨f,hf,rfl⟩ := (full J x).mp ((allowed x).mp hx).1
  obtain_dep ⟨_,a,ha,fn⟩ := (fe_allowed_read_l hZF.1 hE e inj full generic allowed f).mp hx
  obtain_dep ⟨X,hX⟩ := KP.exists_union (ZF.modelsKP hZF) a
  have fun' := fn0_function_l (ZF.modelsKP hZF) fn
  exact ⟨⟨a,X,hX,f,fun'.1,fun'.2.1,ha⟩,hf,fn,rfl⟩

theorem fe_selected_atom_l (hZF : M.Models ZF) (hE : Extensional E)
    (e : M.Domain → E.Domain) (inj : Function.Injective e)
    (full : ∀ a y, E.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    {G : M.Domain → Prop} {H : E.Domain} (generic : ∀ y, E.mem y H ↔ ∃ a, G a ∧ e a = y)
    {k : Bool} {V P J W Q T : M.Domain} (table : Fe_table_d k V P J W Q T)
    (proper : ∀ a, G a → M.mem a P) {r s : Ft_rep_m (kp_pair_l (ZF.modelsKP hZF)) G}
    (hr : M.mem r.graph J) (hs : M.mem s.graph J)
    (fr : Fn0_d r.condition V r.graph) (fs : Fn0_d s.condition V s.graph) :
    Fe_selected_d H (e T) (e r.graph) (e s.graph) ↔
      Ft_atom_d (kp_pair_l (ZF.modelsKP hZF)) (Fe_rel_d k) r s := by
  apply (fe_selected_read_l hZF hE e inj full generic table proper hr hs).trans
  exact exists_congr fun a => and_congr_right fun _ => fe_compare_read_l hZF k fr fs

end YesMetaZFC.SetTheory.Stationary
end _merged_1_FullExtensionData
