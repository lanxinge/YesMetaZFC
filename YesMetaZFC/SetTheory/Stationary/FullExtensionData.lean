import YesMetaZFC.SetTheory.Stationary.FullExtensionSyntax
import YesMetaZFC.Model.SetTheory.ProjectBounded
import YesMetaZFC.Model.SetTheory.Internal.Quotient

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

def Fe_allowed_d (J V H A : E.Domain) : Prop := ∀ f,
  E.mem f A ↔ E.mem f J ∧ ∃ a, E.mem a H ∧ Fn0_d a V f

theorem fe_allowed_exists_l (hZF : E.Models ZF) (J V H : E.Domain) :
    ∃ A, Fe_allowed_d J V H A := by
  let ρ : Env E 2 := ⟨Fin.cases H (fun _ => V), fun _ => V⟩
  let φ : UnarySchema 2 := { code := closedₛ .existsE (.conj (.mem .newest (.bound 2))
    (fn0_m .newest (.bound 3) (.bound 1))) }
  obtain ⟨A, read⟩ := ZF.separation_exists_d hZF φ ρ J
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
    obtain ⟨w₀,D₀,edge₀,rfl,rfl⟩ := (entries w D).mp edge
    obtain ⟨a,ha,rfl⟩ := (generic b).mp hb
    obtain ⟨f₀,_,g₀,_,code₀⟩ := (table.1 w₀).mp (table.2.2.1.bound_l edge₀).1
    obtain ⟨ef,eg⟩ := kpair_injective_l E (image_kpair_l e full code₀) code
    have ef := inj ef
    have eg := inj eg
    subst f₀ g₀
    exact ⟨a,ha,((read code₀ edge₀ a).mp ((image_member_l e inj full).mp bd)).2⟩
  · rintro ⟨a,ha,comp⟩
    obtain ⟨w,code⟩ := I.total f g
    have hw := (table.1 w).mpr ⟨f,hf,g,hg,code⟩
    obtain ⟨D,_,edge⟩ := table.2.2.1.2.1 w hw
    exact ⟨e w,e D,e a,image_kpair_l e full code,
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
  obtain ⟨_,a,ha,fn⟩ := (fe_allowed_read_l hZF.1 hE e inj full generic allowed f).mp hx
  obtain ⟨X,hX⟩ := KP.exists_union (ZF.modelsKP hZF) a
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
