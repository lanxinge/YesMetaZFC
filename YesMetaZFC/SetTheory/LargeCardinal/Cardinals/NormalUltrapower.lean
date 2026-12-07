import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.NormalMeasure

/-! # 原测度上的普通原始类超幂

代表只取地面模型内部定义域为 κ 的真实函数图；不扩大为宿主全部函数，
也不把测度延拓到地面幂集以外。等价与成员直接按同一个 U 的大集定义。
本层只用滤子；正规性与低秩覆盖在后续实际种子证明中消费。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

structure Nu_rep_m (κ : M.Domain) where
  graph : M.Domain
  function : M.IsSetFunction I graph
  domain : M.IsDomainOf I κ graph

noncomputable def Nu_pred_atom_d {κ : M.Domain} (U : M.Domain → Prop) (R : M.Domain → M.Domain → Prop)
    (f g : Nu_rep_m I κ) : Prop := ∃ A, U A ∧ ∀ ξ, M.mem ξ A →
  ∃ x y, M.PairMember I ξ x f.graph ∧ M.PairMember I ξ y g.graph ∧ R x y

noncomputable abbrev Nu_atom_d {κ : M.Domain} (U : M.Domain) (R : M.Domain → M.Domain → Prop)
    (f g : Nu_rep_m I κ) := Nu_pred_atom_d I (fun A => M.mem A U) R f g

noncomputable abbrev Nu_eq_d {κ : M.Domain} (U : M.Domain) (f g : Nu_rep_m I κ) := Nu_atom_d I U Eq f g
noncomputable abbrev Nu_mem_d {κ : M.Domain} (U : M.Domain) (f g : Nu_rep_m I κ) := Nu_atom_d I U M.mem f g

noncomputable def Nu_const_d {κ : M.Domain} (x : M.Domain) (f : Nu_rep_m I κ) : Prop :=
  ∀ ξ, M.mem ξ κ → M.PairMember I ξ x f.graph

theorem Nu_rep_m.total_l {κ : M.Domain} (f : Nu_rep_m I κ) {ξ : M.Domain}
    (hξ : M.mem ξ κ) : ∃ x, M.PairMember I ξ x f.graph := (f.domain ξ).mp hξ

theorem Nu_eq_d.symm_l {κ U : M.Domain} {f g : Nu_rep_m I κ} (h : Nu_eq_d I U f g) :
    Nu_eq_d I U g f := by
  obtain_dep ⟨A, hA, h⟩ := h
  exact ⟨A, hA, fun ξ hξ => (h ξ hξ).elim fun x hx => hx.elim fun y hy =>
    ⟨y, x, hy.2.1, hy.1, hy.2.2.symm⟩⟩

theorem Nu_atom_d.flip_l {κ U : M.Domain} {R : M.Domain → M.Domain → Prop}
    {f g : Nu_rep_m I κ} (h : Nu_atom_d I U R f g) : Nu_atom_d I U (fun x y => R y x) g f := by
  obtain_dep ⟨A, hA, h⟩ := h
  exact ⟨A, hA, fun ξ hξ => (h ξ hξ).elim fun x hx => hx.elim fun y hy =>
    ⟨y, x, hy.2.1, hy.1, hy.2.2⟩⟩

variable {κ U : M.Domain} (hU : FilterZF.IsFilter_d (ℳ := M) κ U)
include hU

theorem nu_eq_refl_l (f : Nu_rep_m I κ) : Nu_eq_d I U f f := by
  refine ⟨κ, hU.2.1, fun ξ hξ => ?_⟩
  obtain ⟨x, hx⟩ := f.total_l I hξ
  exact ⟨x, x, hx, hx, rfl⟩

theorem Nu_eq_d.trans_l {f g h : Nu_rep_m I κ} (a : Nu_eq_d I U f g)
    (b : Nu_eq_d I U g h) : Nu_eq_d I U f h := by
  obtain_dep ⟨A, hA, a⟩ := a
  obtain_dep ⟨B, hB, b⟩ := b
  obtain_dep ⟨C, hC, ca, cb⟩ := hU.2.2.2 A B hA hB
  refine ⟨C, hC, fun ξ hξ => ?_⟩
  obtain_dep ⟨x, y, fx, gy, xy⟩ := a ξ (ca ξ hξ)
  obtain_dep ⟨y', z, gy', hz, yz⟩ := b ξ (cb ξ hξ)
  exact ⟨x, z, fx, hz, xy.trans ((g.function.2 ξ y y' gy gy').trans yz)⟩

theorem Nu_atom_d.left_l {R : M.Domain → M.Domain → Prop} {f f' g : Nu_rep_m I κ}
    (a : Nu_atom_d I U R f g) (b : Nu_eq_d I U f f') : Nu_atom_d I U R f' g := by
  obtain_dep ⟨A, hA, a⟩ := a
  obtain_dep ⟨B, hB, b⟩ := b
  obtain_dep ⟨C, hC, ca, cb⟩ := hU.2.2.2 A B hA hB
  refine ⟨C, hC, fun ξ hξ => ?_⟩
  obtain_dep ⟨x, y, fx, gy, xy⟩ := a ξ (ca ξ hξ)
  obtain_dep ⟨x', z, fx', fz, xz⟩ := b ξ (cb ξ hξ)
  exact ⟨z, y, fz, gy, (f.function.2 ξ x x' fx fx').trans xz ▸ xy⟩

theorem Nu_atom_d.right_l {R : M.Domain → M.Domain → Prop} {f g g' : Nu_rep_m I κ}
    (a : Nu_atom_d I U R f g) (b : Nu_eq_d I U g g') : Nu_atom_d I U R f g' :=
  ((a.flip_l I).left_l I hU b).flip_l I

theorem nu_atom_congr_l {R : M.Domain → M.Domain → Prop} {f g f' g' : Nu_rep_m I κ}
    (a : Nu_eq_d I U f f') (b : Nu_eq_d I U g g') :
    Nu_atom_d I U R f g ↔ Nu_atom_d I U R f' g' :=
  ⟨fun h => (h.left_l I hU a).right_l I hU b,
    fun h => (h.left_l I hU (a.symm_l I)).right_l I hU (b.symm_l I)⟩

noncomputable def nu_setoid_l : Setoid (Nu_rep_m I κ) where
  r := Nu_eq_d I U
  iseqv := ⟨nu_eq_refl_l I hU, fun h => h.symm_l I, fun h k => h.trans_l I hU k⟩

noncomputable abbrev Nu_raw_m := Quotient (nu_setoid_l I hU)

noncomputable def nu_class_l (f : Nu_rep_m I κ) : Nu_raw_m I hU := Quotient.mk _ f

noncomputable def nu_member_d (x y : Nu_raw_m I hU) : Prop :=
  Quotient.liftOn₂ x y (Nu_mem_d I U) (fun _ _ _ _ h k => propext (nu_atom_congr_l I hU h k))

theorem nu_class_eq_l (f g : Nu_rep_m I κ) :
    nu_class_l I hU f = nu_class_l I hU g ↔ Nu_eq_d I U f g :=
  ⟨Quotient.exact, fun h => Quotient.sound (s := nu_setoid_l I hU) h⟩

theorem nu_class_member_l (f g : Nu_rep_m I κ) :
    nu_member_d I hU (nu_class_l I hU f) (nu_class_l I hU g) ↔ Nu_mem_d I U f g := Iff.rfl

omit hU in
theorem nu_const_exists_l (hZF : M.Models ZF) (x : M.Domain) :
    ∃ f : Nu_rep_m I κ, Nu_const_d I x f := by
  obtain ⟨A, hA⟩ := KP.exists_singleton (ZF.modelsKP hZF) x
  obtain_dep ⟨f, hf, spec⟩ := ZF.exists_constantFunction hZF I (source := κ) ((hA x).mpr rfl)
  exact ⟨⟨f, hf.1, hf.2.1⟩, fun ξ hξ => (spec ξ x).mpr ⟨hξ, rfl⟩⟩

theorem nu_const_atom_l (proper : FilterZF.Proper_d (ℳ := M) U)
    {R : M.Domain → M.Domain → Prop} {x y : M.Domain} {f g : Nu_rep_m I κ}
    (hf : Nu_const_d I x f) (hg : Nu_const_d I y g) : Nu_atom_d I U R f g ↔ R x y := by
  constructor
  · rintro ⟨A, hA, h⟩
    obtain ⟨ξ, hξ⟩ := proper A hA
    obtain_dep ⟨v, w, fv, gw, vw⟩ := h ξ hξ
    exact f.function.2 ξ v x fv (hf ξ (hU.1 A hA ξ hξ)) ▸
      g.function.2 ξ w y gw (hg ξ (hU.1 A hA ξ hξ)) ▸ vw
  · exact fun h => ⟨κ, hU.2.1, fun ξ hξ => ⟨x, y, hf ξ hξ, hg ξ hξ, h⟩⟩

/-- 常值像关系有唯一商值；不从存在命题选取宿主全局函数。 -/
noncomputable def Nu_image_d (x : M.Domain) (q : Nu_raw_m I hU) : Prop :=
  ∃ f : Nu_rep_m I κ, Nu_const_d I x f ∧ nu_class_l I hU f = q

theorem nu_image_total_l (hZF : M.Models ZF) (x : M.Domain) : ∃ q, Nu_image_d I hU x q := by
  obtain ⟨f, hf⟩ := nu_const_exists_l I hZF (κ := κ) x
  exact ⟨nu_class_l I hU f, f, hf, rfl⟩

theorem nu_image_eq_l (proper : FilterZF.Proper_d (ℳ := M) U)
    {x y : M.Domain} {q r : Nu_raw_m I hU} (hx : Nu_image_d I hU x q) (hy : Nu_image_d I hU y r) :
    q = r ↔ x = y := by
  obtain ⟨f, hf, rfl⟩ := hx
  obtain ⟨g, hg, rfl⟩ := hy
  exact (nu_class_eq_l I hU f g).trans (nu_const_atom_l I hU proper hf hg)

theorem nu_image_member_l (proper : FilterZF.Proper_d (ℳ := M) U)
    {x y : M.Domain} {q r : Nu_raw_m I hU} (hx : Nu_image_d I hU x q) (hy : Nu_image_d I hU y r) :
    nu_member_d I hU q r ↔ M.mem x y := by
  obtain ⟨f, hf, rfl⟩ := hx
  obtain ⟨g, hg, rfl⟩ := hy
  exact nu_const_atom_l I hU proper hf hg

noncomputable def nu_structure_l (hZF : M.Models ZF) : Structure.{u} where
  Domain := Nu_raw_m I hU
  nonempty := by
    obtain ⟨x⟩ := M.nonempty
    obtain ⟨q, _⟩ := nu_image_total_l I hU hZF x
    exact ⟨q⟩
  mem := nu_member_d I hU

end YesMetaZFC.SetTheory.LargeCardinal
