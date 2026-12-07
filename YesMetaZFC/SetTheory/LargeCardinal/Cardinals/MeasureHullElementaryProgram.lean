import YesMetaZFC.Model.SetTheory.Internal.Uniformization

section _merged_0_MeasureHullElementaryCoordinate
/-! # 任意内部程序的单坐标函数取值替换

在原程序外真实追加 ∃t(t=v ∧ ∃v(ξ∈dom(t) 且 t(ξ)=v 且原程序)) 的等价
程序。实现只需有序对成员断言；临时坐标取在原程序支撑外，旧坐标先保存再覆盖。
这一步对任意内部程序与任意传递关系模型统一成立，供内部有限前缀归纳使用。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project Internal InnerModel
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

theorem mh_eval_coordinate_l (hZF : M.Models ZF) {ω n F r v x : M.Domain}
    (hω : M.IsOmega ω) (hF : Sfm_d I ω n F) (hr : M.mem r n)
    (hv : M.mem v ω) (hx : M.mem x ω) (hvx : v ≠ x) : ∃ m G k,
    Sbuild_d I ω n F m G k ∧ ∀ H R E c f g D ξ a y,
      M.TransitiveSet H → Smem_d I c H R → M.IsFunctionSpace I E ω H → M.mem f E →
      M.PairMember I v a f → M.PairMember I x ξ f → Fn0_d D H a → Rd_entry_d ξ y a →
      Senv_update_d I f v y g → (Ssat_d I H R E G m k f ↔ Ssat_d I H R E F n r g) := by
  obtain_dep ⟨t, ht, bound, hvt, hxt⟩ := sbound_above_l I hZF hω hF hv hx
  obtain_dep ⟨σ, hσ, hσω⟩ := hω.1.2 t ht
  have htv : t ≠ v := fun eq => KP.mem_irrefl_d (ZF.modelsKP hZF) v (eq ▸ hvt)
  have htx : t ≠ x := fun eq => KP.mem_irrefl_d (ZF.modelsKP hZF) x (eq ▸ hxt)
  have htt : ¬ M.mem t t := KP.mem_irrefl_d (ZF.modelsKP hZF) t
  let q : Fin 3 → M.Domain := Fin.cases x (Fin.cases v (fun _ => t))
  let φ : Formula 1 3 := rd_entry0_m (.bound 0) (.bound 1) (.bound 2)
  obtain_dep ⟨n₁, F₁, r₁, h₁, a₁⟩ := sfm_delta_l I hZF hω hF φ
    (by simp -implicitDefEqProofs [φ]) (rd_entry0_delta_l ..) q hσω
    (Fin.cases ((hσ x).mpr (.inl hxt)) (Fin.cases ((hσ v).mpr (.inl hvt)) (fun _ => hσ.predecessor_mem)))
  obtain_dep ⟨n₂, F₂, r₂, h₂, a₂⟩ := sfm_and_l I hZF hω h₁.program h₁.root (h₁.span r hr)
  obtain_dep ⟨n₃, F₃, r₃, h₃, a₃⟩ := sfm_ex_l I hZF hω h₂.program hv h₂.root
  obtain_dep ⟨n₄, F₄, h₄, a₄⟩ := sfm_eq_l I hZF hω h₃.program ht hv
  obtain_dep ⟨n₅, F₅, r₅, h₅, a₅⟩ := sfm_and_l I hZF hω h₄.program (h₄.span r₃ h₃.root) h₄.root
  obtain_dep ⟨m, G, k, h₆, a₆⟩ := sfm_ex_l I hZF hω h₅.program ht h₅.root
  refine ⟨m, G, k, ((((h₁.comp I h₂).comp I h₃).comp I h₄).comp I h₅).comp I h₆, ?_⟩
  intro H R E c f g D ξ a y hH model space hf hva hxξ fn value update
  have hyH := (fn.bound_l value).2
  have haH := ((space f).mp hf).output_mem_of_pairMember hva
  have hg := (space g).mpr (update.function_l I ((space f).mp hf) hv hyH)
  have outer (a' f' : M.Domain) (ha' : M.mem a' H) (uf : Senv_update_d I f t a' f') :
      Ssat_d I H R E F₅ n₅ r₅ f' ↔ Ssat_d I H R E F₃ n₃ r₃ f' ∧ a' = a := by
    have hf' := (space f').mpr (uf.function_l I ((space f).mp hf) ht ha')
    rw [a₅ H R E f' hf', ← h₄.sat_l I hZF h₃.program h₃.root H R E f',
      a₄ H R E f' a' a space hf'
        ((uf.2 t a').mpr (.inl ⟨rfl, rfl⟩)) ((uf.2 v a).mpr (.inr ⟨htv.symm, hva⟩))]
  have inner (f' : M.Domain) (uf : Senv_update_d I f t a f') :
      Ssat_d I H R E F₃ n₃ r₃ f' ↔ Ssat_d I H R E F n r g := by
    have hf' := (space f').mpr (uf.function_l I ((space f).mp hf) ht haH)
    have point (w f'' : M.Domain) (hw : M.mem w H) (ug : Senv_update_d I f' v w f'') :
        Ssat_d I H R E F₂ n₂ r₂ f'' ↔ Rd_entry_d ξ w a ∧ Ssat_d I H R E F n r f'' := by
      have hf'' := (space f'').mpr (ug.function_l I ((space f').mp hf') hv hw)
      let ρ : Env M 3 := ⟨Fin.cases ξ (Fin.cases w (fun _ => a)), fun _ => a⟩
      have params : ∀ j, M.PairMember I (q j) (ρ.bound j) f'' := Fin.cases
        ((ug.2 x ξ).mpr (.inr ⟨hvx.symm, (uf.2 x ξ).mpr (.inr ⟨htx.symm, hxξ⟩)⟩))
        (Fin.cases ((ug.2 v w).mpr (.inl ⟨rfl, rfl⟩))
          (fun _ => (ug.2 t a).mpr (.inr ⟨htv, (uf.2 t a).mpr (.inl ⟨rfl, rfl⟩)⟩)))
      rw [a₂ H R E f'' hf'', ← h₁.sat_l I hZF hF hr H R E f'']
      exact and_congr ((a₁ H R E c f'' ρ hH model space hf'' params).trans (rd_entry0_sat_l hZF.1 ..)) Iff.rfl
    rw [a₃ H R E f' hf']
    constructor
    · rintro ⟨w, f'', hw, ug, truth⟩
      obtain_dep ⟨edge, truth⟩ := (point w f'' hw ug).mp truth
      have eq := (fn0_function_l (ZF.modelsKP hZF) fn).1.2 ξ w y edge value
      subst w
      have hf'' := (space f'').mpr (ug.function_l I ((space f').mp hf') hv hyH)
      have agree := (uf.agree_l I htt).update_l I update ug
      exact (ssat_agree_l I hZF hF bound space hr hg hf'' agree).mpr truth
    · intro truth
      obtain_dep ⟨f'', ug, fn'⟩ := senv_update_exists_l I hZF ((space f').mp hf') hv hyH
      have agree := (uf.agree_l I htt).update_l I update ug
      exact ⟨y, f'', hyH, ug, (point y f'' hyH ug).mpr
        ⟨value, (ssat_agree_l I hZF hF bound space hr hg ((space f'').mpr fn') agree).mp truth⟩⟩
  rw [a₆ H R E f hf]
  constructor
  · rintro ⟨a', f', ha', uf, truth⟩
    obtain_dep ⟨body, eq⟩ := (outer a' f' ha' uf).mp truth
    subst a'
    exact (inner f' uf).mp body
  · intro truth
    obtain_dep ⟨f', uf, _⟩ := senv_update_exists_l I hZF ((space f).mp hf) ht haH
    exact ⟨a, f', haH, uf, (outer a f' haH uf).mpr ⟨(inner f' uf).mpr truth, rfl⟩⟩

end YesMetaZFC.SetTheory.LargeCardinal
end _merged_0_MeasureHullElementaryCoordinate

section _merged_1_MeasureHullElementaryProgram
/-! # 全部内部有限函数槽的实际求值程序

把已处理前缀及其全模型语义写成一个可分离的一阶性质，对对象模型的 ω
作归纳。每个真后继直接调用实际单槽包装器，故包括非标准内部有限长度。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project Internal InnerModel
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Mh_prefix_d / mh_prefix_m (H D ξ b i a f g) in M using I :=
  ⟪∀ v t y, v ∈ b → scc_entry(v, t, f) → scc_entry(v, y, g) → v ∈ a ∧ ¬ st_eq(v, i) ∧ Fn0_d(D, H, t) ∧
    ssk_entry(ξ, y, t) ∨ (¬ v ∈ a ∨ st_eq(v, i)) ∧ st_eq(y, t)⟫

set_predicate Mh_build_native_d / mh_build_m (ω n F m G k) in M using I satisfies mh_build_read_l :=
  ⟪Sfm_d(ω, m, G) ∧ Formula.satisfies_isRestriction_iff(F, G, n) ∧ n ⊆ m ∧ k ∈ m⟫

theorem mh_build_sat_l (hE : Extensional M) {d} (ρ : Env M d) (ω n F m G k : Term d) :
    Formula.satisfies ρ (mh_build_m (𝒞 := 𝒞) ω n F m G k) ↔
      Sbuild_d I (ω.eval ρ) (n.eval ρ) (F.eval ρ) (m.eval ρ) (G.eval ρ) (k.eval ρ) := by
  rw [mh_build_read_l I hE]
  exact ⟨fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩, fun h => ⟨h.program, h.cut, h.span, h.root⟩⟩

set_predicate Mh_prefix_sem_d / mh_prefix_sem_m (ω n F r b i x a m G k) in M using I :=
  ⟪∀ H, ∀ R, ∀ E, ∀ c, ∀ f, ∀ g, ∀ D, ∀ ξ,
    Formula.satisfies_isTransitive_iff(H) → Smem_d(c, H, R) →
    (∀ t, t ∈ E ↔ scc_fn(t, ω, H)) → f ∈ E → g ∈ E →
    scc_entry(x, ξ, f) →
    Mh_prefix_d(H, D, ξ, b, i, a, f, g) →
    (Ssat_d(H, R, E, G, m, k, f) ↔
    Ssat_d(H, R, E, F, n, r, g))⟫

set_predicate Mh_prefix_program_d / mh_prefix_program_m (ω n F r b i x a) in M using I :=
  ⟪∃ m, ∃ G, ∃ k, mh_build_sat_l(ω, n, F, m, G, k) ∧
    mh_prefix_sem_sat_l(ω, n, F, r, b, i, x, a, m, G, k)⟫

/-- 见证槽保持原值，其余指定槽读取实际函数在 ξ 的值。 -/
noncomputable def Mh_columns_d (b i D H ξ f g : M.Domain) : Prop := ∀ v t y,
  M.mem v b → M.PairMember I v t f → M.PairMember I v y g →
    (v = i → y = t) ∧ (v ≠ i → Fn0_d D H t ∧ Rd_entry_d ξ y t)

/-- 原模型中的一条 ω 归纳同时构造全部内部有限前缀，无宿主有限长度限制。 -/
theorem mh_eval_program_l (hZF : M.Models ZF) {ω n F r b i x : M.Domain}
    (hω : M.IsOmega ω) (hF : Sfm_d I ω n F) (hr : M.mem r n)
    (hb : M.mem b ω) (bound : Sbound_d I F b) (hx : M.mem x ω) (hxb : ¬ M.mem x b) :
    ∃ m G k, Sbuild_d I ω n F m G k ∧ ∀ H R E c f g D ξ,
      M.TransitiveSet H → Smem_d I c H R → M.IsFunctionSpace I E ω H →
      M.mem f E → M.mem g E → M.PairMember I x ξ f → Mh_columns_d I b i D H ξ f g →
        (Ssat_d I H R E G m k f ↔ Ssat_d I H R E F n r g) := by
  classical
  have all : ∀ a, M.mem a ω → Mh_prefix_program_d I ω n F r b i x a := by
    apply hω.induction (fun a => Mh_prefix_program_d I ω n F r b i x a)
    · let φ : UnarySchema 7 := {
        code := closedₛ mh_prefix_program_m (𝒞 := 𝒞) (.bound 7) (.bound 6) (.bound 5) (.bound 4)
          (.bound 3) (.bound 2) (.bound 1) .newest }
      let ρ : Env M 7 := ⟨Fin.cases x (Fin.cases i (Fin.cases b (Fin.cases r
        (Fin.cases F (Fin.cases n (fun _ => ω)))))), fun _ => ω⟩
      obtain_dep ⟨A, ha⟩ := ZF.separation_exists_d hZF φ ρ ω
      exact ⟨A, fun a => (ha a).trans (and_congr_right fun _ => readₛ mh_prefix_program_sat_l I hZF.1 ..)⟩
    · intro z hz
      have self : Sbuild_d I ω n F n F r := ⟨hF, ⟨hF.2.1.2.1.1,
        fun v t => ⟨fun h => ⟨(hF.2.1.2.2 v).mpr ⟨t, h⟩, h⟩, And.right⟩⟩, fun _ h => h, hr⟩
      refine ⟨n, F, r, self, fun H R E c f g D ξ _ _ space hf hg _ pre => ?_⟩
      have ff := (space f).mp hf
      have gf := (space g).mp hg
      apply ssat_agree_l I hZF hF bound space hr hf hg
      intro v t hv
      have hvω := hω.transitive (ZF.modelsKP hZF) b hb v hv
      constructor
      · intro hvt
        obtain_dep ⟨y, _, hvy⟩ := gf.2.2 v hvω
        have eq : y = t := (pre v t y hv hvt hvy).elim (fun h => (hz v h.1).elim) And.right
        exact eq ▸ hvy
      · intro hvt
        obtain_dep ⟨y, _, hvy⟩ := ff.2.2 v hvω
        have eq : t = y := (pre v y t hv hvy hvt).elim (fun h => (hz v h.1).elim) And.right
        exact eq.symm ▸ hvy
    · intro a ha ih a' succ
      obtain_dep ⟨m, G, k, build, semantic⟩ := ih
      by_cases active : M.mem a b ∧ a ≠ i
      · have hax : a ≠ x := fun eq => hxb (eq ▸ active.1)
        obtain_dep ⟨l, J, q, wrap, read⟩ := mh_eval_coordinate_l I hZF hω build.program build.root ha hx hax
        refine ⟨l, J, q, build.comp I wrap, fun H R E c f g D ξ trans model space hf hg input pre => ?_⟩
        have ff := (space f).mp hf
        have gf := (space g).mp hg
        obtain_dep ⟨t, _, hat⟩ := ff.2.2 a ha
        obtain_dep ⟨y, hyH, hay⟩ := gf.2.2 a ha
        have eval : Fn0_d D H t ∧ Rd_entry_d ξ y t := by
          rcases pre a t y active.1 hat hay with h | h
          · exact h.2.2
          · exact (h.1.elim (fun h => h succ.predecessor_mem) (fun h => active.2 h)).elim
        obtain_dep ⟨h, update, hh⟩ := senv_update_exists_l I hZF ff ha hyH
        have hhe := (space h).mpr hh
        have hxξ : M.PairMember I x ξ h := (update.2 x ξ).mpr (.inr ⟨fun eq => hax eq.symm, input⟩)
        have earlier : Mh_prefix_d I H D ξ b i a h g := by
          intro v p z hv hvp hvz
          by_cases eq : v = a
          · subst v
            have hp : p = y := ((update.2 a p).mp hvp).elim And.right (fun h => (h.1 rfl).elim)
            have hz : z = y := gf.1.2 a z y hvz hay
            exact .inr ⟨.inl (KP.mem_irrefl_d (ZF.modelsKP hZF) a), hz.trans hp.symm⟩
          · have hvf := ((update.2 v p).mp hvp).elim (fun h => (eq h.1).elim) And.right
            rcases pre v p z hv hvf hvz with h | h
            · have hva : M.mem v a := ((succ v).mp h.1).elim id
                (fun same => (eq (hZF.1.eq_of_same_members v a same)).elim)
              exact .inl ⟨hva, h.2⟩
            · exact .inr ⟨h.1.imp (fun no h => no ((succ v).mpr (.inl h))) id, h.2⟩
        exact (read H R E c f h D ξ t y trans model space hf hat input eval.1 eval.2 update).trans
          (semantic H R E c h g D ξ trans model space hhe hg hxξ earlier)
      · refine ⟨m, G, k, build, fun H R E c f g D ξ trans model space hf hg input pre => ?_⟩
        apply semantic H R E c f g D ξ trans model space hf hg input
        intro v t y hv hvt hvy
        rcases pre v t y hv hvt hvy with h | h
        · have hva : M.mem v a := ((succ v).mp h.1).elim id (fun same => by
            have eq := hZF.1.eq_of_same_members v a same
            exact (active ⟨eq ▸ hv, fun ai => h.2.1 (eq.trans ai)⟩).elim)
          exact .inl ⟨hva, h.2⟩
        · exact .inr ⟨h.1.imp (fun no h => no ((succ v).mpr (.inl h))) id, h.2⟩
  obtain_dep ⟨m, G, k, build, semantic⟩ := all b hb
  refine ⟨m, G, k, build, fun H R E c f g D ξ trans model space hf hg input columns => ?_⟩
  apply semantic H R E c f g D ξ trans model space hf hg input
  intro v t y hv hvt hvy
  by_cases eq : v = i
  · exact .inr ⟨.inr eq, (columns v t y hv hvt hvy).1 eq⟩
  · exact .inl ⟨hv, eq, (columns v t y hv hvt hvy).2 eq⟩

end YesMetaZFC.SetTheory.LargeCardinal
end _merged_1_MeasureHullElementaryProgram
