import YesMetaZFC.Model.SetTheory.Internal.Uniformization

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
  obtain ⟨t, ht, bound, hvt, hxt⟩ := sbound_above_l I hZF hω hF hv hx
  obtain ⟨σ, hσ, hσω⟩ := hω.1.2 t ht
  have htv : t ≠ v := fun eq => KP.mem_irrefl_d (ZF.modelsKP hZF) v (eq ▸ hvt)
  have htx : t ≠ x := fun eq => KP.mem_irrefl_d (ZF.modelsKP hZF) x (eq ▸ hxt)
  have htt : ¬ M.mem t t := KP.mem_irrefl_d (ZF.modelsKP hZF) t
  let q : Fin 3 → M.Domain := Fin.cases x (Fin.cases v (fun _ => t))
  let φ : Formula 1 3 := rd_entry0_m (.bound 0) (.bound 1) (.bound 2)
  obtain ⟨n₁, F₁, r₁, h₁, a₁⟩ := sfm_delta_l I hZF hω hF φ
    (by simp -implicitDefEqProofs [φ]) (rd_entry0_delta_l ..) q hσω
    (Fin.cases ((hσ x).mpr (.inl hxt)) (Fin.cases ((hσ v).mpr (.inl hvt)) (fun _ => hσ.predecessor_mem)))
  obtain ⟨n₂, F₂, r₂, h₂, a₂⟩ := sfm_and_l I hZF hω h₁.program h₁.root (h₁.span r hr)
  obtain ⟨n₃, F₃, r₃, h₃, a₃⟩ := sfm_ex_l I hZF hω h₂.program hv h₂.root
  obtain ⟨n₄, F₄, h₄, a₄⟩ := sfm_eq_l I hZF hω h₃.program ht hv
  obtain ⟨n₅, F₅, r₅, h₅, a₅⟩ := sfm_and_l I hZF hω h₄.program (h₄.span r₃ h₃.root) h₄.root
  obtain ⟨m, G, k, h₆, a₆⟩ := sfm_ex_l I hZF hω h₅.program ht h₅.root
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
      obtain ⟨edge, truth⟩ := (point w f'' hw ug).mp truth
      have eq := (fn0_function_l (ZF.modelsKP hZF) fn).1.2 ξ w y edge value
      subst w
      have hf'' := (space f'').mpr (ug.function_l I ((space f').mp hf') hv hyH)
      have agree := (uf.agree_l I htt).update_l I update ug
      exact (ssat_agree_l I hZF hF bound space hr hg hf'' agree).mpr truth
    · intro truth
      obtain ⟨f'', ug, fn'⟩ := senv_update_exists_l I hZF ((space f').mp hf') hv hyH
      have agree := (uf.agree_l I htt).update_l I update ug
      exact ⟨y, f'', hyH, ug, (point y f'' hyH ug).mpr
        ⟨value, (ssat_agree_l I hZF hF bound space hr hg ((space f'').mpr fn') agree).mp truth⟩⟩
  rw [a₆ H R E f hf]
  constructor
  · rintro ⟨a', f', ha', uf, truth⟩
    obtain ⟨body, eq⟩ := (outer a' f' ha' uf).mp truth
    subst a'
    exact (inner f' uf).mp body
  · intro truth
    obtain ⟨f', uf, _⟩ := senv_update_exists_l I hZF ((space f).mp hf) ht haH
    exact ⟨a, f', haH, uf, (outer a f' haH uf).mpr ⟨(inner f' uf).mpr truth, rfl⟩⟩

end YesMetaZFC.SetTheory.LargeCardinal
