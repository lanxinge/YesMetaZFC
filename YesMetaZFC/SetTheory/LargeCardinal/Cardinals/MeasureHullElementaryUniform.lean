import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.MeasureHullFinite

/-! # 内部统一化的实际函数见证回到旧壳

统一化代码保留函数槽为自由变量。完整 Tarski–Vaught 把该槽的见证拉回旧壳，
同时保留它在 H(χ) 中的真值；因此最终图是背景中的真实函数。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project Internal InnerModel
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

/-- 在任意原程序后编译函数统一化断言，但不绑定函数槽 t。 -/
theorem mh_uniform_code_l (hZF : M.Models ZF) {ω n F r i j s t u σ : M.Domain}
    (hω : M.IsOmega ω) (hF : Sfm_d I ω n F) (hr : M.mem r n) (hσ : M.mem σ ω)
    (hi : M.mem i σ) (hj : M.mem j σ) (hs : M.mem s σ) (ht : M.mem t σ) (hu : M.mem u σ)
    (hij : i ≠ j) (hsi : s ≠ i) (hti : t ≠ i) (htj : t ≠ j) (hus : u ≠ s) (hut : u ≠ t) :
    ∃ m G k, Sbuild_d I ω n F m G k ∧ ∀ H R E c f D B,
      M.TransitiveSet H → Smem_d I c H R → M.IsFunctionSpace I E ω H → M.mem f E →
      M.PairMember I s D f → M.PairMember I t B f →
      (Ssat_d I H R E G m k f ↔ ∃ C, M.mem C H ∧ Suniform_d I H R E F n r i j f D C B) := by
  have into a (ha : M.mem a σ) := hω.transitive (ZF.modelsKP hZF) σ hσ a ha
  let p : Fin 3 → M.Domain := Fin.cases i (Fin.cases j (fun _ => t))
  let φ : Formula 1 3 := rd_entry0_m (.bound 0) (.bound 1) (.bound 2)
  obtain ⟨n₁, F₁, r₁, h₁, a₁⟩ := sfm_delta_l I hZF hω hF φ (by simp -implicitDefEqProofs [φ])
    (rd_entry0_delta_l ..) p hσ (Fin.cases hi (Fin.cases hj (fun _ => ht)))
  obtain ⟨n₂, F₂, r₂, h₂, a₂⟩ := sfm_and_l I hZF hω h₁.program h₁.root (h₁.span r hr)
  obtain ⟨n₃, F₃, r₃, h₃, a₃⟩ := sfm_total_l I hZF hω h₂.program h₂.root (into i hi) (into j hj) (into s hs) hsi
  obtain ⟨n₅, F₅, r₅, h₅, a₅⟩ := sfm_function_l I hZF hω h₃.program hσ ht hs hu hus hut
  obtain ⟨m, G, k, h₆, a₆⟩ := sfm_and_l I hZF hω h₅.program (h₅.span r₃ h₃.root) h₅.root
  refine ⟨m, G, k, (((h₁.comp I h₂).comp I h₃).comp I h₅).comp I h₆,
    fun H R E c f D B trans model space hf hD hB => ?_⟩
  have point x y (hx : M.mem x H) (hy : M.mem y H) :
      Sbin_d I H R E F₂ n₂ r₂ i j f x y ↔ Rd_entry_d x y B ∧ Sbin_d I H R E F n r i j f x y := by
    obtain ⟨v, hv, hvf⟩ := senv_update_exists_l I hZF ((space f).mp hf) (into i hi) hx
    obtain ⟨w, hw, hwf⟩ := senv_update_exists_l I hZF hvf (into j hj) hy
    let ρ : Env M 3 := ⟨Fin.cases x (Fin.cases y (fun _ => B)), fun _ => B⟩
    have params : ∀ z, M.PairMember I (p z) (ρ.bound z) w := Fin.cases
      ((hw.2 i x).mpr (Or.inr ⟨hij, (hv.2 i x).mpr (Or.inl ⟨rfl, rfl⟩)⟩))
      (Fin.cases ((hw.2 j y).mpr (Or.inl ⟨rfl, rfl⟩)) (fun _ => (hw.2 t B).mpr
        (Or.inr ⟨htj, (hv.2 t B).mpr (Or.inr ⟨hti, hB⟩)⟩)))
    have atom := (a₁ H R E c w ρ trans model space ((space w).mpr hwf) params).trans (rd_entry0_sat_l hZF.1 ..)
    apply (sbin_value_l I hZF.1 hv hw).trans
    rw [a₂ H R E w ((space w).mpr hwf), ← h₁.sat_l I hZF hF hr H R E w]
    exact and_congr atom (sbin_value_l I hZF.1 hv hw).symm
  rw [a₆ H R E f hf, ← h₅.sat_l I hZF h₃.program h₃.root H R E f,
    a₃ H R E c f D trans model space hf hD, a₅ H R E c f B D trans model space hf hB hD]
  constructor
  · rintro ⟨total, _, C, hC, fn⟩
    refine ⟨C, hC, fn, fun x y edge => ?_⟩
    have hx := trans D (((space f).mp hf).output_mem_of_pairMember hD) x (fn.bound_l edge).1
    have hy := trans C hC y (fn.bound_l edge).2
    obtain ⟨z, hz, truth⟩ := total x (fn.bound_l edge).1
    obtain ⟨xz, truth⟩ := (point x z hx hz).mp truth
    have eq := fn.2.2 x (fn.bound_l edge).1 z (fn.bound_l xz).2 y (fn.bound_l edge).2 xz edge
    exact eq ▸ truth
  · rintro ⟨C, hC, fn, select⟩
    refine ⟨fun x hx => ?_, ((space f).mp hf).output_mem_of_pairMember hB, C, hC, fn⟩
    obtain ⟨y, hy, edge⟩ := fn.2.1 x hx
    exact ⟨y, trans C hC y hy, (point x y
      (trans D (((space f).mp hf).output_mem_of_pairMember hD) x hx) (trans C hC y hy)).mpr ⟨edge, select x y edge⟩⟩

end YesMetaZFC.SetTheory.LargeCardinal

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project Internal InnerModel
universe u
variable {M : Structure.{u}} (hZFC : M.Models ZFC)
local notation "hZF" => ZFC.models_zf_l hZFC
local notation "I" => kp_pair_l (ZF.modelsKP hZF)

/-- 任意内部程序的逐点见证选择确实有一张属于旧壳的函数图。 -/
theorem mh_uniform_mem_l {ω χ c d H R X S E F n r i j f D : M.Domain}
    (hω : M.IsOmega ω) (hχ : M.IsRegularCardinal I χ) (hωχ : M.mem ω χ) (hH : H_d I χ H)
    (model : Smem_d I c H R) (sub : Ssub_d I c d H R X S) (elem : Selem_d I ω c d)
    (space : M.IsFunctionSpace I E ω H) (program : Sfm_d I ω n F) (root : M.mem r n)
    (hi : M.mem i ω) (hj : M.mem j ω) (hij : i ≠ j)
    (params : M.IsSetFunctionFromTo I f ω X) (hD : M.mem D X)
    (total : Scollect_d I H R E F n r i j f D H) :
    ∃ B, M.mem B X ∧ Fn0_d D H B ∧ ∀ x y, Rd_entry_d x y B → Sbin_d I H R E F n r i j f x y := by
  have trans := ZF.h_transitive_l I hZF hH
  have base := params.mono_target_l I sub.subset
  have hf := (space f).mpr base
  obtain ⟨s, hs, bound, his, hjs⟩ := sbound_above_l I hZF hω program hi hj
  obtain ⟨t, ts, ht⟩ := hω.1.2 s hs
  obtain ⟨u, ut, hu⟩ := hω.1.2 t ht
  obtain ⟨σ, σu, hσ⟩ := hω.1.2 u hu
  have st : M.MemberSubset s t := fun x hx => (ts x).mpr (Or.inl hx)
  have tu : M.MemberSubset t u := fun x hx => (ut x).mpr (Or.inl hx)
  have uσ : M.MemberSubset u σ := fun x hx => (σu x).mpr (Or.inl hx)
  have ir := KP.mem_irrefl_d (ZF.modelsKP hZF)
  have hsi : s ≠ i := fun eq => ir i (eq ▸ his)
  have hti : t ≠ i := fun eq => ir i (eq ▸ st i his)
  have htj : t ≠ j := fun eq => ir j (eq ▸ st j hjs)
  have hst : s ≠ t := fun eq => ir t (eq ▸ ts.predecessor_mem)
  have hus : u ≠ s := fun eq => ir s (eq ▸ tu s ts.predecessor_mem)
  have hut : u ≠ t := fun eq => ir t (eq ▸ ut.predecessor_mem)
  have nott : ¬ M.mem t s := fun h => ir t (st t h)
  obtain ⟨m, G, k, build, read⟩ := mh_uniform_code_l I hZF hω program root hσ
    (uσ i (tu i (st i his))) (uσ j (tu j (st j hjs))) (uσ s (tu s ts.predecessor_mem))
    (uσ t ut.predecessor_mem) σu.predecessor_mem hij hsi hti htj hus hut
  obtain ⟨f₁, update₁, params₁⟩ := senv_update_exists_l I hZF params hs hD
  have base₁ := params₁.mono_target_l I sub.subset
  have hf₁ := (space f₁).mpr base₁
  have fsD := (update₁.2 s D).mpr (Or.inl ⟨rfl, rfl⟩)
  have agree₁ := update₁.agree_l I (ir s)
  have transfer₁ x y (hx : M.mem x H) (hy : M.mem y H) :=
    sbin_agree_l I hZF (R := R) program bound root hi hj space hf hf₁ agree₁ hx hy
  have total₁ : Scollect_d I H R E F n r i j f₁ D H := fun x hx => by
    obtain ⟨y, hy, truth⟩ := total x hx
    exact ⟨y, hy, (transfer₁ x y (trans D (sub.subset D hD) x hx) hy).mp truth⟩
  obtain ⟨B, C, hBH, hCH, fn, select⟩ := h_uniform_l hZFC hω hχ hωχ hH (sub.subset D hD) total₁
  obtain ⟨f₂, update₂, base₂⟩ := senv_update_exists_l I hZF base₁ ht hBH
  have hf₂ := (space f₂).mpr base₂
  have fsD₂ := (update₂.2 s D).mpr (Or.inr ⟨hst, fsD⟩)
  have ftB := (update₂.2 t B).mpr (Or.inl ⟨rfl, rfl⟩)
  have truth₂ := (read H R E c f₂ D B trans model space hf₂ fsD₂ ftB).mpr ⟨C, hCH, fn, fun x y edge =>
    (sbin_agree_l I hZF program bound root hi hj space hf₁ hf₂ (update₂.agree_l I nott)
      (trans D (sub.subset D hD) x (fn.bound_l edge).1) (trans C hCH y (fn.bound_l edge).2)).mp (select x y edge)⟩
  obtain ⟨a, ha⟩ := (I).total G k
  have code : Sformula_d I ω a m G k := ⟨ha, build.program, build.root⟩
  obtain ⟨Codes, codes⟩ := scode_exists_l I hZF hω
  obtain ⟨B', f₃, hB'X, update₃, truth₃⟩ := stv_of_selem_l I hZF hω sub codes elem a t f₁
    ((codes a).mpr ⟨m, G, k, code⟩) ht params₁
    ⟨B, f₂, hBH, update₂, (satisfies_decode_l I hZF.1 model.1 code space).mpr truth₂⟩
  have base₃ := update₃.function_l I base₁ ht (sub.subset B' hB'X)
  have hf₃ := (space f₃).mpr base₃
  obtain ⟨C', hC'H, fn', select'⟩ := (read H R E c f₃ D B' trans model space hf₃
    ((update₃.2 s D).mpr (Or.inr ⟨hst, fsD⟩)) ((update₃.2 t B').mpr (Or.inl ⟨rfl, rfl⟩))).mp
      ((satisfies_decode_l I hZF.1 model.1 code space).mp truth₃)
  refine ⟨B', hB'X, fn'.mono_target_l (trans C' hC'H), fun x y edge => ?_⟩
  have hx := trans D (sub.subset D hD) x (fn'.bound_l edge).1
  have hy := trans C' hC'H y (fn'.bound_l edge).2
  exact (transfer₁ x y hx hy).mpr ((sbin_agree_l I hZF program bound root hi hj space hf₁ hf₃
    (update₃.agree_l I nott) hx hy).mpr (select' x y edge))

end YesMetaZFC.SetTheory.LargeCardinal
