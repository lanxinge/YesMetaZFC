import YesMetaZFC.SetTheory.Descriptive.Projective.Section
import YesMetaZFC.SetTheory.Descriptive.Normal.Closed
import YesMetaZFC.Tactic.DSL.SetTheory.Predicate

/-! # 实际通用闭集

实数 p 以第 E(s) 坐标是否为零编码前缀 s；截面由全部获准前缀的分支组成。
任一闭集的规范树均有这样的实际参数实数。
-/
namespace YesMetaZFC.SetTheory.Descriptive
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Uv_d / uv_m (A E z p x) in M using I :=
  ⟪∀ s ∈ A, s ⊆ x → ¬ nv_sat_l(E, p, s, z)⟫

set_predicate Uc_d / uc_m (A B J E z q) in M using I :=
  ⟪∃ p x, p ∈ B ∧ x ∈ B ∧ rp_sat_l(J, p, x, q) ∧ Uv_d(A, E, z, p, x)⟫

theoremₛ uc_closed_l (hZF : M.Models ZF) {ω A B J} (hB : Baire_d I ω B)
    (hA : Fseq_space_d I ω ω A) (hJ : Npair_d I ω J) (E z : M.Domain) :
    ∃ C, Cl_d A B C ∧ ∀ q, M.mem q C ↔ M.mem q B ∧ Uc_d I A B J E z q := by
  classical
  obtainₛ C, hC := ⟪q ∈ B | Uc_d(A, B, J, E, z, q)⟫ using I
  obtain_dep ⟨U, hU⟩ := cm_exists_l (ZF.modelsKP hZF) B C
  refine ⟨C, ⟨fun q hq => ((hC q).mp hq).1, U, hU, ⟨fun q hq => ((hU q).mp hq).1, ?_⟩⟩, hC⟩
  intro q hq
  obtain_dep ⟨hqB, hqC⟩ := (hU q).mp hq
  obtain_dep ⟨p, x, hpf, hxf, pair⟩ := rp_decode_l I hZF hJ ((hB.2 q).mp hqB)
  obtain_dep ⟨s, hs, hsx, bad⟩ : ∃ s, M.mem s A ∧ M.MemberSubset s x ∧ Nv_d I E p s z := by
    exact Classical.byContradiction (fun h => hqC ((hC q).mpr ⟨hqB, p, x, (hB.2 p).mpr hpf, (hB.2 x).mpr hxf,
      pair, fun s hs sub hb => h ⟨s, hs, sub, hb⟩⟩))
  obtain_dep ⟨n, t, u, hn, ht, hu, obs⟩ := no_and_l I hZF hB.1 hxf hpf
    (no_sub_l I hZF hB.1 hA hxf hpf hs hsx) (no_nv_l I hZF hB.1 hxf hpf bad)
  have htf := ht.isSetFunctionFromTo hxf (hB.1.transitive (ZF.modelsKP hZF) n hn)
  have huf := hu.isSetFunctionFromTo hpf (hB.1.transitive (ZF.modelsKP hZF) n hn)
  obtain_dep ⟨r, hrf, rp⟩ := rp_exists_l I hZF hJ huf htf
  refine ⟨r, (hA r).mpr ⟨n, hn, hrf⟩, (rp_subset_l I hJ huf htf rp pair).mpr
    ⟨(ds_restrict_iff_l I huf hpf.1).mp hu, (ds_restrict_iff_l I htf hxf.1).mp ht⟩, fun q' hq' hrq => ?_⟩
  apply (hU q').mpr
  refine ⟨hq', fun hc => ?_⟩
  obtain_dep ⟨_, p', x', _, _, pair', val⟩ := (hC q').mp hc
  have sub := (rp_subset_l I hJ huf htf rp pair').mp hrq
  have ob := obs x' p' sub.2 sub.1
  exact val s hs ob.1 ob.2

/-- 固定实际编号和零，通用闭关系的定义与各闭集的截面使用同一份编号。 -/
theoremₛ universal_closed_data_l (hZF) {ω A B J E z} (hB hA) (he : M.IsSetInjectionFromTo I E A ω) (hJ)
    (hz : ∀ x, ¬ M.mem x z) (hzω : M.mem z ω) :
    ∃ C, Cl_d A B C ∧ (∀ q, M.mem q C ↔ M.mem q B ∧ Uc_d I A B J E z q) ∧
      ∀ K, Cl_d A B K → ∃ p, Sect_d I B J C p K := by
  classical
  obtain_dep ⟨o, ho, hoω⟩ := hB.1.1.2 z hzω
  have noz : o ≠ z := fun e => hz z (e ▸ ho.predecessor_mem)
  obtain_dep ⟨C, hc, ec⟩ := uc_closed_l I hZF hB hA hJ E z
  refine ⟨C, hc, ec, fun K hk => ?_⟩
  obtain_dep ⟨T, _, body⟩ := (closed_tree_l (ZF.modelsKP hZF)).mp hk
  obtainₛ G, hg, eg := ⟪s ∈ A ↦ v ∈ ω | (s ∈ T ∧ v = o) ∨ (s ∉ T ∧ v = z)⟫ using I
  case total =>
    intro s _
    by_cases hs : M.mem s T
    · exact ⟨o, (Or.inl ⟨hs, rfl⟩)⟩
    · exact ⟨z, (Or.inr ⟨hs, rfl⟩)⟩
  case unique =>
    intro s _ v w hv hw
    rcases hv with ⟨ht, hv⟩ | ⟨ht, hv⟩ <;> rcases hw with ⟨hu, hw⟩ | ⟨hu, hw⟩
    · exact hv.trans hw.symm
    · exact (hu ht).elim
    · exact (ht hu).elim
    · exact hv.trans hw.symm
  case bound => exact fun s v _ hv => hv.elim (fun h => h.2.symm ▸ hoω) (fun h => h.2.symm ▸ hzω)
  obtain_dep ⟨p, hpf, ep⟩ := nv_encode_l I hZF he hg hzω
  have zero s (hs : M.mem s A) : Nv_d I E p s z ↔ ¬ M.mem s T := by
    refine (ep s z hs).trans ((eg s z).trans ⟨?_, ?_⟩)
    · exact fun h => h.2.elim (fun h => (noz h.2.symm).elim) And.left
    · exact fun h => ⟨hs, Or.inr ⟨h, rfl⟩⟩
  refine ⟨p, (hB.2 p).mpr hpf, fun x q hx pair => ?_⟩
  have hxf := (hB.2 x).mp hx
  have hq := (hB.2 q).mpr (rp_type_l I hZF hJ hpf hxf pair)
  have value : Uv_d I A E z p x ↔ Branch_d A T x :=
    ⟨fun h s hs sub => Classical.byContradiction (fun hn => h s hs sub ((zero s hs).mpr hn)),
      fun h s hs sub hz => (zero s hs).mp hz (h s hs sub)⟩
  refine (ec q).trans ⟨?_, ?_⟩
  · rintro ⟨_, p', x', hp', hx', pair', val⟩
    obtain_dep ⟨ep, ex⟩ := rp_injective_l I hZF.1 hJ ((hB.2 p').mp hp') ((hB.2 x').mp hx') hpf hxf pair' pair
    subst p' x'
    exact (body x).mpr ⟨hx, value.mp val⟩
  · intro hxK
    exact_pack ⟨hq, p, x, (hB.2 p).mpr hpf, hx, pair, value.mpr ((body x).mp hxK).2⟩

theoremₛ universal_closed_l (hZF) .. (hB hA) (ha : M.CardinalLessOrEqual I A ω) (hJ) :
    ∃ C, Cl_d A B C ∧ ∀ K, Cl_d A B K → ∃ p, Sect_d I B J C p K := by
  obtain_dep ⟨E,he⟩ := ha
  obtain_dep ⟨z,hz,hzω⟩ := hB.1.1.1
  obtain_dep ⟨C,hc,_,all⟩ := universal_closed_data_l I hZF hB hA he hJ hz hzω
  exact ⟨C,hc,all⟩

end YesMetaZFC.SetTheory.Descriptive
