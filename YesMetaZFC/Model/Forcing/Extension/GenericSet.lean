import YesMetaZFC.Model.Forcing.Functions.Generic
import YesMetaZFC.Model.Forcing.Ground.Collapse
import YesMetaZFC.Model.Forcing.Boolean.GroundGeneric
import YesMetaZFC.Tactic.Witness.Let

/-! # 商扩张中原泛型的实际集合

名字由每个条件 p 所加权的检查名字 p̌ 组成。精确求值方程识别其全部成员，
故同一集合对任意旧稠密参数域给出背景泛型证书。
-/
namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}}

theoremₛ generic_name_l (hZF : M.Models ZF) {B b} (hb : M.mem b B) :
    ∃ τ, Name_d M B τ ∧ ∀ s p, Entry_d M s p τ ↔ M.mem p B ∧ Check_d M b p s := by
  obtain_dep ⟨S, members, names⟩ := check_image_l hZF hb B
  letₛ τ := ⟪q ∈ S ×ₖ B | ∃ s p, kpair0_sat_l(q, s, p) ∧ check_sat_l(b, p, s)⟫
  refine ⟨τ, (name_unfold_l M (name_ops_l M hZF) B τ).mpr fun q hq => ?_, fun s p => ⟨?_, ?_⟩⟩
  · obtain_dep ⟨⟨s, hs, p, hp, hq⟩, _⟩ := (hτ q).mp hq
    exact ⟨s, p, hq, hp, names s hs⟩
  · rintro ⟨q, hq, hqt⟩
    obtain_dep ⟨⟨_, _, p', hp', hq''⟩, _, _, hq', hc⟩ := (hτ q).mp hqt
    obtain ⟨rfl, rfl⟩ := kpair_injective_l M hq hq''
    obtain ⟨rfl, rfl⟩ := kpair_injective_l M hq hq'
    exact ⟨hp', hc⟩
  · rintro ⟨hp, hc⟩
    obtain_dep ⟨q, hq⟩ := (kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))).total s p
    exact ⟨q, hq, (hτ q).mpr ⟨⟨s, (members s).mpr ⟨p, hp, hc⟩, p, hp, hq⟩, s, p, hq, hc⟩⟩

theoremₛ Generic_d.value_set_l (hZF) {B R z}
    (O : Cond_order_d M B R z) {G} (generic : Generic_d M B R z G)
    (j : M.Domain → (extension_l M hZF B R z G).Domain)
    (ground : ∀ a, Gval_d M B R z G a (j a)) :
    ∃ H : (extension_l M hZF B R z G).Domain,
      (∀ x, x ∈ H ↔ ∃ p, G p ∧ j p = x) ∧
      ∀ D, Gset_d (j B) (j R) (j z) (j D) H := by
  obtain_dep ⟨b, hb⟩ := generic.inhabited
  obtain_dep ⟨j₀, checks, full, inj⟩ := fillₛ check_map_l via [hb]
  have eq : j₀ = j := funext fun a => (gval_check_map_l O hZF generic hb j₀ checks a (j a)).mp (ground a)
  subst j₀
  obtain_dep ⟨τ, name, entries⟩ := fillₛ generic_name_l via [(generic.proper b hb).1]
  obtain_dep ⟨H, value⟩ := name_value_l (R := R) (z := z) (U := G) name
  have members x : x ∈ H ↔ ∃ p, G p ∧ j p = x := by
    constructor
    · intro hx
      obtain_dep ⟨s, p, sp, hp, sx⟩ := (qval_mem_l O hZF generic value).mp hx
      exact ⟨p, hp, qval_unique_l (checks p s ((entries s p).mp sp).2) sx⟩
    · rintro ⟨p, hp, rfl⟩
      obtain_dep ⟨s, check, _, _⟩ := fillₛ zf_check_l via [(generic.proper b hb).1, p]
      exact (qval_mem_l O hZF generic value).mpr
        ⟨s, p, (entries s p).mpr ⟨(generic.proper p hp).1, check⟩, hp, checks p s check⟩
  exact ⟨H, members, fun _ => fillₛ image_gset_l via [extension_ext_l O hZF generic, inj, full, members]⟩

end YesMetaZFC.Model.Forcing.Internal
