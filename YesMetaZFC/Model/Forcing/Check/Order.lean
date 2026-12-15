import YesMetaZFC.Model.Forcing.Reflection.Criterion
import YesMetaZFC.Model.Forcing.Ground.Collapse
import YesMetaZFC.Model.Forcing.Functions.ValueIsomorphism
import YesMetaZFC.Model.Forcing.Maximum.UniqueRules
import YesMetaZFC.Model.Forcing.TwoStep.Basic
import YesMetaZFC.Tactic.DSL.SetTheory.Predicate

/-! # 旧成员与关系的规范名称力迫

成员由规范名称的条目直接得到；关系条目由真实泛型中的规范嵌入核验，再用
有限参数反射消去外部可数性。两者均只需 ZF。
-/

namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u
variable {M : SetTheory.Structure.{u}} {B R z : M.Domain}

private theoremₛ check_ground_name_l (hZF : M.Models ZF) {b x s}
    (hb : M.mem b B) (hs : Check_d M b x s) : Name_d M B s :=
  check_name_l M (check_range_l M hZF) hb hs

private theoremₛ check_entry_zf_l (hZF : M.Models ZF) {b y t s c} (ht : Check_d M b y t) :
    Entry_d M s c t ↔ c = b ∧ ∃ x, M.mem x y ∧ Check_d M b x s :=
  check_entry_l M hZF.1 (check_ind_l M hZF) (KP.exists_pair (ZF.modelsKP hZF)) ht s c

private set_predicate Check_rel_force_raw_d / check_rel_force_raw_m
    (B R z b F x y T s t p) bound in M :=
  ⟪b ∈ B ∧ check_sat_l(b, F, T) ∧ check_sat_l(b, x, s) ∧ check_sat_l(b, y, t) ∧
    entry_sat_l(x, y, F) ∧ below_sat_l(B, R, z, p, b)⟫

private set_predicate Check_rel_reflect_raw_d / check_rel_reflect_raw_m
    (B R z b F x y T s t p) bound in M :=
  ⟪b ∈ B ∧ check_sat_l(b, F, T) ∧ check_sat_l(b, x, s) ∧ check_sat_l(b, y, t) ∧
    below_sat_l(B, R, z, p, b) ∧ rel_force_sat_l(B, R, z, T, p, s, t)⟫

theoremₛ check_mem_force_l (O : Cond_order_d M B R z) (hZF : M.Models ZF) {b x y s t p}
    (hb : M.mem b B) (hs : Check_d M b x s) (ht : Check_d M b y t)
    (hp : M.mem p B) (hpb : Entry_d M p b R) (hxy : M.mem x y) : Mem_force_d M B R z p s t :=
  mem_force_entry_l O hZF hp (check_ground_name_l hZF hb hs) hb
    ((check_entry_zf_l hZF ht).mpr ⟨rfl, x, hxy, hs⟩) hpb

/-- 规范名称的成员力迫在每个正条件下反射真实旧成员关系。 -/
theoremₛ check_mem_reflect_l (O hZF) {b x y s t p}
    (hb hs ht)
    (hp : Below_d M B R z p b) (hm : Mem_force_d M B R z p s t) : M.mem x y := by
  obtain_dep ⟨q, a, c, hq, ha, _, he⟩ := hm.2 p (below_refl_l O hp.1 hp.2.1)
  obtain_dep ⟨_, u, huy, hu⟩ := (check_entry_zf_l hZF ht).mp ha
  exact (check_force_reflect_l O hZF hb hs hu (below_trans_l O hb hq hp) he).symm ▸ huy

theoremₛ check_rel_force_l (O hZF) {b F x y T s t p}
    (hb) (hF : Check_d M b F T) (hs ht)
    (hp : Below_d M B R z p b) (hxy : Entry_d M x y F) : Rel_force_d M B R z T p s t := by
  let ρ : Env M 11 := ⟨fun i => [B, R, z, b, F, x, y, T, s, t, p].get i, fun _ => B⟩
  let φ : Formula 1 3 := entry_m (.bound 1) (.bound 0) (.bound 2)
  let e : Fin 3 → Term 11 := Fin.cases (.bound 9) (Fin.cases (.bound 8) (fun _ => .bound 7))
  have names : ∀ i, Name_d M B ((e i).eval ρ) :=
    Fin.cases (check_ground_name_l hZF hb ht)
      (Fin.cases (check_ground_name_l hZF hb hs) (fun _ => check_ground_name_l hZF hb hF))
  have hf := forces_of_generics_l φ (entry_m_freeClosed _ _ _ rfl rfl rfl)
    check_rel_force_raw_m check_rel_force_raw_m_freeClosed e (.bound 0) (.bound 1) (.bound 2) (.bound 10)
    (Fin.cases rfl (Fin.cases rfl (fun _ => rfl))) rfl rfl rfl rfl
    (fun K hK η O' _ _ _ hh U hU hpU ξ hξ => by
      obtain_dep ⟨hbB, hF', hs', ht', hxy', hp'⟩ := (check_rel_force_raw_sat_l hK.1 η).mp hh
      obtain_dep ⟨f, hv, he, _⟩ := check_map_l O' hK hU (hU.upward _ _ hpU hbB hp'.2.2)
      have hFv := qval_unique_l (hv _ _ hF') (hξ 2)
      have hxv := qval_unique_l (hv _ _ hs') (hξ 1)
      have hyv := qval_unique_l (hv _ _ ht') (hξ 0)
      apply (entry_sat_l _ (extension_ext_l O' hK hU) ξ (.bound 1) (.bound 0) (.bound 2)).mpr
      change Entry_d _ (ξ.bound 1) (ξ.bound 0) (ξ.bound 2)
      rw [← hFv, ← hxv, ← hyv]
      obtain_dep ⟨v, hvp, hvF⟩ := hxy'
      exact ⟨f v, image_kpair_l f he hvp, (he _ _).mpr ⟨v, hvF, rfl⟩⟩)
    hZF ρ O names hp.1 hp.2.1 ((check_rel_force_raw_sat_l hZF.1 ρ).mpr ⟨hb, hF, hs, ht, hxy, hp⟩)
  exact (force_entry_l hZF.1 ⟨fun i => (e i).eval ρ, ρ.free⟩ p (.bound 1) (.bound 0) (.bound 2)).mp hf

/-- 正条件迫使两个规范名称满足旧关系，当且仅当旧对象确实满足该关系；此处给出反射方向。 -/
theoremₛ check_rel_reflect_l (O hZF) {b F x y T s t p}
    (hb hF hs ht)
    (hp : Below_d M B R z p b) (hrel : Rel_force_d M B R z T p s t) : Entry_d M x y F := by
  let ρ : Env M 11 := ⟨fun i => [B, R, z, b, F, x, y, T, s, t, p].get i, fun _ => B⟩
  let β : Formula 1 11 := entry_m (.bound 5) (.bound 6) (.bound 4)
  have h := source_of_generics_l check_rel_reflect_raw_m β
    check_rel_reflect_raw_m_freeClosed (entry_m_freeClosed _ _ _ rfl rfl rfl)
    (.bound 0) (.bound 1) (.bound 2) (.bound 10) rfl rfl rfl rfl
    (fun K hK η O' hh U hU hpU => by
      obtain_dep ⟨hb', hF', hs', ht', hp', hr'⟩ := (check_rel_reflect_raw_sat_l hK.1 η).mp hh
      obtain_dep ⟨e, hv, hm, hi⟩ := check_map_l O' hK hU (hU.upward _ _ hpU hb' hp'.2.2)
      have he := (rel_force_truth_l O' hK hU (hv _ _ hs') (hv _ _ ht') (hv _ _ hF')).mp ⟨η.bound 10, hpU, hr'⟩
      balance [Iff.mpr, entry_sat_l, hK.1, image_entry_iff_l, KP.exists_pair, ZF.modelsKP, extension_ext_l])
    hZF ρ O hp.1 hp.2.1 ((check_rel_reflect_raw_sat_l hZF.1 ρ).mpr ⟨hb, hF, hs, ht, hp, hrel⟩)
  balance [Iff.mp _ h, entry_sat_l, hZF.1]

end YesMetaZFC.Model.Forcing.Internal

/-! ## 地函数应用于任意名称

在决定输入旧值的分支上读取真实函数图，再混合输出规范名称。函数单值性
保证分支相容，所以整个构造只需 ZF，无须为唯一值调用选择公理。
-/

namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u
variable {M : SetTheory.Structure.{u}} {B R z : M.Domain}

set_predicate Check_app_d[M] / check_app_m (B R z b f τ σ) in M :=
  ⟪∀ p x y s t, below_sat_l(B, R, z, p, b) → entry_sat_l(x, y, f) → check_sat_l(b, x, s) →
    check_sat_l(b, y, t) → eq_force_sat_l(B, R, z, p, τ, s) → eq_force_sat_l(B, R, z, p, σ, t)⟫

private set_predicate Check_mix_d / check_mix_m (B R z b f τ t p) in M :=
  ⟪∃ x y s, entry_sat_l(x, y, f) ∧ check_sat_l(b, x, s) ∧ check_sat_l(b, y, t) ∧
    below_sat_l(B, R, z, p, b) ∧ eq_force_sat_l(B, R, z, p, τ, s)⟫

private theoremₛ check_apply_mix_l (O : Cond_order_d M B R z) (hZF : M.Models ZF) {b f X Y τ}
    (hb : M.mem b B)
    (hf : M.IsSetFunctionFromTo (kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))) f X Y)
    (hτ : Name_d M B τ) : ∃ σ, Name_d M B σ ∧ Check_app_d M B R z b f τ σ := by
  obtain_dep ⟨d, hd, hdn, _⟩ := zf_check_l M hZF hb Y
  obtain_dep ⟨W, hW⟩ := name_pool_exists_l M hZF hdn hdn
  let ρ : Env M 6 := ⟨fun i => [B, R, z, b, f, τ].get i, fun _ => B⟩
  let φ : BinarySchema 6 := {
    code := closedₛ check_mix_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7) (.bound 1) .newest }
  have hφ t p : φ.denote ρ t p ↔ Check_mix_d B R z b f τ t p :=
    readₛ check_mix_sat_l hZF.1 ..
  have hn t (ht : M.mem t W) : Name_d M B t := ⟨W, ht, hW.closed⟩
  obtain_dep ⟨σ, hσ, hm⟩ := name_pool_mix_l O hZF hW φ ρ (by
    intro p q s t r hp hq hs ht hps hqt hrp hrq
    obtain_dep ⟨x, y, a, hxy, hxa, hys, hpb, hτa⟩ := (hφ s p).mp hps
    obtain_dep ⟨x', y', a', hxy', hxa', hyt, _, hτa'⟩ := (hφ t q).mp hqt
    have haa := eq_force_trans_l O hZF (check_ground_name_l hZF hb hxa) hτ (check_ground_name_l hZF hb hxa')
      (eq_force_symm_l hZF hτ (check_ground_name_l hZF hb hxa)
        (eq_force_lower_l O hZF hτ (check_ground_name_l hZF hb hxa) p r hp hrp hτa))
      (eq_force_lower_l O hZF hτ (check_ground_name_l hZF hb hxa') q r hq hrq hτa')
    obtain rfl : x = x' := check_force_reflect_l O hZF hb hxa hxa' (below_trans_l O hb hrp hpb) haa
    obtain rfl : y = y' := hf.1.2 x y y' hxy hxy'
    have hst := check_unique_l M hZF.1 (check_ind_l M hZF) b y s t hys hyt
    exact hst ▸ eq_force_refl_l O hZF hrp.1 (hn s hs))
  refine ⟨σ, hn σ hσ, fun p x y s t hp hxy hs ht he => ?_⟩
  have htd := (check_entry_zf_l hZF hd).mpr ⟨rfl, y, hf.output_mem_of_pairMember hxy, ht⟩
  have htW := (supp_entry_l M hW.closed hW.left htd).1
  exact hm p t hp.1 htW ((hφ t p).mpr ⟨x, y, s, hxy, hs, ht, hp, he⟩)

/-- 实际地函数作用于名称：自动构造输出名称及全部正条件上的函数值力迫。 -/
theoremₛ check_apply_l (O hZF) ..
    (hb hf hτ) : ∃ σ c d F, Name_d M B σ ∧ Check_d M b X c ∧ Check_d M b Y d ∧ Check_d M b f F ∧
      (∀ p, Below_d M B R z p b → Mem_force_d M B R z p τ c →
        Mem_force_d M B R z p σ d ∧ Rel_force_d M B R z F p τ σ) ∧
      Check_app_d M B R z b f τ σ := by
  obtain_dep ⟨σ, hσ, he⟩ := check_apply_mix_l O hZF hb hf hτ
  obtain_dep ⟨c, hc, _, _⟩ := zf_check_l M hZF hb X
  obtain_dep ⟨d, hd, hdn, _⟩ := zf_check_l M hZF hb Y
  obtain_dep ⟨F, hF, hFn, _⟩ := zf_check_l M hZF hb f
  refine_pack ⟨σ, c, d, F, hσ, hc, hd, hF, fun p hp hτc => ?_, he⟩
  apply (regular_conj_l (regular_mem_l O σ d) (rel_force_regular_l O hZF hFn hτ hσ)).2 p hp.1 hp.2.1
  intro q hq
  obtain_dep ⟨r, s, a, hrq, hsa, _, hτs⟩ := hτc.2 q hq
  obtain_dep ⟨_, x, hx, hxs⟩ := (check_entry_zf_l hZF hc).mp hsa
  obtain_dep ⟨y, hy, hxy⟩ := hf.2.2 x hx
  obtain_dep ⟨t, hyt, htn, _⟩ := zf_check_l M hZF hb y
  have hsn := check_ground_name_l hZF hb hxs
  have hrb := below_trans_l O hb (below_trans_l O hp.1 hrq hq) hp
  have hσt := he r x y s t hrb hxy hxs hyt hτs
  have hσd := mem_force_left_l O hZF htn hσ hdn (eq_force_symm_l hZF hσ htn hσt)
    (check_mem_force_l O hZF hb hyt hd hrq.1 hrb.2.2 hy)
  have hst := check_rel_force_l O hZF hb hF hxs hyt hrb hxy
  have hτσ := (rel_force_congr_l O hZF hFn hsn htn hτ hσ hrq.1 hrq.2.1
    (eq_force_symm_l hZF hτ hsn hτs) (eq_force_symm_l hZF hσ htn hσt)).mp hst
  exact ⟨r, hrq, hσd, hτσ⟩

end YesMetaZFC.Model.Forcing.Internal

/-! ## 旧函数的规范名字力迫

成员满覆盖的规范嵌入保留函数图。有限参数泛型判据将这个实际求值事实
转回原模型中的力迫证书，不要求原模型外部可数。
-/
namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}} {B R z : M.Domain}

section
variable (N : Structure.{u}) (hN : N.Models ZF)

private set_predicate Check_fn_raw_d / check_fn_raw_m (B R z b D X f t w s p) bound in N
    using (kpair_interpretation_l N hN.1 (KP.exists_pair (ZF.modelsKP hN))), hN.1 :=
  ⟪b ∈ B ∧ check_sat_l(b, D, t) ∧ check_sat_l(b, X, w) ∧ check_sat_l(b, f, s) ∧
    Formula.satisfies_isFunctionFromTo_iff(f, D, X) ∧ below_sat_l(B, R, z, p, b)⟫

end

theoremₛ check_function_force_l (O : Cond_order_d M B R z) (hZF : M.Models ZF)
    {b D X f t w s p} (hb : M.mem b B)
    (ht : Check_d M b D t) (hw : Check_d M b X w) (hs : Check_d M b f s)
    (fn : M.IsSetFunctionFromTo (kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))) f D X)
    (hp : Below_d M B R z p b) : Forces_d M B R z fn_body_m (fn_env_l t w s) p := by
  let ρ : Env M 11 := ⟨fun i => [B,R,z,b,D,X,f,t,w,s,p].get i,fun _ => B⟩
  let e : Fin 3 → Term 11 := Fin.cases (.bound 9) (Fin.cases (.bound 7) (fun _ => .bound 8))
  have names : ∀ i, Name_d M B ((e i).eval ρ) := Fin.cases
    (check_ground_name_l hZF hb hs)
    (Fin.cases (check_ground_name_l hZF hb ht)
      (fun _ => check_ground_name_l hZF hb hw))
  have forced := forces_of_generics_l fn_body_m fn_body_closed_l
    check_fn_raw_m check_fn_raw_m_freeClosed e (.bound 0) (.bound 1) (.bound 2) (.bound 10)
    (Fin.cases rfl (Fin.cases rfl (fun _ => rfl))) rfl rfl rfl rfl
    (fun N hN η L _ _ _ hh U generic accepted ξ values => by
      obtain_dep ⟨hb,ht,hw,hs,fn,hp⟩ := (check_fn_raw_sat_l N hN η).mp hh
      obtain_dep ⟨j,checks,full,inj⟩ := check_map_l L hN generic (generic.upward _ _ accepted hb hp.2.2)
      have eqt := qval_unique_l (checks _ _ ht) (values 1)
      have eqw := qval_unique_l (checks _ _ hw) (values 2)
      have eqs := qval_unique_l (checks _ _ hs) (values 0)
      let E := extension_l N hN (η.bound 0) (η.bound 1) (η.bound 2) U
      have hE : E.Models ZF := preserves_zf_l L hN generic
      let J := kpair_interpretation_l E hE.1 (KP.exists_pair (ZF.modelsKP hE))
      apply (Formula.satisfies_isFunctionFromTo_iff J hE.1 ξ .newest (.bound 1) (.bound 2)).mpr
      change E.IsSetFunctionFromTo J (ξ.bound 0) (ξ.bound 1) (ξ.bound 2)
      rw [← eqs,← eqt,← eqw]
      exact image_function_l j inj full fn)
    hZF ρ O names hp.1 hp.2.1 ((check_fn_raw_sat_l M hZF ρ).mpr ⟨hb,ht,hw,hs,fn,hp⟩)
  exact (forces_env_l hZF.1 fn_body_m fn_body_closed_l
    ⟨fun i => (e i).eval ρ,ρ.free⟩ (fn_env_l t w s) (Fin.cases rfl (Fin.cases rfl (fun _ => rfl))) p).mp forced

end YesMetaZFC.Model.Forcing.Internal

/-! ## 旧预序在规范名称下的实际力迫证书

规范嵌入的成员满性把旧载体的每个扩张元素拉回地模型，关系条目的双向保持
据此传输自反性与传递性。有限参数泛型判据消去外部可数性，只需原 ZF。
-/

namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u
variable {M : SetTheory.Structure.{u}} {B R z : M.Domain}

private set_predicate Check_preord_raw_d / check_preord_raw_m (B R z b D V C T p) bound in M :=
  ⟪b ∈ B ∧ check_sat_l(b, D, C) ∧ check_sat_l(b, V, T) ∧ preord_sat_l(D, V) ∧ below_sat_l(B, R, z, p, b)⟫

theoremₛ check_preord_force_l (O : Cond_order_d M B R z) (hZF : M.Models ZF) {b D V C T p}
    (hb : M.mem b B) (hC : Check_d M b D C) (hT : Check_d M b V T)
    (hV : Preord_d M D V) (hp : Below_d M B R z p b) :
    Forces_d M B R z (preord_m (.bound 0) (.bound 1)) (ord_env_l M C T) p := by
  let ρ : Env M 9 := ⟨fun i => [B, R, z, b, D, V, C, T, p].get i, fun _ => B⟩
  let e : Fin 2 → Term 9 := Fin.cases (.bound 6) (fun _ => .bound 7)
  let φ : Formula 1 2 := preord_m (.bound 0) (.bound 1)
  have names : ∀ i, Name_d M B ((e i).eval ρ) := Fin.cases
    (check_ground_name_l hZF hb hC) (fun _ => check_ground_name_l hZF hb hT)
  have hf := forces_of_generics_l φ (preord_m_freeClosed _ _ rfl rfl)
    check_preord_raw_m check_preord_raw_m_freeClosed e
    (.bound 0) (.bound 1) (.bound 2) (.bound 8) (Fin.cases rfl (fun _ => rfl)) rfl rfl rfl rfl
    (fun K hK η L _ _ _ hh U hU hpU ξ hξ => by
      obtain_dep ⟨hb', hC', hT', hv', hp'⟩ := (check_preord_raw_sat_l hK.1 η).mp hh
      obtain_dep ⟨f, hval, hmem, hinj⟩ := check_map_l L hK hU (hU.upward _ _ hpU hb' hp'.2.2)
      have hCv := qval_unique_l (hval _ _ hC') (hξ 0)
      have hTv := qval_unique_l (hval _ _ hT') (hξ 1)
      apply (preord_sat_l (extension_ext_l L hK hU) ξ (.bound 0) (.bound 1)).mpr
      change Preord_d _ (ξ.bound 0) (ξ.bound 1)
      rw [← hCv, ← hTv]
      have rel a b := image_entry_iff_l f hinj hmem (KP.exists_pair (ZF.modelsKP hK)) (extension_ext_l L hK hU) a b (η.bound 5)
      constructor
      · intro x hx
        obtain ⟨a, ha, rfl⟩ := (hmem (η.bound 4) x).mp hx
        balance [Iff.mp, rel, hv'.1]
      · intro x y z hx hy hz hxy hyz
        obtain ⟨a, ha, rfl⟩ := (hmem (η.bound 4) x).mp hx
        obtain ⟨b, hb, rfl⟩ := (hmem (η.bound 4) y).mp hy
        obtain ⟨c, hc, rfl⟩ := (hmem (η.bound 4) z).mp hz
        exact (rel a c).mp (hv'.2 a b c ha hb hc ((rel a b).mpr hxy) ((rel b c).mpr hyz)))
    hZF ρ O names hp.1 hp.2.1 ((check_preord_raw_sat_l hZF.1 ρ).mpr ⟨hb, hC, hT, hV, hp⟩)
  exact (forces_env_l hZF.1 φ (preord_m_freeClosed _ _ rfl rfl)
    ⟨fun i => (e i).eval ρ, ρ.free⟩ (ord_env_l M C T) (Fin.cases rfl (fun _ => rfl)) p).mp hf

end YesMetaZFC.Model.Forcing.Internal
