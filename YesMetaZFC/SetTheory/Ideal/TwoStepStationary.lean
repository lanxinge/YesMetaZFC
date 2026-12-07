import YesMetaZFC.Model.Forcing.TwoStep.FactorExtension
import YesMetaZFC.Model.Forcing.CCC.Syntax
import YesMetaZFC.Model.Forcing.Proper.Preservation.Countable
import YesMetaZFC.Model.Forcing.Truth.ClosedTruth
import YesMetaZFC.SetTheory.Ideal.ProperStationary
import YesMetaZFC.SetTheory.Continuum

/-! # proper 首项接 c.c.c. 尾项的旧平稳性与第一不可数序数 -/
namespace YesMetaZFC.SetTheory.Ideal
open Definitional.Project InnerModel Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 用同一个二步滤子的实际两阶段分解逐项保持旧序数和平稳性。
    检查名的值经分解同构逐点对应，尾项只需要被迫 c.c.c.。 -/
theorem oc_two_step_preservation_l {ω κ B R z b A T W C S : M.Domain}
    (hw : M.IsOmega ω) (hκ : M.IsHartogsNumber I κ ω)
    (O : Cond_order_d M B R z) (proper : Proper_d I ω B R z)
    (step : Two_step_d M B R z b A T W C S) (L : Cond_order_d M C S C) (nT : Name_d M B T)
    (pre : Forces_d M B R z (preord_m (.bound 0) (.bound 1)) (ord_env_l M A T) b)
    (ccc : Forces_d M B R z (ccc_exists_m (.bound 0) (.bound 1)) (ord_env_l M A T) b)
    {V : M.Domain → Prop} (g : Generic_d M C S C V) {p : M.Domain} (pg : V p)
    (e : M.Domain → (extension_l M Z C S C V).Domain)
    (value : ∀ a t, Check_d M p a t → Qval_d M C S C V t (e a)) :
    let E := extension_l M Z C S C V
    let J := kpair_interpretation_l E (extension_ext_l L Z g) (internal_pair_l L Z g)
    E.IsOmega (e ω) ∧ E.IsHartogsNumber J (e κ) (e ω) ∧
      ∀ X, Oc_stationary_d (e κ) (e X) ↔ Oc_stationary_d κ X := by
  let E := extension_l M Z C S C V
  let G := First_generic_d M B R V
  let N := extension_l M Z B R z G
  obtain_dep ⟨g₀,bg,Q,D,J,hQ,hD,hJ,K,g₁,j,jv,jf,ji,f,mem,fi,fo,over⟩ :=
    two_step_factors_over_l O Z step L nT pre g
  let H := Second_generic_d M Z B R z G V Q D
  have cn := preserves_zfc_l O CM g₀
  let zn := ZFC.models_zf_l cn
  let kn := ZF.modelsKP zn
  let In := kp_pair_l kn
  let F := extension_l N zn Q J Q H
  have cf := preserves_zfc_l K cn g₁
  let zf := ZFC.models_zf_l cf
  let If := kp_pair_l (ZF.modelsKP zf)
  have wN := image_omega_l (hEN := cn.1) j ji jf Z (internal_foundation_l O Z g₀) hw
    (fun A => KP.difference_exists_d kn A (j ω))
  have κN := proper_omega_one_l O CM g₀ hw proper bg j ji jf jv hκ
  let φ := ccc_exists_m (.bound (0 : Fin 2)) (.bound 1)
  have cccD := (forcing_closed_truth_l Z O g₀ φ (ccc_exists_m_freeClosed _ _ rfl rfl)
    (ord_env_l M A T) (ord_env_l N Q D) (Fin.cases hQ (fun _ => hD))).mp ⟨b,bg,ccc⟩
  obtain_dep ⟨w,wo,cd⟩ := (ccc_exists_sat_l In cn.1 (ord_env_l N Q D) (.bound 0) (.bound 1)).mp cccD
  have eq : w = j ω := cn.1.eq_of_same_members _ _ (fun x => ⟨wo.2 _ wN.1 x,wN.2 _ wo.1 x⟩)
  have cj : Ccc_d N In (j ω) Q J Q := by
    intro A aA
    apply (eq ▸ cd) A
    refine ⟨aA.1,fun x y hx hy cmp => aA.2 x y hx hy ?_⟩
    obtain_dep ⟨p,px,py⟩ := cmp
    exact ⟨p,⟨px.1,px.2.1,(hJ p x).mpr ⟨px.1,(aA.1 x hx).1,px.2.2⟩⟩,
      (hJ p y).mpr ⟨px.1,(aA.1 y hy).1,py⟩⟩
  have pr := ccc_proper_l K cn wN cj
  obtain_dep ⟨r,rg⟩ := g₁.inhabited
  obtain_dep ⟨k,kv,kf,ki⟩ := check_map_l K zn g₁ rg
  have wF := image_omega_l (hEN := cf.1) k ki kf zn (internal_foundation_l K zn g₁) wN
    (fun A => KP.difference_exists_d (ZF.modelsKP zf) A (k (j ω)))
  have κF := proper_omega_one_l K cn g₁ wN pr rg k ki kf kv κN
  have same a : f (e a) = k (j a) := ((gval_check_map_l K zn g₁ rg k kv (j a) (f (e a))).mp
    ((over a (e a)).mp ((gval_check_map_l L Z g pg e value a (e a)).mpr rfl))).symm
  have move {n} (φ : Formula 1 n) (v : Fin n → M.Domain) (a : M.Domain) :
      Formula.satisfies (⟨e ∘ v,fun _ => e a⟩ : Env E n) φ ↔
      Formula.satisfies (⟨fun i => k (j (v i)),fun _ => k (j a)⟩ : Env F n) φ := by
    have eq : image_env_l f (⟨e ∘ v,fun _ => e a⟩ : Env E n) =
        (⟨fun i => k (j (v i)),fun _ => k (j a)⟩ : Env F n) := by
      rw [Env.mk.injEq]
      exact ⟨funext fun i => same (v i),funext fun _ => same a⟩
    exact (formula_image_l f fo mem φ _).trans (eq ▸ Iff.rfl)
  let v₀ : Fin 1 → M.Domain := fun _ => ω
  let v : Fin 2 → M.Domain := Fin.cases κ (fun _ => ω)
  let η : Env E 2 := ⟨e ∘ v,fun _ => e ω⟩
  let ξ : Env F 2 := ⟨fun i => k (j (v i)),fun _ => k (j ω)⟩
  let Jₑ := kpair_interpretation_l E (extension_ext_l L Z g) (internal_pair_l L Z g)
  exact ⟨(Formula.satisfies_isOmega_iff (⟨e ∘ v₀,fun _ => e ω⟩ : Env E 1) (.bound 0)).mp
      ((move (Formula.isOmega (.bound 0)) v₀ ω).mpr ((Formula.satisfies_isOmega_iff _ (.bound 0)).mpr wF)),
    (hartogs_sat_l Jₑ (extension_ext_l L Z g) η (.bound 0) (.bound 1)).mp
      ((move (hartogs_m kpair_convention_l (.bound 0) (.bound 1)) v ω).mpr
        ((hartogs_sat_l If cf.1 ξ (.bound 0) (.bound 1)).mpr κF)),fun X => by
    let w : Fin 2 → M.Domain := Fin.cases κ (fun _ => X)
    let Y := oc_stationary_m (.bound (0 : Fin 2)) (.bound 1)
    exact (oc_stationary_sat_l (⟨e ∘ w,fun _ => e ω⟩ : Env E 2) ..).symm.trans
      ((move Y w ω).trans ((oc_stationary_sat_l (⟨fun i => k (j (w i)),fun _ => k (j ω)⟩ : Env F 2) ..).trans
        ((proper_stationary_l K cn g₁ wN κN pr rg k ki kf kv (j X)).trans
          (proper_stationary_l O CM g₀ hw hκ proper bg j ji jf jv X))))⟩

end YesMetaZFC.SetTheory.Ideal
