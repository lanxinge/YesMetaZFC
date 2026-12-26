import YesMetaZFC.Model.SetTheory.Images.FiniteADPlus
import YesMetaZFC.SetTheory.InnerModel.Relative.SeedAbsoluteness
import YesMetaZFC.SetTheory.LargeCardinal.Determinacy.LarPlus
open scoped YesMetaZFC.Tactic.Slim

/-! # 加强决定性的反例选取

先在原相对模型内做有限反射，再最小化这一个传递见证断言。
得到的 X 本身有共同坍缩树。任何同实数的上方相对模型只要含 A，
就含选出的见证，因而不能同时满足 AD 和针对 X 的两项结论。
-/
namespace YesMetaZFC.SetTheory.InnerModel.Relative
open Definitional.Project Descriptive
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.models_kpi_l Z

include Z in
theoremₛ lar_inclusion_l {A B S P} (sub : M.MemberSubset A B) (seed : Lar_tc_d A B S)
    (tr : M.TransitiveSet P) (ha : La_d P A) (hb : La_d P B) {Y} (hy : La_d S Y) : La_d P Y := by
  obtain ⟨T,tc⟩ := ZF.tc_exists_l (kp_pair_l (ZF.modelsKP Z)) Z B
  have hs := la_insert_l Z (la_tc_l Z tr hb tc) ha (seed.members_l (ZF.modelsKP Z) sub tc)
  exact la_seed_mono_l Z tr hs hy

theoremₛ lar_plus_detect_l (z : M.Models ZFC) {ω A B S} (base : Lar_seed_d Z ω A B S)
    (failure : ¬ (lar_model_l Z A).SatisfiesSentence Axioms.ad_plus) (t : List Bx_axiom) :
    ∃ X R, La_d S X ∧ La_d S R ∧ Bg_witness_d (bx_fragment_m t) A B X R := by
  have dc : (lar_model_l Z A).SatisfiesSentence Axioms.dc_real := lar_dc_real_l z A
  rw [lar_model_eq_l Z base] at failure dc
  obtain ⟨_,u,b,_,_,hu,hb,_,seed,_⟩ := lar_native_l Z base
  obtain ⟨X,R,h⟩ := bx_detect_l (la_model_zf_l S Z base.2.1) seed.1 dc failure t u
  have out := (bg_image_iff_l Subtype.val (fun _ _ eq => Subtype.ext eq)
    (la_full_l S K base.2.1) (bx_fragment_closed_l t) u b X R).mp h
  exact ⟨X.val,R.val,X.property,R.property,hu ▸ hb ▸ out⟩

end YesMetaZFC.SetTheory.InnerModel.Relative

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel InnerModel.Relative Descriptive Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (z : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l z
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.models_kpi_l Z

theoremₛ nm_plus_obstruction_l {ω η κ B A S} (seq : Wd_sequence_d I ω η)
    (bound : M.IsSetFunctionFromTo I η ω κ) (meas : Measurable_d I κ)
    (reg : Rp_regular_d Z ω η B A) (seed : Lar_tc_d A B S)
    (failure : ¬ (lar_model_l Z A).SatisfiesSentence Axioms.ad_plus) :
    ∃ X, La_d S X ∧ Tc_low_d I ω η κ B X ∧
      ∀ F P, Tc_each_d I ω η B F → ∀ p : Lar_tc_d F B P, La_d P A →
        ∀ b x : (la_model_l P K).Domain, b.val = B → x.val = X →
          ¬ Bx_good_d (kp_pair_l (ZF.modelsKP (la_model_zf_l P Z p.1))) b x := by
  obtain ⟨t,exclude⟩ := bx_finite_l.{u}
  obtain ⟨Y,Q,hy,hq,ob⟩ := lar_plus_detect_l Z z ⟨reg.baire,seed⟩ failure t
  obtain ⟨X,R,hx,hr,bad,trees⟩ := nm_basis_l z reg.baire.1 seq bound meas reg seed
    (bx_fragment_closed_l t) hy hq ob
  refine ⟨X,hx,trees,?_⟩
  intro F P cover p ha b x eb ex yes
  let D := la_model_l P K
  have zd := la_model_zf_l P Z p.1
  have ad := wd_tc_lar_ad_l z seq bound meas reg.baire cover
  rw [lar_model_eq_l Z (show Lar_seed_d Z ω F B P from ⟨reg.baire,p⟩)] at ad
  have hb : La_d P B := eb ▸ b.property
  let a : D.Domain := ⟨A,ha⟩
  let r : D.Domain := ⟨R,lar_inclusion_l Z reg.sub seed p.1 ha hb hr⟩
  apply exclude D zd ((ad_axiom_sat_l (ZF.modelsKP zd)).mp ad) a b x r yes
  apply (bg_image_iff_l Subtype.val (fun _ _ eq => Subtype.ext eq)
    (la_full_l P K p.1) (bx_fragment_closed_l t) a b x r).mpr
  rw [eb,ex]
  exact bad

end YesMetaZFC.SetTheory.LargeCardinal
