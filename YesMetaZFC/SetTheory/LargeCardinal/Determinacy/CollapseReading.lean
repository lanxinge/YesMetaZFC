import YesMetaZFC.SetTheory.LargeCardinal.Determinacy.DualTrees
import YesMetaZFC.Model.Forcing.Collapse.ProductGroundComparison
open scoped YesMetaZFC.Tactic.Slim

/-! # 从各坐标的双树覆盖读出前缀实数

任意前缀实数的名字补长到一个非零后继阶段。
在该阶段上用末坐标的坍缩比较图，再沿成员满嵌入把实际分支送入全扩张。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (hZFC : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l hZFC
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

theoremₛ Tc_forced_d.generic_l {ω α Q U Y F T S}
    (test : Tc_forced_d I ω α Y F T S)
    (space : Fseq_space_d I ω α Q) (order : ∀ r s, Entry_d M r s U ↔ M.mem r Q ∧ M.mem s Q ∧ M.MemberSubset s r)
    (O : Cond_order_d M Q U Q) {G} (g : Generic_d M Q U Q G)
    (j : M.Domain → (extension_l M Z Q U Q G).Domain) (ground : ∀ a, Gval_d M Q U Q G a (j a)) :
    Td_cover_d (kp_pair_l (ZF.modelsKP (preserves_zf_l O Z g)))
      (j ω) (j ω) (j Y) (j F) (j T) (j Y) (j F) (j S) := by
  obtainₛ p from g.inhabited
  obtain ⟨η,check,force⟩ := test Q U p space order (g.proper p hp).1 (g.proper p hp).2
  let E := extension_l M Z Q U Q G
  let ρ : Env E 8 := envₛ[j ω,j ω,j Y,j F,j T,j Y,j F,j S]
  have hE := preserves_zf_l O Z g
  obtain ⟨k,checks,_,_⟩ := check_map_l O Z g hp
  have eq : k = j := funext fun a => (gval_check_map_l O Z g hp k checks a (j a)).mp (ground a)
  subst k
  have vals (i) : Qval_d M Q U Q G (η.bound i) (ρ.bound i) := by
    have eq : ∀ i, ρ.bound i = j ([ω,ω,Y,F,T,Y,F,S].get i) := by rowₛ
    rw [eq]
    exact checks _ _ (check i)
  have truth := (forcing_closed_truth_l Z O g _ td_cover0_closed_l η ρ vals).mp ⟨p,hp,force⟩
  exact (td_cover_sat_l (kp_pair_l (ZF.modelsKP hE)) hE.1 ρ
    (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7)).mp truth

/-- 只要求给定一个坍缩的双树判据。 -/
noncomputable def Tc_stage_d (J : kpair_convention_l.Interpretation M) (ω δ X : M.Domain) : Prop :=
  ∃ Γ Y F T S, Tc_trees_d J ω Γ Y F T S ∧
    (∀ x, Tp_projection_d J ω ω Y F T x → M.mem x X) ∧
    (∀ x, Tp_projection_d J ω ω Y F S x → ¬ M.mem x X) ∧ Tc_forced_d J ω δ Y F T S

/-- 各项可用不同的树；不要求统一给出一列树。 -/
noncomputable def Tc_each_d (J : kpair_convention_l.Interpretation M) (ω η B X : M.Domain) : Prop :=
  M.MemberSubset X B ∧ ∀ i δ, M.PairMember J i δ η → Tc_stage_d J ω δ X

theoremₛ Tc_set_d.each_l {ω η B X} (h : Tc_set_d I ω η B X) : Tc_each_d I ω η B X := by
  obtain ⟨sub,Γ,Y,F,T,S,trees,yes,no,test⟩ := h
  exact ⟨sub,fun i δ row => ⟨Γ,Y,F,T,S,trees,yes,no,test i δ δ row (fun _ h => h)⟩⟩

/-- 每个有界阶段实数在全扩张里有某侧的分支。 -/
theoremₛ Tc_each_d.product_l {ω A P R W B X}
    (hw : M.IsOmega ω) (seq : Wd_sequence_d I ω A) (fa : M.IsSetFunctionFromTo I A ω W)
    (product : Fp_product_d Z ω A P R) (set : Tc_each_d I ω A B X)
    {G} (g : Generic_d M P R P G)
    (j : M.Domain → (extension_l M Z P R P G).Domain) (ground : ∀ a, Gval_d M P R P G a (j a))
    {x} (real : Rp_value_d Z ω A P R G x) :
    let J := kp_pair_l (ZF.modelsKP (preserves_zf_l (product.order_l Z) Z g))
    ∃ Γ Y F T S, Tc_trees_d I ω Γ Y F T S ∧
      (∀ x, Tp_projection_d I ω ω Y F T x → M.mem x X) ∧
      (∀ x, Tp_projection_d I ω ω Y F S x → ¬ M.mem x X) ∧
      (Tp_projection_d J (j ω) (j ω) (j Y) (j F) (j T) x ∨
       Tp_projection_d J (j ω) (j ω) (j Y) (j F) (j S) x) := by
  let E := extension_l M Z P R P G
  have O := product.order_l Z
  have hE := preserves_zf_l O Z g
  have fx := real.function_l Z hw fa product g j ground
  obtain ⟨i,C,V,b,hi,early,_,_,τ,_,value,target,_⟩ := real
  obtain ⟨m,succ,hm⟩ := hw.1.2 i hi
  obtain ⟨κ,_,_,row,_,card,_,_,_,_,bound⟩ := seq.successor_l I Z hw hi succ
  obtain ⟨Γ,Y,F,T,S,trees,yes,no,test⟩ := set.2 i κ row
  obtain ⟨D,U,later⟩ := product.prefix_l Z hm
  obtain ⟨σ,nσ,vσ⟩ := early.stage.name_extend_l Z hw hi hm fa product later
    (fun n hn => (succ n).mpr (Or.inl hn)) g (qval_name_l value) target
  obtain ⟨small,e,ei,ef,keep,base⟩ := later.extension_l Z product hw hm fa g
  let H : M.Domain → Prop := fun p => M.mem p D ∧ G p
  obtain ⟨z,vz⟩ := name_value_l (R := U) (z := D) (U := H) nσ
  have ez : e z = x := qval_unique_l (keep z σ vz) vσ
  obtain ⟨Q,L,space,order,OL⟩ := td_collapse_order_l hZFC (δ := κ) hw
  obtain ⟨_,B,_,_,gen,iso⟩ := later.comparison_l hZFC hw hi hm succ fa.1 row card bound space OL order small
  obtain ⟨f,mem,fi,onto,over⟩ := iso
  let G₀ := Pull_generic_d M B H
  let N := extension_l M Z Q L Q G₀
  have hN := preserves_zf_l OL Z gen
  obtainₛ p from gen.inhabited
  obtain ⟨k,ck,kf,ki⟩ := check_map_l OL Z gen hp
  have groundK a := (gval_check_map_l OL Z gen hp k ck a (k a)).mpr rfl
  let l : N.Domain → E.Domain := e ∘ f
  have li : Function.Injective l := ei.comp fi
  have lf (a : N.Domain) (y) : E.mem y (l a) ↔ ∃ t, N.mem t a ∧ l t = y := by
    rw [show l a = e (f a) from rfl,ef]
    constructor
    · rintro ⟨b,hb,rfl⟩
      obtain ⟨t,rfl⟩ := onto b
      exact ⟨t,(mem t a).mpr hb,rfl⟩
    · rintro ⟨t,ht,rfl⟩
      exact ⟨f t,(mem t a).mp ht,rfl⟩
  have commute a : l (k a) = j a :=
    (base a _ ((over a (k a)).mp (groundK a))).unique_l O Z g (ground a)
  obtain ⟨y,fy⟩ := onto z
  have ly : l y = x := (congrArg e fy).trans ez
  have fn : Fn0_d (k ω) (k ω) y := by
    have moved : Fn0_d (l (k ω)) (l (k ω)) (l y) := by rw [commute,ly]; exact fx
    transferₛ from moved via [delta0_image_l l li lf] using [hN.1,hE.1] reading fn0_sat_l
  have letters := image_product_l (hEN := hN.1) (hPN := KP.exists_pair (ZF.modelsKP hN)) k ki kf trees.letters
  have either := test.generic_l hZFC space order OL gen k groundK y
    (fn0_function_l (ZF.modelsKP hN) fn)
  have lift U (h : Tp_projection_d (kp_pair_l (ZF.modelsKP hN)) (k ω) (k ω) (k Y) (k F) (k U) y) :
      Tp_projection_d (kp_pair_l (ZF.modelsKP hE)) (j ω) (j ω) (j Y) (j F) (j U) x := by
    simpa only [commute,ly] using h.image_l hN hE l li lf letters
  exact ⟨Γ,Y,F,T,S,trees,yes,no,either.imp (lift T) (lift S)⟩

end YesMetaZFC.SetTheory.LargeCardinal
