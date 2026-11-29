import YesMetaZFC.SetTheory.Stationary.CountableSharpRankNames
import YesMetaZFC.SetTheory.Stationary.FullNamePool
import YesMetaZFC.Model.Forcing.Ground.LocalExtension
import YesMetaZFC.Model.Forcing.Ground.RankAcc

/-! # 完整扩张秩层是原地面秩模型的实际名字商 -/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l CM
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))
variable {c X R : M.Domain}
local notation "𝒩[" b "]" => smdl_structure_l I (R := R) (And.left (And.right (And.left b)))

/-- 在实际小扩张中，地面不可达秩的全部原生名字商正好给出扩张的整个同高秩层。 -/
theorem cr_rank_extension_l (s : Smem_d I c X R) {ω δ : M.Domain} (hw : M.IsOmega ω) (above : M.mem ω δ)
    (reg : M.IsRegularCardinal I δ) (strong : M.IsStrongLimitCardinal I δ)
    (rank : V_d I δ X) (ad : Acc M.mem δ)
    (ZN : (𝒩[s]).Models ZF) {Q T z : (𝒩[s]).Domain}
    (O : Cond_order_d 𝒩[s] Q T z) {G : M.Domain → Prop} (g : Generic_d M Q.val T.val z.val G) {b : M.Domain} (gb : G b)
    (e : M.Domain → (extension_l M Z Q.val T.val z.val G).Domain) (ei : Function.Injective e)
    (ef : ∀ a y, (extension_l M Z Q.val T.val z.val G).mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    (ec : ∀ a t, Check_d M b a t → Qval_d M Q.val T.val z.val G t (e a)) :
    let E := extension_l M Z Q.val T.val z.val G
    let OM := image_cond_order_l (ZF.modelsKP ZN) Z.1 Subtype.val (fun _ _ eq => Subtype.ext eq)
      (smem_full_l I s (v_transitive_l I rank)) O
    let J := kp_pair_l (ZF.modelsKP (preserves_zf_l OM Z g))
    let L := extension_l 𝒩[s] ZN Q T z (G ∘ Subtype.val)
    ∃ Y V : E.Domain, V_d J (e δ) Y ∧ ∃ j : L.Domain → E.Domain,
      Function.Injective j ∧ (∀ x, E.mem x Y ↔ ∃ a, j a = x) ∧
      (∀ a y, E.mem y (j a) ↔ ∃ b, L.mem b a ∧ j b = y) ∧
      (∀ a y, Qval_d 𝒩[s] Q T z (G ∘ Subtype.val) a y → Qval_d M Q.val T.val z.val G a.val (j y)) ∧
      (∀ t (ht : M.mem t X) x, Qval_d M Q.val T.val z.val G t x →
        ∃ y, Qval_d 𝒩[s] Q T z (G ∘ Subtype.val) ⟨t,ht⟩ y ∧ j y = x) ∧
      ∀ t x, Entry_d E (e t) x V ↔ M.mem t X ∧ Qval_d M Q.val T.val z.val G t x := by
  let E := extension_l M Z Q.val T.val z.val G
  let L := extension_l 𝒩[s] ZN Q T z (G ∘ Subtype.val)
  have tr := v_transitive_l I rank
  have f := smem_full_l I s tr
  have fi : Function.Injective (Subtype.val : (𝒩[s]).Domain → M.Domain) := fun _ _ h => Subtype.ext h
  have OM := image_cond_order_l (ZF.modelsKP ZN) Z.1 Subtype.val fi f O
  let ZE := preserves_zf_l OM Z g
  let J := kp_pair_l (ZF.modelsKP ZE)
  have eg a := (gval_check_map_l OM Z g gb e ec a (e a)).mpr rfl
  have acc := image_rank_acc_l Z id (fun a y => ⟨fun h => ⟨y,h,rfl⟩,fun ⟨_,h,rfl⟩ => h⟩) ad rank
  obtain ⟨Y,V,j,_,ji,jY,jf,vals,table⟩ := local_ground_extension_l Z s tr ZN O g e ei ef eg acc
  have o := image_ordinal_l e ei ef Z.1 (internal_foundation_l OM Z g) reg.isCardinal.1
  obtain ⟨Y',rY⟩ := ZF.v_exists_l J ZE o
  have native {t : M.Domain} (tX : M.mem t X) (nt : Name_d M Q.val t) : Name_d 𝒩[s] Q ⟨t,tX⟩ := by
    obtain ⟨S,sX,tS,ss⟩ := np_small_support_l Z rank reg.isLimitOrdinal tX nt
    let S₀ : (𝒩[s]).Domain := ⟨S,sX⟩
    exact ⟨S₀,(image_member_l Subtype.val fi f).mp tS,(image_supp_l (ZF.modelsKP ZN) Z.1 Subtype.val fi f).mpr ss⟩
  have eval {t : M.Domain} (tX : M.mem t X) {x : E.Domain} (tx : Qval_d M Q.val T.val z.val G t x) :
      ∃ y, Qval_d 𝒩[s] Q T z (G ∘ Subtype.val) ⟨t,tX⟩ y ∧ j y = x := by
    obtain ⟨y,ty⟩ := name_value_l (R := T) (z := z) (U := G ∘ Subtype.val) (native tX (qval_name_l tx))
    exact ⟨y,ty,qval_unique_l (vals _ _ ty) tx⟩
  have eq : Y = Y' := ZE.1.eq_of_same_members _ _ fun x => ⟨fun hx => by
    obtain ⟨a,rfl⟩ := (jY x).mp hx
    obtain ⟨t,_,ta⟩ := value_name_l a
    exact cr_rank_name_value_l CM ad rank OM g e ei ef rY t.property (vals t a ta),fun hx => by
    obtain ⟨t,tX,tx⟩ := cr_rank_name_cover_l CM hw above reg strong rank Q.property OM g gb e ei ef ec rY x hx
    obtain ⟨y,_,eq⟩ := eval tX tx
    exact (jY x).mpr ⟨y,eq⟩⟩
  subst Y'
  refine ⟨Y,V,rY,j,ji,jY,jf,vals,fun _ ht _ tx => eval ht tx,fun t x => (table t x).trans ⟨?_,?_⟩⟩
  · rintro ⟨a,y,rfl,_,ax,_⟩
    exact ⟨a.property,ax⟩
  · rintro ⟨tX,tx⟩
    obtain ⟨y,ty,out⟩ := eval tX tx
    exact ⟨⟨t,tX⟩,y,rfl,ty,tx,out⟩

end YesMetaZFC.SetTheory.Stationary
