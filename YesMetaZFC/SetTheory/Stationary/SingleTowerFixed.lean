import YesMetaZFC.SetTheory.Stationary.SingleTowerOrdinals
import YesMetaZFC.SetTheory.Card.Properties.SuccessorBound
import YesMetaZFC.SetTheory.Card.Cantor
open scoped YesMetaZFC.Tactic.Slim

/-! # 可数平稳塔固定其上方的不可达基数

任一较小常值序数的全部前驱由一个较低正则层中的代表给出。
高处强极限保证该层足够小，正则性又界住任一代表的值域。
-/
namespace YesMetaZFC.SetTheory
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (zC : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l zC
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

theoremₛ Structure.IsStrongLimitCardinal.limit_l {θ} (strong : M.IsStrongLimitCardinal I θ) :
    M.IsLimitCardinal I θ := by
  refine ⟨strong.1,fun a ha => ?_⟩
  obtain ⟨A,power,lt⟩ := ZF.exists_powerSet_cardinalLess Z I a
  obtain ⟨b,hb,f,fi⟩ := ZF.ordinal_small_bound_l I Z strong.1.1 (strong.2 _ ha _ power)
  obtain ⟨μ,card⟩ := ZFC.cardinal_rep_l I zC A
  obtain ⟨g,gi⟩ := card.2
  have size := ZF.exists_compositionInjection Z I gi.1 fi
  have mt : M.mem μ θ := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) card.1.1 strong.1.1 with eq | l | r
    · exact (ZF.cardinal_not_le_member_l I Z strong.1 hb (eq ▸ size)).elim
    · exact l
    · obtain ⟨i,ii⟩ := ZF.exists_inclusionInjection Z I (card.1.1.transitive _ r)
      obtain ⟨d,dd⟩ := size
      exact (ZF.cardinal_not_le_member_l I Z strong.1 hb (ZF.exists_compositionInjection Z I ii dd)).elim
  refine ⟨μ,mt,card.1,?_⟩
  have no (sub : M.MemberSubset μ a) : False := by
    obtain ⟨h,hi⟩ := card.2.symm Z I
    obtain ⟨u,ui⟩ := ZF.exists_inclusionInjection Z I sub
    exact lt.2 (ZF.equinumerous_of_cardinalLessOrEqual Z I lt.1 (ZF.exists_compositionInjection Z I hi.1 ui))
  rcases strong.1.1.compare_eq_l Z.1 ha mt with eq | l | r
  · exact (no (eq ▸ fun _ h => h)).elim
  · exact l
  · exact (no ((strong.1.1.mem ha).transitive _ r)).elim

end YesMetaZFC.SetTheory

namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal LargeCardinal Descriptive
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (zC : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l zC
local_alias "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zC))
variable {ω δ V P R : M.Domain} {G : M.Domain → Prop} (hw : M.IsOmega ω)
  (woodin : Woodin_d I δ) (rank : V_d I δ V)
  (carrier : Ct_carrier_d I ω V P)
  (order : ∀ a b, Entry_d M a b R ↔ M.mem a P ∧ M.mem b P ∧ Ft_le_d a b)
  (generic : Generic_d M P R P G)
local_alias "N" => ft_structure_l (ZFC.models_zf_l zC) order generic
local_alias "E" => extension_l M (ZFC.models_zf_l zC) P R P G
variable (e : M.Domain → (E).Domain) (ei : Function.Injective e)
    (ef : ∀ a y, (E).mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    (ground : ∀ a, Gval_d M P R P G a (e a))
    (π : (N).Domain → (E).Domain) (pi : Function.Injective π)
    (pf : ∀ a y, (E).mem y (π a) ↔ ∃ b, (N).mem b a ∧ π b = y)
    (copies : ∀ p, Ct_copy_d zC order generic e p (π p))
include hw woodin rank carrier ei ef ground pi pf copies

theoremₛ ct_inaccessible_fixed_l {θ} (dt : M.mem δ θ)
    (reg : M.IsRegularCardinal I θ) (strong : M.IsStrongLimitCardinal I θ)
    {a} (image : Ft_image_d Z order generic θ a) : π a = e θ := by
  have ze := preserves_zf_l (ct_order_l Z carrier order) Z generic
  obtain ⟨w,_,ww,wd,_,_,_,_⟩ := id woodin
  have wt := strong.1.1.transitive _ dt ω (ww.eq_l Z.1 hw ▸ wd)
  obtain ⟨_,_,lower⟩ := ct_ordinal_dominates_l zC hw woodin rank carrier order generic e ei ef ground
    π pi pf copies strong.1.1 image
  apply ze.1.eq_of_same_members
  intro y
  refine ⟨?_,lower y⟩
  intro ya
  obtain ⟨p,pa,rfl⟩ := (pf _ _).mp ya
  obtain ⟨r,eq,fn⟩ := ft_image_representative_l Z order generic image pa
  have rv := ((carrier r.condition).mp (generic.proper _ r.generic).1).1.1
  obtain ⟨μ,mt,sm⟩ := ZFC.inaccessible_level_small_l I zC hw wt reg strong dt rank
  obtain ⟨l,li⟩ := ZF.exists_inclusionInjection Z I (v_transitive_l I rank _ rv)
  obtain ⟨k',ki⟩ := sm
  obtain ⟨α,at',bounded⟩ := ZF.ord_range_bound_l I Z reg mt (ZF.exists_compositionInjection Z I li ki) fn
  obtain ⟨q,iq,rq⟩ := ft_representative_member_l Z order generic r bounded
  have pq : (N).mem p q := eq ▸ rq
  obtain ⟨b,bt,db,ab⟩ : ∃ b, M.mem b θ ∧ (δ = b ∨ M.mem δ b) ∧ (α = b ∨ M.mem α b) := by
    rcases strong.1.1.compare_eq_l Z.1 dt at' with eq | da | ad
    · exact ⟨α,at',Or.inl eq,Or.inl rfl⟩
    · exact ⟨α,at',Or.inr da,Or.inl rfl⟩
    · exact ⟨δ,dt,Or.inl rfl,Or.inr ad⟩
  obtain ⟨_,γ,_,_,gt,_,rg,bg⟩ := ZFC.limit_successor_l I zC hw (strong.limit_l zC) wt bt
  have dg := db.elim (fun h => h.symm ▸ bg) (rg.isCardinal.1.transitive _ bg _)
  have ag := ab.elim (fun h => h.symm ▸ bg) (rg.isCardinal.1.transitive _ bg _)
  obtain ⟨W,rW⟩ := ZF.v_exists_l I Z rg.isCardinal.1
  obtain ⟨ν,nt,size⟩ := ZFC.inaccessible_level_small_l I zC hw wt reg strong gt rW
  obtain ⟨high,below⟩ := ct_rank_height_bound_l zC hw woodin rank carrier order generic e ei ef ground
    π pi pf copies dg rg rW wt reg nt size
  exact high.isCardinal.1.transitive _ (below α ag q iq) _ ((image_member_l π pi pf).mpr pq)

end YesMetaZFC.SetTheory.Stationary
