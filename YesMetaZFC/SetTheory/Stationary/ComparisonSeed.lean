import YesMetaZFC.SetTheory.Stationary.ComparisonSource
import YesMetaZFC.SetTheory.Stationary.SingleTowerWords
import YesMetaZFC.SetTheory.Stationary.SingleTowerReals
open scoped YesMetaZFC.Tactic.Slim

/-! # 低塔种子排除坏比较壳 -/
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
variable {j : M.Domain → (N).Domain} (image : ∀ x, Ft_image_d Z order generic x (j x))
local_alias "ZE" => preserves_zf_l (ct_order_l Z carrier order) Z generic
local_alias "ZN" => ZFC.models_zf_l (ft_models_zfc_l zC hw rank (Ct_carrier_d.refines_l I carrier) order generic)
variable (fixed : π (j ω) = e ω) (nat : ∀ n, M.mem n ω → π (j n) = e n)
variable {β D U L i θ C J Y F : M.Domain}
  (ms : Ms_scheme_d Z ω β D U L i θ C J Y F)
  (low : M.mem δ β) (fix : π (j θ) = e θ)

include hw woodin rank carrier ei ef ground pi pf copies image fixed nat ms low in
theoremₛ mq_parameter_fixed_l {T Q W A B B'}
    (nodes : ∀ p, M.mem p W ↔ M.mem p F ∧ Rq_complement_node_d ω D Q T U i θ J θ p)
    (quad : Rd_quad_d A θ W B B') (left : Fn0_d ω ω B) (right : Fn0_d ω ω B') :
    π (j A) = e A := by
  have elem : Pe_d j := ct_embedding_l zC hw rank carrier order generic image
  have above := ms.strong.1.1.transitive _ ms.budget.above _ low
  have fix := ct_inaccessible_fixed_l zC hw woodin rank carrier order generic e ei ef ground π pi pf copies
    above ms.regular ms.strong (image θ)
  have tw := ct_scale_fixed_l zC hw woodin rank carrier order generic e ei ef ground π pi pf copies image fixed nat ms low fix nodes
  have real {s} := ct_digit_word_l zC hw rank carrier order generic e ei ef π pi pf image fixed nat
    (k := ω) (s := s) (fun _ h => h) fixed
  have new : Rd_quad_d (j A) (j θ) (j W) (j B) (j B') := by
    transferₛ from quad via elem using [Z.1,ZN.1] reading rd_quad_sat_l
  have n := rd_quad_image_l π pf new
  rw [fix,tw,real left,real right] at n
  obtain ⟨p,hp,q,hq,code⟩ := rd_quad_image_l e ef quad
  obtain ⟨p',hp',q',hq',code'⟩ := n
  obtain rfl := kpair_unique_l (E) ZE.1 hp hp'
  obtain rfl := kpair_unique_l (E) ZE.1 hq hq'
  exact kpair_unique_l (E) ZE.1 code' code

private set_predicate Mq_all_bad_d / mq_all_bad_m (ω X B S a A C₀) in M using Z :=
  ⟪∀ y ∈ C₀, Mq_bad_d(ω,X,B,S,a,A,y)⟫

include hw woodin rank carrier ei ef ground pi pf copies image fixed in
/-- 若接受坏壳族，塔目标会在常值像种子处给出同一个错误答案。 -/
theoremₛ mq_seed_false_l {X c r B S a A K C₀}
    (src : Mq_source_d Z ω B S A X c r a K) (xV : M.mem X V)
    (un : M.IsUnionOf X C₀) (accepted : G C₀) (fixA : π (j A) = e A)
    (bad : ∀ y, M.mem y C₀ → Mq_bad_d Z ω X B S a A y) : False := by
  let kn := ZF.modelsKP ZN
  let cn := ft_models_zfc_l zC hw rank (Ct_carrier_d.refines_l I carrier) order generic
  have elem : Pe_d j := ct_embedding_l zC hw rank carrier order generic image
  obtain ⟨s,D,F,_,tr,iso,dx,_,_,back,hit⟩ :=
    ct_seed_collapse_l zC hw woodin rank carrier order generic e ei ef ground π pi pf copies xV src.trans
  have sc := (hit C₀ (generic.proper _ accepted).1 un _ (image _)).mpr accepted
  have all : Mq_all_bad_d zC ω X B S a A C₀ := bad
  have all' : Mq_all_bad_d cn (j ω) (j X) (j B) (j S) (j a) (j A) (j C₀) := by
    transferₛ from all via elem using [zC,cn] reading mq_all_bad_sat_l
  obtain ⟨_,_,D',F',w,q,t,b,⟨tr',iso'⟩,ww,qq,tt,ab,wrong⟩ := all' s sc
  obtain ⟨rfl,rfl⟩ := mc_map_unique_l (ZF.models_kpi_l ZN) iso.toMc_map_d iso'.toMc_map_d tr tr'
  have points (u : M.Domain) (hu : G u) : ∃ z, M.mem z u := by
    balance via [((carrier u).mp (generic.proper u hu).1).1]
  have same {u : M.Domain} {v} (ux : M.mem u X) (uv : Rd_entry_d (j u) v F) : π v = e u := by
    obtain ⟨q,⟨p,hp,pq⟩,read⟩ := back u ux
    obtain rfl := (ft_image_eq_l Z order generic points hp (image u)).mpr rfl
    exact ((fn0_function_l kn iso.function).1.2 _ _ _ pq uv) ▸ read
  have ew := same (src.small _ src.numbers) ww
  have eq := same (src.small _ src.conditions) qq
  have et := same (src.small _ src.relation) tt
  have eb := same src.parameter ab
  have jw : (N).IsOmega (j ω) := by transferₛ from hw via elem reading Formula.satisfies_isOmega_iff
  have wn : (N).IsOmega w := (pi (fixed.trans ew.symm)) ▸ jw
  have we := image_omega_kp_l π pi pf ZN (ZF.modelsKP ZE) wn
  obtain ⟨H,x,code,fx,failure⟩ := wrong
  have cmp := mq_query_image_l ZN ZE π pi pf (a := j A) (z := x) wn we (ZFC.dc_l (kp_pair_l kn) cn wn)
  have lifted : Mq_counter_d ZE (π D) (π q) (π t) (π w) (π b) (π (j A)) := by
    refine ⟨π H,π x,code.image_l ZN ZE.1 π pi pf,(fe_fn_image_l ZN.1 ZE.1 π pi pf _ _ _).mp fx,?_⟩
    rcases failure with ⟨claim,no⟩ | ⟨claim,yes⟩
    · exact .inl ⟨claim.image_l ZN π pi pf (ZF.modelsKP ZE),fun h => no (cmp.mpr h)⟩
    · exact .inr ⟨claim.image_l ZN π pi pf (ZF.modelsKP ZE),cmp.mp yes⟩
  rw [dx,eq,et,ew,eb,fixA] at lifted
  exact src.correct_l Z ZE e ei ef lifted

end YesMetaZFC.SetTheory.Stationary
