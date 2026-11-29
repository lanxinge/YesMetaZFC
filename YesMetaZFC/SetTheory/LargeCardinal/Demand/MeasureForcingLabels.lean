import YesMetaZFC.SetTheory.LargeCardinal.Demand.MeasureForcingCandidate

/-! # 实际提升商中的候选标签界和下降边绝对性 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal Descriptive Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {N : Structure.{v}} (Z : M.Models ZF) (ZN : N.Models ZF)
variable (e : M.Domain → N.Domain) (ei : Function.Injective e)
variable (ef : ∀ a x, N.mem x (e a) ↔ ∃ d, M.mem d a ∧ e d = x)
local notation "I" => kp_pair_l (ZF.modelsKP Z)

include Z in
private theorem rq_label_bound_at_l {U_t C L U c X A δ q a : M.Domain} (fn : Fn0_d U_t C L)
    (uc : Rd_entry_d U c L) (code : Rd_quad_d c X A δ q) :
    Rq_label_bound_d L U a ↔ M.mem a δ := by
  refine ⟨?_,fun h => ⟨c,X,A,δ,q,uc,code,h⟩⟩
  rintro ⟨d,Y,B,γ,r,ud,code',ag⟩
  have eq := (fn0_function_l (ZF.modelsKP Z) fn).1.2 U d c ud uc
  subst d
  exact (code'.unique_l code).2.2.1 ▸ ag

include ei ef in
theorem rq_label_bound_image_l {ω P κ θ U_t C L U a : M.Domain} {V_t D K π V : N.Domain}
    (old : Rq_pool_quotients_d Z ω P θ U_t C L) (new : Rq_pool_quotients_d ZN (e ω) (e P) (e θ) V_t D K)
    (lifted : Rq_pool_alignment_d ZN e κ θ U_t L V_t K π)
    (uv : Rd_entry_d (e U) V π) (u_t : M.mem U U_t) :
    Rq_label_bound_d L U a ↔ Rq_label_bound_d K V (e a) := by
  obtain ⟨c,_,uc⟩ := old.function.2.1 U u_t
  obtain ⟨n,X,A,δ,q,_,code,_,_,_⟩ := old.row U c uc
  obtain ⟨d,A',r,vd,cd,_,_,_,_,_⟩ := lifted.read U c X A δ q V uc code uv
  exact (rq_label_bound_at_l Z old.function uc code).trans
    ((image_member_l e ei ef).symm.trans (rq_label_bound_at_l ZN new.function vd cd).symm)

include ei ef in
/-- 一条已加载的候选边在原商表和提升商表中有相同的下降真值。 -/
theorem rq_label_step_image_l {ω P Q T s t ℓ κ θ U_t C L n m U V a b : M.Domain}
    {V_t D K π U' V' : N.Domain}
    (old : Rq_pool_quotients_d Z ω P θ U_t C L) (new : Rq_pool_quotients_d ZN (e ω) (e P) (e θ) V_t D K)
    (lifted : Rq_pool_alignment_d ZN e κ θ U_t L V_t K π)
    (cand : Rq_candidate_d ω P Q T s t) (ft : Fn0_d ℓ U_t t)
    (nU : Rd_entry_d n U t) (mV : Rd_entry_d m V t) (nm : M.MemberSubset n m)
    (uu : Rd_entry_d (e U) U' π) (vv : Rd_entry_d (e V) V' π) :
    Rq_label_step_d θ L U V a b ↔ Rq_label_step_d (e θ) K U' V' (e a) (e b) := by
  let kp := ZF.modelsKP Z
  have fn := (fn0_function_l kp ft).1.2
  obtain ⟨c,X,A,δ,q,uc,cc,xx,u,h⟩ := old.at_l Z (ft.bound_l nU).2 cand nU fn
  obtain ⟨d,Y,B,γ,r,vd,dd,yy,v,k⟩ := old.at_l Z (ft.bound_l mV).2 cand mV fn
  obtain ⟨c',A',q',uc',cc',u',_,ub,h',qr⟩ := lifted.read U c X A δ q U' uc cc uu
  obtain ⟨d',B',r',vd',dd',v',_,vb,k',rr⟩ := lifted.read V d Y B γ r V' vd dd vv
  have sx := (rq_words_l Z).mp xx
  have sy := (rq_words_l Z).mp yy
  obtain ⟨t₀,fp,law⟩ := rq_prefix_map_l Z nm sx sy
  have push := (rq_project_iff_push_l Z sx sy u.1 law).mp (cand.2 n m U V nU mV nm)
  have push' := rq_push_image_l Z ZN e ei ef fp push v' u' vb ub
  have lift z := rq_lift_value_image_l Z ZN e ei ef fp push h k h' k'
    v.1 u.1 v'.1 u'.1 push' qr rr a z
  have law' := rq_prefix_law_image_l Z ZN e ei ef fp law
  have fp' := (rq_fn_image_l Z ZN e ei ef Y X t₀).mp fp
  refine (rq_label_step_at_l Z old.function uc vd cc dd fp law).trans
    (?_ : (∃ z, Rq_lift_value_d Y X θ t₀ q r a z ∧ M.mem b z) ↔ _)
  refine Iff.trans ?_ (rq_label_step_at_l ZN new.function uc' vd' cc' dd' fp' law').symm
  constructor
  · rintro ⟨z,az,bz⟩
    exact ⟨e z,(lift z).mp az,(image_member_l e ei ef).mpr bz⟩
  · rintro ⟨z,az,bz⟩
    have zg : N.mem z (e γ) := az.elim fun f ⟨g,_,gz,_⟩ => k'.function.output_mem_of_pairMember gz
    obtain ⟨z₀,_,rfl⟩ := (ef γ z).mp zg
    exact ⟨z₀,(lift z₀).mpr az,(image_member_l e ei ef).mp bz⟩

end YesMetaZFC.SetTheory.LargeCardinal
