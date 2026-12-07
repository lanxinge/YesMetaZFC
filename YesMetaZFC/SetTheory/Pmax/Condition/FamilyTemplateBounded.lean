import YesMetaZFC.SetTheory.Pmax.Condition.FamilyTemplateLogic
import YesMetaZFC.SetTheory.Pmax.Parameter.TemplateBoundedTree

/-! # 用实际交叉秩比较数值树和原模板 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Relative Descriptive LargeCardinal Model.Forcing.Internal
universe u
variable {M E : Structure.{u}} (CM : M.Models ZFC) (ZE : E.Models ZF)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
local_alias "KE" => ZF.modelsKP ZE
local_alias "J" => kp_pair_l KE

/-- 两份独立构造的有界真值树沿同一编号解释。地面交叉排斥秩使原模板
    在外部的新实参数上保持同一个真值。 -/
theorem co_family_template_delta_l (e : M.Domain → E.Domain) (ei : Function.Injective e)
    (ef : ∀ a x, E.mem x (e a) ↔ ∃ b, M.mem b a ∧ e b = x)
    {ω Ω Λ A T S : M.Domain} {C : E.Domain} {n : Nat} {ψ : Rt_form_m n}
    (d : Co_family_budget_d CM ω Ω Λ A) (hw : M.IsOmega ω) (ba : Baire_d J (e ω) C)
    (tW : M.mem T d.W) (sW : M.mem S d.W) (repr : Kq_template_d I ω A d.B d.Q d.F T ψ)
    (p : ∀ x, Fn0_d ω ω x → (Tp_projection_d I ω ω d.Q d.F T x ↔ ¬ Tp_projection_d I ω ω d.Q d.F S x))
    (pe : ∀ x, Fn0_d (e ω) (e ω) x →
      (Tp_projection_d J (e ω) (e ω) (e d.Q) (e d.F) (e T) x ↔
        ¬ Tp_projection_d J (e ω) (e ω) (e d.Q) (e d.F) (e S) x))
    (φ : Formula 1 n) (hc : φ.FreeClosed) (hd : φ.IsDelta0)
    (read : ∀ v, Rt_truth_d A d.B ψ v ↔ Formula.satisfies ⟨v,fun _ => A⟩ φ) (free : E.Domain) :
    ∀ v : Fin n → E.Domain, (∀ j, E.mem (v j) C) →
      (Kq_value_d J (e ω) (e d.Q) (e d.F) (e T) v ↔ Formula.satisfies ⟨v,fun _ => free⟩ φ) := by
  obtain_dep ⟨T',ht,_,vt⟩ := kq_normalized_tree_l CM d hw tW n
  obtain_dep ⟨S',hs,_,vs⟩ := kq_normalized_tree_l CM d hw sW n
  obtain_dep ⟨P,F,U,pr,sp,ut,u⟩ := kq_bounded_tree_l CM hw d.n_pair d.real_words φ hc hd
  obtain_dep ⟨Q,G,V,qr,sq,vt',v'⟩ := kq_bounded_tree_l CM hw d.n_pair d.real_words (.neg φ) hc (.neg hd)
  have full : ∀ a y, M.mem y (id a) ↔ ∃ b, M.mem b a ∧ id b = y :=
    fun a y => ⟨fun h => ⟨y,h,rfl⟩,fun ⟨_,h,e⟩ => e ▸ h⟩
  have idi : Function.Injective (id : M.Domain → M.Domain) := fun _ _ h => h
  have from_g {w : Fin n → M.Domain} {x : M.Domain} (raw : Kq_raw_d I ω d.Jω w x) :
      Tp_projection_d I ω ω d.Q d.F T' x ↔ Tp_projection_d I ω ω P F U x :=
    (vt M Z id idi full d.baire w x raw).trans
      ((repr.value_l CM w (fun i => (d.baire.2 _).mpr (fn0_function_l K (raw.real_l.2 i)))).trans
        ((read w).trans (u M Z id idi full hw w x raw A).symm))
  have groundT x (fx : Fn0_d ω ω x) :
      Tp_projection_d I ω ω d.Q d.F S' x ↔ ¬ Tp_projection_d I ω ω d.Q d.F T' x := by
    obtain_dep ⟨w,raw⟩ := kq_raw_decode_l Z d.n_pair fx n
    have wB i := (d.baire.2 (w i)).mpr (fn0_function_l K (raw.real_l.2 i))
    have comp := kq_value_complement_l Z d.baire w wB p
    have swap : Kq_value_d I ω d.Q d.F S w ↔ ¬ Kq_value_d I ω d.Q d.F T w :=
      ⟨fun no yes => comp.mp yes no,fun hn => Classical.byContradiction fun ns => hn (comp.mpr ns)⟩
    exact (vs M Z id idi full d.baire w x raw).trans (swap.trans
      (not_congr (vt M Z id idi full d.baire w x raw).symm))
  have groundU x (fx : Fn0_d ω ω x) : Tp_projection_d I ω ω Q G V x ↔ ¬ Tp_projection_d I ω ω P F U x := by
    obtain_dep ⟨w,raw⟩ := kq_raw_decode_l Z d.n_pair fx n
    exact (v' M Z id idi full hw w x raw A).trans ((Formula.satisfies_neg_iff ..).trans
      (not_congr (u M Z id idi full hw w x raw A).symm))
  have dg := kq_digits_image_l Z ZE e ei ef d.n_pair
  have coverT x (fx : Fn0_d (e ω) (e ω) x) :
      Tp_projection_d J (e ω) (e ω) (e d.Q) (e d.F) (e T') x ∨
        Tp_projection_d J (e ω) (e ω) (e d.Q) (e d.F) (e S') x := by
    obtain_dep ⟨w,raw⟩ := kq_raw_decode_l ZE dg fx n
    have wB i := (ba.2 (w i)).mpr (fn0_function_l KE (raw.real_l.2 i))
    have comp := kq_value_complement_l ZE ba w wB pe
    rcases Classical.em (Kq_value_d J (e ω) (e d.Q) (e d.F) (e S) w) with hn | hn
    · exact .inr ((vs E ZE e ei ef ba w x raw).mpr hn)
    · exact .inl ((vt E ZE e ei ef ba w x raw).mpr (comp.mpr hn))
  have coverU x (fx : Fn0_d (e ω) (e ω) x) :
      Tp_projection_d J (e ω) (e ω) (e P) (e F) (e U) x ∨
        Tp_projection_d J (e ω) (e ω) (e Q) (e G) (e V) x := by
    obtain_dep ⟨w,raw⟩ := kq_raw_decode_l ZE dg fx n
    rcases Classical.em (Formula.satisfies (⟨w,fun _ => free⟩ : Env E n) φ) with h | h
    · exact .inl ((u E ZE e ei ef ba.1 w x raw free).mpr h)
    · exact .inr ((v' E ZE e ei ef ba.1 w x raw free).mpr ((Formula.satisfies_neg_iff ..).mpr h))
  have agree := rq_projection_equal_image_l Z ZE e ei ef hw ba.1 (ZFC.dc_l I CM hw)
    d.pair d.pair pr qr d.words d.words sp sq ht hs ut vt'
    (fun x fx => (kq_raw_decode_l Z d.n_pair fx n).elim fun w raw => from_g raw)
    groundT groundU coverT coverU
  intro v vC
  obtain_dep ⟨x,raw⟩ := kq_raw_encode_l ZE dg v (fun i => fn0_of_function_l KE ((ba.2 _).mp (vC i)))
  exact (vt E ZE e ei ef ba v x raw).symm.trans ((agree x).trans (u E ZE e ei ef ba.1 v x raw free))

end YesMetaZFC.SetTheory.Pmax
