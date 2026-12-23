import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateParameterInsert
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateGuardTruth

/-! # 单点参数的有界译码
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {X c e R j g i x y r δ A n h p u η N K : M.Domain}

variable (k : M.Models KP) (o : Bool) in
/-- 原实参为序数时不动。默认值是有序对，不会与序数混淆。 -/
set_predicate Rp_decode_d / rp_decode_m (x y δ) in M using k,k.1,o :=
  ⟪(KP.ord0_sat_l(y) ∧ Formula.satisfies_extensionalEq_iff_eq(x,y)) ∨ Rp_lift_d(x,y,δ)⟫

theoremₛ rp_decode_delta_l {n} (o : Bool) (x y δ : Term n) : (rp_decode_m o x y δ).IsDelta0 :=
  .disj (.conj (KP.ord0_delta_l ..) (.atom ..)) (rp_lift_delta_l ..)

variable {o : Bool}
theoremₛ rp_decode_ord_l (k : M.Models KP) (oy : M.IsOrdinal y) :
    Rp_decode_d o x y δ ↔ x = y :=
  ⟨fun h => h.elim And.right (fun r => (r.nonordinal_l k oy).elim),fun h => .inl ⟨oy,h⟩⟩

theoremₛ Rp_lift_d.decode_l (k : M.Models KP) (h : Rp_lift_d o u y δ) :
    Rp_decode_d o x y δ ↔ x = u :=
  ⟨fun g => g.elim (fun r => (h.nonordinal_l k r.1).elim) (fun r => r.unique_l k.1 h),
    fun e => .inr (e.symm ▸ h)⟩

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
include Z

theoremₛ rp_reader_l (tr : M.TransitiveSet X) (hs : Spred_d I c X A R) (o : Bool) :
    ∃ φ : Sb_src 3, Sbc_reader_d φ X A (Rp_decode_d o) := by
  let ψ := rp_decode_m o (.bound 0 : Term 3) (.bound 1) (.bound 2)
  have hψ : ψ.IsDelta0 := rp_decode_delta_l ..
  have cψ : ψ.FreeClosed := by closedₛ
  haveₛ⟨p,read⟩ := pr_delta_src_l I k (.pure hψ) (pr_base_closed_l _ cψ)
  refine ⟨p,?_⟩
  intro x y u xx yx ux
  let N := smdl_structure_l I (R := R) hs.1.2.1
  let η : Env N 3 := envₛ[⟨x,xx⟩,⟨y,yx⟩,⟨u,ux⟩]
  have eq : (fun i => (η.bound i).val) = fun j => [x,y,u].get j := by rowₛ
  have ok := read hs tr η
  rw [eq] at ok
  exact ok.trans ((pr_base_sat_l I k hs tr η ψ hψ).trans (rp_decode_sat_l k o _ (.bound 0) (.bound 1) (.bound 2)))

end YesMetaZFC.SetTheory.InnerModel
