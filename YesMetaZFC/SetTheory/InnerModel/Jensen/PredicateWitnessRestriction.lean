import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateConstructionTrace
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateInternalWitnessHull

/-! # 增加谓词后保留原来的见证壳

用无参数的截面公式核验每个局部见证证书。无需先将证书放进更小的层，
故后继宏层也可使用。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω c X θ A B D F G H P Q R S T U V W : M.Domain}
variable {a b p q r s t u v w x y z i j m n α β γ δ η κ ξ ρ σ τ ν : M.Domain}
variable {C E L N d f g : M.Domain}
variable {e e' x' y' f' g' u' v' p' q' t' r' : M.Domain}
variable {Y O W' L' b' a' : M.Domain}
variable {A' B' C' D' N' T' X' Z₀ J : M.Domain}

theoremₛ ra_tag_delta_l {d} (j : Nat) (V w v : Term d) : (ra_tag_m j V w v).IsDelta0 :=
  .existsMem _ (.conj (num0_delta_l ..) (kpair0_delta_l ..))

theoremₛ Ra_tag_d.mono_l {n} (tag : Ra_tag_d n V w v) (vy : M.MemberSubset V Y) :
    Ra_tag_d n Y w v := by
  haveₛ⟨i,iv,num,h⟩ := tag
  exact ⟨i,vy i iv,num,h⟩

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

variable (ob : M.IsOrdinal β) (ly : Ja_value_d A β Y) (dst : Spred_d I e Y E S)
    (old : Rp_form_d dst (l := 2) (fun v => Ra_cut_d B (v 0) (v 1)))
    (hw : M.IsOmega ω) (hs : Spred_d I c Y B R) (cl : Ra_closed_d B Y)
local_alias "N₀" => smdl_structure_l I (R := S) dst.1.2.1
include ob ly dst old hw hs cl

theoremₛ Rw_hull_d.forget_l (h : Rw_hull_d k ω e Y H) : Rw_hull_d k ω c Y H := by
  have ty := ja_value_trans_l K ly
  have rules := rp_closed_l dst
  have body : Rp_form_d dst (l := 9) (fun v =>
      Ra_swc_d k (v 4) (v 3) (v 2) (v 1) (v 0) (v 5) (v 6) (v 7) (v 8)) :=
    rp_delta_l Z dst ty (set! (W R D U x u a i s) ⟪⌜ra_swc_m⌝ₚ(x,U,D,R,W,u,a,i,s)⟫)
      (ra_swc_delta_l ..) (by closedₛ) (fun _ => ra_swc_sat_l k ..)
  have test := rules.conj (rules.rename old (Fin.cases (3 : Fin 9) (fun _ => 2))) body
  haveₛ⟨φ,pr,cf,law⟩ := rules.ex (rules.ex (rules.ex (rules.ex test)))
  refine ⟨h.1,h.2.1,h.2.2.1,?_⟩
  rintro u uh a n F r ha i iw s sh ⟨x,xy,yes⟩
  have ah := rd_sformula_mem_l Z hw h.2.2.1 h.2.1 ha.1
  let η : Env N₀ 4 := envₛ[⟨u,h.1 _ uh⟩,⟨a,h.1 _ ah⟩,⟨i,h.1 _ (h.2.1 i iw)⟩,⟨s,h.1 _ sh⟩]
  have args : ∀ j, M.mem (η.bound j).val H := by rowₛ [uh, ah, h.2.1 i iw, sh]
  have read (z : N₀.Domain) : Formula.satisfies (η.push z) φ ↔ Ssk_wit_d I ω c Y u a i s z.val := by
    refine (law _).trans (Iff.trans ?_ (ja_s1_witness_cert_l Z hw ob ly hs cl ha
      (h.1 _ ah) (h.1 _ uh) iw z.property).symm)
    constructor
    · rintro ⟨U,uy,D,dy,R,ry,W,wy,cut,cert⟩
      exact ⟨⟨U,uy⟩,⟨D,dy⟩,⟨R,ry⟩,⟨W,wy⟩,cut,cert⟩
    · rintro ⟨U,D,R,W,cut,cert⟩
      exact ⟨U.val,U.property,D.val,D.property,R.val,R.property,W.val,W.property,cut,cert⟩
  obtain ⟨z,zh,hz⟩ := h.witnesses_l Z hw dst ty pr cf η args ⟨⟨x,xy⟩,(read _).mpr yes⟩
  balance via []

end YesMetaZFC.SetTheory.InnerModel
