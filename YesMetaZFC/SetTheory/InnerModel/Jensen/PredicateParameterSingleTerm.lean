import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateParameterSingleton
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateBoundedFinite
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateImageUnion

/-! # 单值定义在初等图下的像
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c R S j P i x y a b z t q p v η B Q U : M.Domain}
variable {ρ τ K l : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
include Z

/-- 本级初等图保持单值定义。只要求源支持中的序数取像后仍在指定目标界内。
额外解由同公式再加不等检查反射，无须同级选值。 -/
theoremₛ Rp_term_d.image_l (hw : M.IsOmega ω)
    (hs : Spred_d I c X B R) (ht : Spred_d I b Y U S)
    (tr : M.TransitiveSet X) (ty : M.TransitiveSet Y) (cl : Rd_closed_d X)
    (map : Spred_s0map_d I c R b S j hs.1 ht.1)
    {g : Ru_kind M} {kind : Ru_kind M} (pres : Rp_map_d hs ht g kind j)
    (image : ∀ i z, M.mem i ρ → Rd_entry_d i z j → M.mem z τ)
    (pq : Rd_entry_d p q j) (xy : Rd_entry_d x y j)
    (term : Rp_term_d ω ρ hs g p x) : Rp_term_d ω τ ht kind q y := by
  have fn := map.inject.1
  have xx := fn.input_mem_of_pairMember xy
  have yy := fn.output_mem_of_pairMember xy
  haveₛ⟨P,Px,fin,sub,Φ,⟨φ,pr,hc,read⟩,one⟩ := term
  haveₛ⟨Q,Qy,pair⟩ := fn.2.2 _ Px
  haveₛ⟨finite,im⟩ := map.finite_image_l Z hw hs ht tr ty cl (cl.naturals_l Z hw xx) pair fin
  have low : M.MemberSubset Q τ := by
    intro z hz
    haveₛ⟨i,ip,iz⟩ := (im _).mp hz
    exact image i z (sub _ ip) iz
  have src t (tx : M.mem t X) : Rp_instance_d hs g φ t P p ↔ t = x :=
    (rp_instance_iff_l (hs := hs) (Φ := Φ) hc read tx Px).trans (one _ tx)
  have hit := (pres φ pr hc x y P Q p q xy pair pq).mp ((src _ xx).mpr rfl)
  let Ψ := fun a b v => Rs_sat_d ht φ (fun i => [a,b,v].get i)
  have test : Rp_form_d ht (l := 3) (fun v => Ψ (v 0) (v 1) (v 2)) := by
    refine ⟨φ,pr,hc,fun η => (rs_sat_iff_l ht hc η).symm.trans (iff_of_eq ?_)⟩
    unfold Ψ
    apply congrArg (Rs_sat_d ht φ)
    rowₛ
  refine ⟨Q,Qy,finite,low,Ψ,test,fun z zy => ⟨?_,fun eq => eq.symm ▸ hit⟩⟩
  intro value
  apply Classical.byContradiction
  intro ne
  haveₛ⟨ψ,ps,cs,law⟩ := rp_other_l Z pr hc
  have bad := (law ht kind ty y Q q yy Qy).mpr ⟨z,zy,ne,value⟩
  have back := (pres ψ ps cs x y P Q p q xy pair pq).mpr bad
  haveₛ⟨a,ax,ne',val⟩ := (law hs g tr x P p xx Px).mp back
  exact ne' ((src _ ax).mp val)

end YesMetaZFC.SetTheory.InnerModel
