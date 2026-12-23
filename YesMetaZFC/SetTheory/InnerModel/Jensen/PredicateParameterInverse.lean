import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateParameterSingleTerm

/-! # 固定低序数时单值壳与图的值域
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S j P i x y a b r V z t h q p v : M.Domain}
variable {η B U K l : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (hw : M.IsOmega ω)
    (hs : Spred_d I c X B R) (ht : Spred_d I b Y U S)
    (tr : M.TransitiveSet X) (ty : M.TransitiveSet Y) (cl : Rd_closed_d X)
    (map : Spred_s0map_d I c R b S j hs.1 ht.1)
    {g : Ru_kind M} {kind : Ru_kind M} (pres : Rp_map_d hs ht g kind j)
    (fix : ∀ i, M.mem i r → Rd_entry_d i i j) (pq : Rd_entry_d p q j)
include Z hw hs ht tr ty cl map pres fix pq

/-- 目标中仅用固定低序数和参数像单值指定的元素都有原像。
若该值不是参数本身，就反射“存在与参数不同的值”。 -/
theoremₛ Rp_term_d.preimage_l (yy : M.mem y Y) (term : Rp_term_d ω r ht kind q y) :
    ∃ x, Rd_entry_d x y j ∧ Rp_term_d ω r hs g p x := by
  have fn := map.inject.1
  have px := fn.input_mem_of_pairMember pq
  have qy := fn.output_mem_of_pairMember pq
  haveₛ⟨P,Py,fin,sub,Φ,⟨φ,pr,hc,read⟩,one⟩ := term
  have fixed i (ip : M.mem i P) := fix _ (sub _ ip)
  have Px := rd_finite_mem_l Z hw cl px fin (fun _ h => fn.input_mem_of_pairMember (fixed _ h))
  have PP : Rd_entry_d P P j := by
    haveₛ⟨V,_,pv⟩ := fn.2.2 _ Px
    have im := (map.finite_image_l Z hw hs ht tr ty cl (cl.naturals_l Z hw px) pv fin).2
    have eq := Z.1.eq_of_same_members V P fun t => (im _).trans
      ⟨fun ⟨i,ip,it⟩ => fn.1.2 _ _ _ (fixed _ ip) it ▸ ip,fun h => ⟨t,h,fixed _ h⟩⟩
    exact eq ▸ pv
  have test z (zy : M.mem z Y) : Rp_instance_d ht kind φ z P q ↔ z = y :=
    (rp_instance_iff_l (hs := ht) (Φ := Φ) hc read zy Py).trans (one _ zy)
  have inRange : ∃ x, Rd_entry_d x y j := by
    by_cases eq : y = q
    · exact ⟨p,eq.symm ▸ pq⟩
    haveₛ⟨ψ,ps,cs,law⟩ := rp_other_l Z pr hc
    have hit := (law ht kind ty q P q qy Py).mpr ⟨y,yy,eq,(test _ yy).mpr rfl⟩
    have back := (pres ψ ps cs p q P P p q pq PP pq).mpr hit
    haveₛ⟨x,xx,_,ok⟩ := (law hs g tr p P p px Px).mp back
    haveₛ⟨t,tt,xt⟩ := fn.2.2 _ xx
    exact ⟨x,(test t tt).mp ((pres φ pr hc x t P P p q xt PP pq).mp ok) ▸ xt⟩
  haveₛ⟨x,xy⟩ := inRange
  let Ψ := fun a b v => Rs_sat_d hs φ (fun i => [a,b,v].get i)
  have form : Rp_form_d hs (l := 3) (fun v => Ψ (v 0) (v 1) (v 2)) := by
    refine ⟨φ,pr,hc,fun η => (rs_sat_iff_l hs hc η).symm.trans (iff_of_eq ?_)⟩
    unfold Ψ
    apply congrArg (Rs_sat_d hs φ)
    rowₛ
  refine ⟨x,xy,P,Px,fin,sub,Ψ,form,fun z zx => ?_⟩
  haveₛ⟨t,tt,zt⟩ := fn.2.2 _ zx
  exact (pres φ pr hc z t P P p q zt PP pq).trans ((test _ tt).trans
    ⟨fun e => map.inject.2 _ _ _ (e ▸ zt) xy,fun e => fn.1.2 _ _ _ (e ▸ zt) xy⟩)

/-- 源由 r 以下序数和 p 生成时，图的值域恰是目标中相应的单值壳。 -/
theoremₛ Rp_gen_d.range_l (gen : Rp_gen_d ω r hs g p) (yy : M.mem y Y) :
    (∃ x, Rd_entry_d x y j) ↔ Rp_term_d ω r ht kind q y := by
  refine ⟨?_,fun hit => (hit.preimage_l Z hw hs ht tr ty cl map pres fix pq yy).imp fun _ h => h.1⟩
  rintro ⟨x,xy⟩
  have low i t (ir : M.mem i r) (it : Rd_entry_d i t j) :=
    show M.mem t r from map.inject.1.1.2 _ _ _ (fix i ir) it ▸ ir
  exact (gen _ (map.inject.1.input_mem_of_pairMember xy)).image_l Z hw hs ht tr ty cl map pres low pq xy

end YesMetaZFC.SetTheory.InnerModel
