import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.RelationOperations
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.PureLos

/-! # 带参数的单值查询与逐点传递
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S j d P i x b r n z t H F p u v w : M.Domain}
variable {B J L Q U G p' K l : M.Domain}

/-- 参数 p 与合法的整表输入 w 配对后，用纯公式检验值 z 和有限实参 x。 -/
def Eu_query_d {I : kpair_convention_l.Interpretation M} (hs : Spred_d I c X B R)
    (φ : Formula 1 3) (p z w x : M.Domain) : Prop :=
  ∃ v, M.mem v X ∧ KPair_d M v p w ∧ Rs_sat_d hs φ (fun i => [z,x,v].get i)

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable {kind : Ru_kind M}
variable (act : Eu_action_d k ω c X B R d H P L F G Q Y J b U S j kind)
include Z act

/-- 固定参数随对角图取像。输出、整表输入和有限实参三列可同时变化。 -/
theoremₛ Eu_action_d.query_l {φ : Formula 1 3} (pr : Pr_sigma1_d φ) (cl : φ.FreeClosed)
    (pp : Rd_entry_d p p' j) :
    Rs_def_d act.quot.source.model (n := 3)
      (fun v => Eu_query_d act.quot.source.model φ p (v 0) (v 1) (v 2)) ∧
    Eu_relation_d (l := 3) ω d L F J
      (fun v => Eu_query_d act.quot.source.model φ p (v 0) (v 1) (v 2))
      (fun v => Eu_query_d act.quot.target φ p' (v 0) (v 1) (v 2)) := by
  have uq := act.quot
  haveₛ⟨_,_,_,lx,_⟩ := uq.order
  have px := act.elementary.inject.1.input_mem_of_pairMember pp
  have tag : Rs_def_d uq.source.model (n := 4) (fun v => KPair_d M (v 0) p (v 2)) :=
    rs_delta_l Z uq.source.model (ja_value_trans_l K lx) envₛ[p] (by rowₛ)
      (set! (u _ w _ p) ⟪⌜kpair0_m⌝ₚ(u,p,w)⟫) (kpair0_delta_l ..) (by closedₛ)
        (fun _ => kpair0_sat_l Z.1 ..)
  let arg : Fin 3 → Fin 4 := fun i => [1,3,0].get i
  let src := fun v : Fin 4 → M.Domain => KPair_d M (v 0) p (v 2) ∧
    Rs_sat_d uq.source.model φ (fun i => [v 1,v 3,v 0].get i)
  let dst := fun v : Fin 4 → M.Domain => KPair_d M (v 0) p' (v 2) ∧
    Rs_sat_d uq.target φ (fun i => [v 1,v 3,v 0].get i)
  have mat : Rs_def_d uq.source.model src := by
    refine (tag.and_l ((rs_sat_def_l uq.source.model pr cl).reindex_l arg)).congr_l ?_
    intro v _
    have eq : (fun i => v (arg i)) = (fun i : Fin 3 => [v 1,v 3,v 0].get i) := by rowₛ
    rw [eq]
  refine ⟨mat.exists_l (n := 3),Eu_relation_d.exists_l Z uq (l := 3) (Ψ := dst) mat ?_⟩
  intro ps v vals
  haveₛ⟨r,rp,fixed⟩ := act.diagonal pp
  let ns : Fin 3 → M.Domain := fun i => [ps 0,r,ps 2].get i
  let vs : Fin 3 → M.Domain := fun i => [v 0,p',v 2].get i
  have pairing : ∀ i, Rd_entry_d (ns i) (vs i) J := by rowₛ [vals 0,vals 2]
  have pair := uq.read_l Z pairing (set! (u p w) ⟪⌜kpair0_m⌝ₚ(u,p,w)⟫)
    (kpair0_delta_l ..) (by closedₛ) (Φ := fun u => KPair_d M (u 0) (u 1) (u 2))
    (fun _ => kpair0_sat_l Z.1 ..)
  let qs : Fin 3 → M.Domain := fun i => [ps 1,ps 3,ps 0].get i
  have data : ∀ i, Rd_entry_d (qs i) ([v 1,v 3,v 0].get i) J := by rowₛ [vals 1,vals 3,vals 0]
  have sat := uq.sat_l Z pr cl data
  constructor
  · rintro ⟨key,yes⟩
    refine Ew_big_d.mono_l (Ew_big_d.and_l Z uq.measures uq.source.omega (pair.mp key)
      (sat.mp yes)) fun e fe ok w ev => ?_
    have eq := fixed e fe
    exact ⟨ok.1 (fun i => [w 0,p,w 2].get i) (by rowₛ [ev 0,ev 2]),
      ok.2 (fun i => [w 1,w 3,w 0].get i) (by rowₛ [ev 1,ev 3,ev 0])⟩
  intro yes
  have node i := (uq.raw.node _).mp (uq.collapse.function.bound_l (vals i)).1
  refine ⟨pair.mpr (Ew_big_d.mono_l yes ?_),sat.mpr (Ew_big_d.mono_l yes ?_)⟩
  · intro e fe ok w ev
    haveₛ⟨z,_,pz,_⟩ := (node 1).value_l k fe
    haveₛ⟨x,_,qx,_⟩ := (node 3).value_l k fe
    have eq := ((uq.raw.node _).mp (uq.collapse.function.bound_l rp).1).unique_l k fe
      (fixed e fe) (ev 1)
    exact eq ▸ (ok (fun i => [w 0,z,w 2,x].get i) (by rowₛ [ev 0,ev 2])).1
  intro e fe ok w ev
  haveₛ⟨t,_,rt,_⟩ := (node 2).value_l k fe
  have eq : (fun i : Fin 3 => [w 0,w 1,w 2].get i) = w := by rowₛ
  exact eq ▸ (ok (fun i => [w 2,w 0,t,w 1].get i) (by rowₛ [ev 0,ev 1,ev 2])).2

end YesMetaZFC.SetTheory.LargeCardinal
