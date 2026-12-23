import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.Difference
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.TableTransfer
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaReflection

/-! # 高次商保留低级投射处的缺表
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S j d P i x y a b r A V n z t H D : M.Domain}
variable {F q p u v w β m E E' B J L Q s T U W G i' ρ σ τ : M.Domain}
variable {ν θ K : M.Domain}

section
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable {kind : Ru_kind M}
variable (act : Eu_action_d k ω c X B R d H P L F G Q Y J b U S j kind)
include Z act

theoremₛ Eu_action_d.bounded_l : Ra_delta_map_d k X Y j := by
  haveₛ⟨_,_,_,lx,_⟩ := act.quot.order
  have emb : Spred_s1_emb_d I X B Y U j :=
    ⟨c,R,b,S,act.quot.source.model,act.quot.target,act.elementary⟩
  exact emb.bounded_l k (ja_value_trans_l K lx) act.quot.collapse.transitive

end

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (act : Eu_action_d k ω c X B R d H P L F G Q Y J b U S j (.step θ m D σ))
include Z act

/-- 源在任意低级投射处缺失的整表在目标也缺失。若目标整表有代表，
取它与源整表第一次不同的界，再取该界上的准确小表。
目标认为这两张表相符，回到同一正条件就与那处分歧冲突。 -/
theoremₛ Eu_action_d.missing_l (ob : M.IsOrdinal β)
    (lev : Rth_level_d k ω c X θ n A ρ) (nm : M.MemberSubset n m)
    (dst : Rth_level_d k ω b Y β n E' τ) (keep : Eu_preserve_d ω d L F J A ρ E')
    (img : Eu_image_d ω X Y d L F J j ρ ν)
    (lim : M.IsLimitOrdinal ρ) (wx : M.mem ω X) (rx : M.mem ρ X)
    (xy : Rd_entry_d x y j) (hi : Rth_table_d k ω c X θ n ρ x T)
    (miss : ¬ M.mem T X) (tab : Rth_table_d k ω b Y β n ν y E) : ¬ M.mem E Y := by
  intro ey
  have uq := act.quot
  have hw := uq.source.omega
  haveₛ⟨_,_,oa,lx,_⟩ := uq.order
  have xx := act.elementary.inject.1.input_mem_of_pairMember xy
  have ot := (uq.source.ready.1.nonempty_limit_l Z oa lx xx).1
  have map := act.bounded_l Z
  haveₛ⟨w,ww,cw⟩ := act.diagonal (map.omega_l k Z hw wx)
  haveₛ⟨q,qy,cq⟩ := act.diagonal xy
  haveₛ⟨p,_,pe⟩ := uq.collapse.onto _ ey
  haveₛ⟨r,a,ra,av,apart⟩ := uq.difference_l Z lev nm lim wx rx xx hi miss img pe
  haveₛ⟨s,W,sw,hit,truth⟩ := uq.query_l Z lev nm img keep av ra qy
  have low := ((dst.entry_l Z hw ob).mp hit).2.2.2
  have same : Rth_agree_d ω a E W := by
    refine rth_agree_l.mpr fun z hz => ?_
    exact ((low.restrict_l Z hw ob (img.ordinal.transitive a av) tab).trans (and_iff_left hz)).symm
  let ps : Fin 4 → M.Domain := fun i => [w,r,p,s].get i
  let v : Fin 4 → M.Domain := fun i => [ω,a,E,W].get i
  have vals : ∀ i, Rd_entry_d (ps i) (v i) J := by rowₛ
  have read := uq.read_l Z vals
    (set! (ω a t Q) ⟪⌜rth_agree_m⌝ₚ(ω,a,t,Q)⟫) (rth_agree_delta_l ..) (by closedₛ)
    (Φ := fun v => Rth_agree_d (v 0) (v 1) (v 2) (v 3)) (fun _ => rth_agree_sat_l Z.1 ..)
  haveₛ⟨e,fe,⟨bad,good⟩,agree⟩ := Ew_big_d.compatible_l Z uq.measures hw
    (apart.and_l Z uq.measures hw (eu_hit_l.mp truth)) (read.mp same)
  have value {r a} (ra : Rd_entry_d r a J) :=
    ((uq.raw.node r).mp (uq.collapse.function.bound_l ra).1).value_l k fe
  haveₛ⟨i,_,ri,_⟩ := value ra
  haveₛ⟨t,_,pt,_⟩ := value pe
  haveₛ⟨V,_,sv,_⟩ := value sw
  haveₛ⟨ir,row⟩ := good _ _ _ ri (cq e fe) sv
  have small := ((lev.entry_l Z hw ot).mp row).2.2.2
  have diff := (small.diff_l Z hw ot (lim.1.mem ir) (lim.1.transitive _ ir) hi).mpr (bad _ _ ri pt)
  let u : Fin 4 → M.Domain := fun i' => [ω,i,t,V].get i'
  have ew := cw e fe
  exact diff.1 (agree u (by rowₛ))

end YesMetaZFC.SetTheory.LargeCardinal
