import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFixedRules

/-! # 有限自然数支持确定整条程序列
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X c R j P i x a A t h p u v w α B s W K l : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (hs : Spred_d I c X B R)
include Z hw oa lx hs

omit oa in
theoremₛ rz_numeral_l (jw : M.mem j ω) :
    Rz_form_d hs ω p (l := 1) (fun v => v 0 = j) := by
  haveₛ⟨_,xx⟩ := hs.1.2.1
  have eq : Rp_form_d hs (l := 3) (fun v => v 2 = v 0) :=
    rp_delta_l Z hs (ja_value_trans_l K lx) (set! (j _ x) ⟪x = j⟫)
      (.atom ..) (by closedₛ) (fun _ => Formula.satisfies_extensionalEq_iff_eq Z.1 ..)
  exact ⟨j,ja_nat_subset_l Z hw lx xx _ jw,⟨j,jw,ZF.exists_inclusionInjection Z I (fun _ h => h)⟩,
    hw.transitive k _ jw,_,eq,fun _ _ => Iff.rfl⟩

/-- 程序的整个自然数赋值列由有限支持唯一认回。 -/
theoremₛ Rp_key_d.sequence_l (key : Rp_key_d k ω ω a i s) :
    M.mem s X ∧ Rz_form_d hs ω p (l := 1) (fun v => v 0 = s) := by
  have tr := ja_value_trans_l K lx
  haveₛ⟨_,xx⟩ := hs.1.2.1
  haveₛ⟨W,P,wx,Px,fin,sub,name⟩ := key.support_l Z hw oa lx (hw.isLimitOrdinal k) (ja_nat_subset_l Z hw lx xx)
  have tag : Rp_form_d hs (l := 6) (fun v => Ra_ns_d k (v 0) (v 3) (v 2) (v 1) (v 5)) :=
    rp_delta_l Z hs tr (set! (W i a P _ s) ⟪⌜ra_ns_m⌝ₚ(W,P,a,i,s)⟫)
      (ra_ns_delta_l ..) (by closedₛ) (fun _ => ra_ns_sat_l k ..)
  have rules := rp_closed_l hs
  refine ⟨tr _ wx _ name.2.2.1,P,Px,fin,sub,_,rules.ex (rules.ex (rules.ex tag)),fun v _ => ?_⟩
  change v 0 = s ↔ ∃ a, M.mem a X ∧ ∃ i, M.mem i X ∧ ∃ W, M.mem W X ∧ Ra_ns_d k W P a i (v 0)
  refine ⟨fun eq => ⟨a,tr _ wx _ name.1,i,tr _ wx _ name.2.1,W,wx,eq.symm ▸ name⟩,?_⟩
  rintro ⟨_,_,_,_,_,_,h⟩
  exact (h.unique_l Z hw name).2.2

theoremₛ Rp_key_d.column_l (key : Rp_key_d k ω ω a i s) (jw : M.mem j ω) (tag : KPair_d M t j s) :
    Rz_form_d hs ω p (l := 1) (fun v => v 0 = t) := by
  haveₛ⟨_,xx⟩ := hs.1.2.1
  have nat := ja_nat_subset_l Z hw lx xx
  haveₛ⟨sx,name⟩ := key.sequence_l Z hw oa lx hs (p := p)
  have rules := rz_closed_l Z hw oa lx hs p
  have pair : Rz_form_d hs ω p (l := 3) (fun v => KPair_d M (v 2) (v 1) (v 0)) :=
    rz_delta_l Z hw hs (ja_value_trans_l K lx) nat (set! (s j t) ⟪⌜kpair0_m⌝ₚ(t,j,s)⟫)
      (kpair0_delta_l ..) (by closedₛ) (fun _ => kpair0_sat_l Z.1 ..)
  have eq := rules.conj (rules.rename (rz_numeral_l Z hw lx hs jw) (fun _ => (1 : Fin 3)))
    (rules.rename name (fun _ => (0 : Fin 3)))
  refine rules.congr (rules.ex (rules.ex (rules.conj eq pair))) fun v _ => ?_
  change (∃ u, M.mem u X ∧ ∃ w, M.mem w X ∧ (u = j ∧ w = s) ∧ KPair_d M (v 0) u w) ↔ v 0 = t
  refine ⟨?_,fun h => ⟨j,nat _ jw,s,sx,⟨rfl,rfl⟩,h.symm ▸ tag⟩⟩
  rintro ⟨_,_,_,_,⟨rfl,rfl⟩,pair'⟩
  exact I.unique pair' tag

end YesMetaZFC.SetTheory.InnerModel
