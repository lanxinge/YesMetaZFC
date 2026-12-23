import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFixedQuestions
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFixedBound
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateUniformLanguage
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFixedRules

/-! # 固定参数语言在高一行中的可读性
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X c R P i y A n z t h D q p v w α η B T ρ : M.Domain}
variable {θ K l : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (hs : Spred_d I c X B R) (cl : Ra_closed_d B X) (px : M.mem p X)
include Z hw oa lx hs cl px
variable {g : Ru_kind M} (prior : Rk_prev_d k ω c X θ D g)
include prior

/-- 带固定参数的低级二元问题在高一行内只查 ω 上的一张表。
把两个实参放在同一默认值内，读取程序列的任意一项。 -/
theoremₛ Rk_prev_d.fixed_raise_l (wr : M.mem ω ρ) (wx : M.mem ω X)
    (all : Rth_full_d X D ω) {Φ : M.Domain → M.Domain → Prop}
    (test : Rz_def_d hs ω p g (n := 2) (fun v => Φ (v 0) (v 1))) :
    Rz_gate_d hs ω p D ρ (n := 2) (fun v => Φ (v 0) (v 1)) := by
  have tr := ja_value_trans_l K lx
  have nat := tr _ wx
  have low := prior.ready.fixed_pure_l Z hw oa lx hs cl p
  have pair : Rp_form_d hs (l := 4) (fun v => KPair_d M (v 3) (v 1) (v 0)) :=
    rp_delta_l Z hs tr (set! (z P _ y) ⟪⌜kpair0_m⌝ₚ(y,P,z)⟫) (kpair0_delta_l ..)
      (by closedₛ) (fun _ => kpair0_sat_l Z.1 ..)
  let rel := fun (_ : M.Domain) y => ∃ P, M.mem P X ∧ ∃ z, M.mem z X ∧ KPair_d M y P z ∧ Φ P z
  have query : Rz_def_d hs ω p g (n := 2) (fun v => rel (v 0) (v 1)) :=
    low.ex (low.ex (low.conj (low.lift pair) (low.rename test (fun i => ([1,0] : List (Fin 4)).get i))))
  haveₛ⟨t,tx,name,read⟩ := prior.fixed_query_l Z hw oa lx hs cl px (Φ := rel) query
  have rules := rz_closed_l Z hw oa lx hs p
  have guard' : Rz_form_d hs ω p (l := 9) (fun v =>
      KPair_d M (v 5) (v 7) (v 8) ∧ KPair_d M (v 4) (v 1) (v 5) ∧
      Rd_triple_d (v 6) (v 0) (v 4) (v 3) ∧ ∃ i, M.mem i (v 0) ∧ Rd_entry_d i (v 2) (v 3)) := by
    refine rz_delta_l Z hw hs tr nat (set! (ω p t T q y w P z)
      ⟪⌜kpair0_m⌝ₚ(y,P,z) ∧ ⌜kpair0_m⌝ₚ(q,p,y) ∧ ⌜rd_triple0_m⌝ₚ(w,ω,q,T) ∧
        ∃ i ∈ ω, ⌜rd_entry0_m⌝ₚ(i,t,T)⟫)
      (.conj (kpair0_delta_l ..) (.conj (kpair0_delta_l ..) (.conj (rd_triple0_delta_l ..)
        (.existsMem _ (rd_entry0_delta_l ..))))) (by closedₛ) ?_
    intro η
    simp only [Formula.satisfies_conj_iff,Formula.satisfies_existsMem_iff,kpair0_sat_l Z.1,
      rd_triple0_sat_l Z.1,rd_entry0_sat_l Z.1]
    rfl
  have test' := rules.fix_l px (rz_self_l Z hw hs tr nat p)
    (rules.fix_l wx (rz_omega_l Z hw hs tr nat p) guard')
  have ask := rules.fix_l tx name test'
  refine ⟨_,ask.exists_l.exists_l.exists_l,fun v inside => ⟨?_,?_⟩⟩
  · intro yes
    haveₛ⟨y,yx,tag⟩ := cl.1.pair_l k (inside 0) (inside 1)
    haveₛ⟨q,qx,key⟩ := cl.1.pair_l k px yx
    haveₛ⟨T,tx',line⟩ := all q qx
    haveₛ⟨w,pack⟩ := pc_triple_exists_l k ω q T
    haveₛ⟨o,_,ow⟩ := hw.1.1
    have bit := (read yx key (fun _ h => h) nat line ow).mpr ⟨_,inside 0,_,inside 1,tag,yes⟩
    exact ⟨w,⟨ω,wr,q,qx,T,tx',line,pack⟩,y,yx,q,qx,T,tx',tag,key,pack,o,ow,bit⟩
  rintro ⟨w,⟨_,_,_,_,_,_,line,tag⟩,y,yx,q,_,T,_,pair,key,pack,i,iw,bit⟩
  obtain ⟨rfl,rfl,rfl⟩ := (show Rd_triple_d w ω q T from pack).unique_l tag
  haveₛ⟨_,_,_,_,other,yes⟩ := (read yx key (fun _ h => h) nat line iw).mp bit
  obtain ⟨rfl,rfl⟩ := I.injective (show KPair_d M y (v 0) (v 1) from pair) other
  exact yes

end YesMetaZFC.SetTheory.InnerModel
