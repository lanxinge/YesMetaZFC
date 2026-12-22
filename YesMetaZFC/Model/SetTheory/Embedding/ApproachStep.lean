import YesMetaZFC.Model.SetTheory.Embedding.ApproachBound
import YesMetaZFC.SetTheory.HereditaryFunction

/-! # 内部可逼近链的后继轮

这一轮把此前的整条链、每个旧阶段和前缀并作为对象加入种子。
同时逐点加入前缀并与先前坍塌的序数界，再作有限元闭包。
-/

namespace YesMetaZFC.SetTheory
open Definitional.Project Internal InnerModel
universe u
variable {M : Structure.{u}} {ω μ θ X A B T D K R i P H L F : M.Domain}
variable {N U W E S G C' χ κ ν π σ η j α β γ a b c d e f g h p q r s x y z : M.Domain}
variable {A' B' C₀ D' H' N' R' P' S' T' U' V V' W' X' Y Y' Z' : M.Domain}
variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

variable (l : M.Models KP) in
set_predicate Lr_approach_step_d / lr_approach_step_m (ω μ W A T K R Y) in M using l,l.1,(kp_pair_l l) :=
  ⟪Y ⊆ W ∧ Fc_below_d(ω,μ,Y) ∧ A ⊆ Y ∧ Fc_closed_d(ω,T,K,Y) ∧
    R ∈ Y ∧ (∀ j B, rd_entry0_sat_l(j,B,R) → B ∈ Y) ∧
    ∃ P ∈ Y, (∀ x, x ∈ P ↔ Fc_seen_d(R,x)) ∧ P ⊆ Y ∧
      ∃ i, Formula.satisfies_isSequenceOfLength_iff(R,i) ∧
        ∃ a ∈ Y, a ⊆ Y ∧ Lr_above_d(μ,i,P,a)⟫

variable (hw : M.IsOmega ω) (wm : M.mem ω μ) (reg : M.IsRegularCardinal I μ)
    (mc : M.MemberSubset μ χ) (high : M.IsRegularCardinal I χ) (hh : H_d I χ W)
    (aw : M.MemberSubset A W) (small : Fc_below_d I ω μ A)
    (fn : M.IsSetFunctionFromTo I K D W) (tm : M.CardinalLessOrEqual I T ω)
include hw wm reg mc high hh aw small fn tm

theoremₛ lr_approach_step_l (im : M.mem i μ) (seq : M.IsSequenceOfLength I R i)
    (rows : ∀ ⦃j B⦄, Rd_entry_d j B R → M.MemberSubset B W ∧ Fc_below_d I ω μ B) :
    ∃ Y, Lr_approach_step_d k ω μ W A T K R Y := by
  have om := reg.isCardinal.1
  have lw := high.isLimitOrdinal
  have wc := mc _ wm
  have mw : M.MemberSubset μ W := fun x h => ZF.h_ordinal_l I Z lw hh (mc x h)
  have inside {Y} (sub : M.MemberSubset Y W) (bound : Fc_below_d I ω μ Y) : M.mem Y W := by
    obtain_dep ⟨a,am,_,size⟩ := bound
    exact ZFC.h_small_closed_l I C hw high wc hh sub (mc _ am) size
  obtain_dep ⟨L,P,ran,_,pw,sp,seen⟩ := ZFC.fc_small_prefix_l I C hw wm reg im seq rows
  have old j B (jb : Rd_entry_d j B R) := inside (rows jb).1 (rows jb).2
  have fr : M.IsSetFunctionFromTo I R i W := ⟨seq.2.1,seq.2.2,
    fun j h => ((seq.2.2 j).mp h).imp fun B jb => ⟨old j B jb,jb⟩⟩
  have rw' := ZFC.h_function_l C hw high wc hh (mw i im) fr
  have sw := ZF.range_size_l I Z (om.mem im)
    (ZF.exists_inclusionInjection Z I (source := i) (fun _ h => h)) fr ran
  have sl := fc_below_l I Z om wm im sw
  have lw' : M.MemberSubset L W := fun B h => ((ran B).mp h).elim fun j e => old j B e
  obtain_dep ⟨a,above⟩ := lr_above_l Z hw wm reg im sp
  have am := above.1
  have sa := fc_below_l I Z om wm am (ZF.exists_inclusionInjection Z I (source := a) (fun _ h => h))
  obtainₛ E,ea := ⟪A ∪ P⟫
  obtainₛ U,ul := ⟪E ∪ L⟫
  obtainₛ V,va := ⟪U ∪ a⟫
  obtainₛ X,xp := ⟪V ∪ {P}⟫
  obtainₛ B,br := ⟪X ∪ {R}⟫
  obtainₛ G,ga := ⟪B ∪ {a}⟫
  have se := small.union_l I Z hw om wm sp ea
  have su := se.union_l I Z hw om wm sl ul
  have sv := su.union_l I Z hw om wm sa va
  have sg := ((sv.insert_l I Z hw xp).insert_l I Z hw br).insert_l I Z hw ga
  have ew : M.MemberSubset E W := fun x h => ((ea x).mp h).elim (aw x) (pw x)
  have uw : M.MemberSubset U W := fun x h => ((ul x).mp h).elim (ew x) (lw' x)
  have vw : M.MemberSubset V W := fun x h =>
    ((va x).mp h).elim (uw x) (fun l => mw x (om.transitive a am x l))
  have xw : M.MemberSubset X W := fun x h => ((xp x).mp h).elim (vw x) (fun e => e.symm ▸ inside pw sp)
  have bw : M.MemberSubset B W := fun x h => ((br x).mp h).elim (xw x) (fun e => e.symm ▸ rw')
  have gw : M.MemberSubset G W := fun x h => ((ga x).mp h).elim (bw x) (fun e => e.symm ▸ mw _ am)
  obtain_dep ⟨Y,gy,yw,sy,cl⟩ := ZFC.fc_small_hull_l I C hw fn tm gw sg
  have by' : M.MemberSubset B Y := fun x h => gy x ((ga x).mpr (.inl h))
  have xy : M.MemberSubset X Y := fun x h => by' x ((br x).mpr (.inl h))
  have vy : M.MemberSubset V Y := fun x h => xy x ((xp x).mpr (.inl h))
  have uy : M.MemberSubset U Y := fun x h => vy x ((va x).mpr (.inl h))
  have ey : M.MemberSubset E Y := fun x h => uy x ((ul x).mpr (.inl h))
  exact ⟨Y,yw,sy,fun x h => ey x ((ea x).mpr (.inl h)),cl,by' _ ((br R).mpr (.inr rfl)),
    fun j B jb => uy B ((ul B).mpr (.inr ((ran B).mpr ⟨j,jb⟩))),
    P,xy _ ((xp P).mpr (.inr rfl)),seen,fun x h => ey x ((ea x).mpr (.inr h)),
    i,seq,a,gy _ ((ga a).mpr (.inr rfl)),fun x h => vy x ((va x).mpr (.inr h)),above⟩

end YesMetaZFC.SetTheory
