import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFixedIncrease
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFixedValue

/-! # 固定参数查询的单值项
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X c R S P i y A V n z h D q p u v w α χ B N : M.Domain}
variable {ρ κ θ K l : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (hs : Spred_d I c X B R) (px : M.mem p X)
include Z hw oa lx hs px

/-- 一条固定参数的高一级查询若在支持 P 上唯一指定 y，
便给出只用这个参数的单值项。查询的自然数和 P 由同一个有限序数集携带。 -/
theoremₛ Rz_gate_d.term_l (θ n : M.Domain) (low : M.MemberSubset ρ X)
    (lim : M.IsLimitOrdinal κ) (sub : M.MemberSubset κ X)
    (Px : M.mem P X) (fin : Finite_d I ω P) (bound : M.MemberSubset P κ)
    {Φ : M.Domain → M.Domain → Prop}
    (test : Rz_gate_d hs ω p D ρ (n := 2) (fun v => Φ (v 0) (v 1)))
    (one : ∀ z, M.mem z X → (Φ P z ↔ z = y)) : Rp_term_d ω κ hs (.step θ n D ρ) p y := by
  have tr := ja_value_trans_l K lx
  have cl := (ja_value_closed_l K oa lx).1
  have nat := ja_nat_subset_l Z hw lx px
  haveₛ⟨φ,⟨N,nx,fn,wn,χ,form,read⟩,ask⟩ := test
  haveₛ⟨V,S,vx,sx,fs,sk,pack⟩ := ja_np_exists_l Z hw oa lx lim nat sub nx Px fn fin
    (fun _ h => hw.subset_limitOrdinal k lim _ (wn _ h)) bound
  let Ψ := fun z S u => ∃ V, M.mem V X ∧ ∃ N, M.mem N X ∧ ∃ P, M.mem P X ∧
    ∃ q, M.mem q X ∧ ∃ w, M.mem w X ∧
      (Ra_np_d V N P S ∧ KPair_d M u q w) ∧ χ (fun i => [N,q,w,P,z].get i)
  have rules := rp_closed_l hs
  have tag : Rp_form_d hs (l := 8) (fun v => Ra_np_d (v 4) (v 3) (v 2) (v 6) ∧
      KPair_d M (v 7) (v 1) (v 0)) :=
    rp_delta_l Z hs tr (set! (w q P N V _ S u) ⟪⌜ra_np_m⌝ₚ(V,N,P,S) ∧ ⌜kpair0_m⌝ₚ(u,q,w)⟫)
      (.conj (ra_np_delta_l ..) (kpair0_delta_l ..)) (by closedₛ)
      (fun _ => (Formula.satisfies_conj_iff ..).trans (and_congr (ra_np_sat_l k ..) (kpair0_sat_l Z.1 ..)))
  let arg : Fin 5 → Fin 8 := fun i => [3,1,0,2,5].get i
  have check := rules.conj tag (rules.rename form arg)
  refine ⟨S,sx,fs,sk,Ψ,?_,fun z zx => ?_⟩
  · refine rules.congr (rules.ex (rules.ex (rules.ex (rules.ex (rules.ex check))))) fun _ _ => ?_
    refine exists_congr fun _ => and_congr_right fun _ => exists_congr fun _ => and_congr_right fun _ =>
      exists_congr fun _ => and_congr_right fun _ => exists_congr fun _ => and_congr_right fun _ =>
      exists_congr fun _ => and_congr_right fun _ => and_congr Iff.rfl (iff_of_eq (congrArg χ ?_))
    rowₛ
  let v : Fin 2 → M.Domain := fun i => [P,z].get i
  have inside : ∀ i, M.mem (v i) X := by rowₛ
  have law w (wx : M.mem w X) : φ (Fin.cases w v) ↔ χ (fun i => [N,p,w,P,z].get i) := by
    refine (read _ (Fin.cases wx inside)).trans (iff_of_eq (congrArg χ ?_))
    rowₛ
  refine Iff.trans ?_ ((ask v inside).symm.trans (one z zx))
  constructor
  · rintro ⟨u,_,⟨w,input,pw⟩,_,_,_,_,_,_,_,_,_,wx,⟨pair,qw⟩,hit⟩
    obtain ⟨rfl,rfl⟩ := pack.unique_l Z hw pair
    obtain ⟨rfl,rfl⟩ := I.injective pw qw
    exact ⟨w,input,(law w wx).mpr hit⟩
  rintro ⟨w,input,hit⟩
  have wx := input.mem_l Z cl low
  haveₛ⟨u,ux,pw⟩ := cl.pair_l k px wx
  exact ⟨u,ux,⟨w,input,pw⟩,V,vx,N,nx,P,Px,p,px,w,wx,⟨pack,pw⟩,(law w wx).mp hit⟩

end YesMetaZFC.SetTheory.InnerModel
