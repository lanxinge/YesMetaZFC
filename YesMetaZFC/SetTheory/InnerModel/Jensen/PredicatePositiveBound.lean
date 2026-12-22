import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateNamedProjection
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateIndexedWitness

/-! # 纯理论正次数的有界单值输出

允许所有合法内部程序码和小于固定旧序数的有限实参。只对 ν 以下的解要求唯一。
一旦整表的真值能在较低层写为可截取关系的投影，所有这些解就有共同严格上界，
或者已经得到短 club。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω c X θ A B D F G H P Q R S T U V W : M.Domain}
variable {a b p q r s t u v w x y z i j m n α β γ δ η κ ξ ρ σ τ ν : M.Domain}
variable {C E L N d f g h l : M.Domain}
variable {e e' x' y' f' g' u' v' p' q' t' r' : M.Domain}
variable {Y O W' L' b' a' : M.Domain}

variable (l : M.Models KP) in
set_predicate Rth_solve_d / rth_solve_m (ω c X D ρ p a i s y) in M using l,l.1,(kp_pair_l l) :=
  ⟪∃ b ∈ ρ, ∃ q ∈ X, ∃ T ∈ X, Rth_at_d(D,b,q,T) ∧
    ∃ u, Se_quad_d(u,p,b,q,T) ∧ Ssk_wit_d(ω,c,X,u,a,i,s,y)⟫

variable (l : M.Models KP) in
set_predicate Rth_bounded_d / rth_bounded_m (ω c X D ρ p ν) in M using l,l.1,(kp_pair_l l) :=
  ⟪∀ d ∈ ν, ∃ b ∈ ν, ∀ y ∈ ν, ∀ a n F r i m s, Ss1_formula_d(ω,a,n,F,r) →
    i ∈ ω → m ∈ ω → Formula.satisfies_isFunctionFromTo_iff(s,m,d) →
    (∀ z ∈ ν, Rth_solve_d(ω,c,X,D,ρ,p,a,i,s,z) ↔ Formula.satisfies_extensionalEq_iff_eq(z,y)) → y ∈ b⟫

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

variable (hw : M.IsOmega ω)
include hw

theoremₛ Rth_positive_d.section_l (tab : Rth_positive_d k ω c X D ρ ν p Q)
    (key : KPair_d M t j s) (mw : M.mem m ω) (fn : M.IsSetFunctionFromTo I s m ν)
    (iw : M.mem i ω) (idx : Oc_pair_d I z i j) (code : Sc_num_d I ω a z)
    (ha : Ss1_formula_d I ω a n F r) :
    Rd_entry_d x t Q ↔ M.mem x ν ∧ Rth_solve_d k ω c X D ρ p a i s x := by
  constructor
  · rintro ⟨w,tag,hit⟩
    obtain_dep ⟨b,br,q,qx,T,tx,line,u,pack,row⟩ := (tab w).mp hit
    obtain_dep ⟨E,mc⟩ := ra_mc_exists_l Z (c := c) (C := X) (ρ := ν) (p := u) hw
    have ok := (mc.section_l Z hw key mw fn iw idx code ha).mp ⟨w,tag,(mc w).mpr row⟩
    exact ⟨ok.1,b,br,q,qx,T,tx,line,u,se_quad_l.mpr pack,ok.2⟩
  · rintro ⟨xn,b,br,q,qx,T,tx,line,u,pack,yes⟩
    obtain_dep ⟨E,mc⟩ := ra_mc_exists_l Z (c := c) (C := X) (ρ := ν) (p := u) hw
    obtain_dep ⟨w,tag,we⟩ := (mc.section_l Z hw key mw fn iw idx code ha).mpr ⟨xn,yes⟩
    exact ⟨w,tag,(tab w).mpr ⟨b,br,q,qx,T,tx,line,u,se_quad_l.mp pack,(mc w).mp we⟩⟩

theoremₛ Rth_positive_d.bound_l (lim : M.IsLimitOrdinal ν) (lu : Ja_value_d A ν U)
    (ht : Ra_height_d ν U) (kn : M.mem κ ν) (num : Ra_local_size_d κ ν U)
    (cut : Ra_power_cut_d A ν U κ β Y) (lb : M.IsLimitOrdinal β)
    (tab : Rth_positive_d k ω c X D ρ ν p Q)
    (cl : Ra_closed_d H Y)
    (read : ∀ z, M.mem z Y → (M.mem z Q ↔ ∃ v, M.mem v Y ∧ Rd_entry_d z v H)) :
    (∃ C, Ra_approach_d k κ ν U C) ∨ Rth_bounded_d k ω c X D ρ p ν := by
  by_cases yes : ∃ C, Ra_approach_d k κ ν U C
  · exact .inl yes
  refine .inr fun d dn => ?_
  obtain_dep ⟨δ,δn,V,lv,dv⟩ := (ja_limit_l K lim lu d).mp ((ht d).mp dn).1
  have vu := ja_value_mem_l K δn lv lu
  have cv := (ja_value_closed_l K (lim.1.mem δn) lv).1
  have wv := ja_nat_subset_l Z hw lv dv
  obtain_dep ⟨b,bn,bound⟩ := (cut.column_bound_l Z hw lim lu ht kn num lb cl read vu).resolve_left yes
  refine ⟨b,bn,?_⟩
  intro y yn a n F r i m s ha iw mw fn uniq
  obtain_dep ⟨z,code⟩ := sc_num_exists_l I Z hw ha.1
  have zw := sc_num_natural_l I Z hw code
  obtain_dep ⟨j,idx⟩ := oc_pair_exists_l I Z (hw.members_areOrdinals k _ zw) (hw.members_areOrdinals k _ iw)
  have jw := oc_pair_natural_l I Z hw zw iw idx
  have sv := rd_finite_seq_mem_l Z hw cv dv mw (fn.mono_target_l I (ja_value_trans_l K lv _ dv))
  obtain_dep ⟨t,tv,key⟩ := cv.pair_l k (wv _ jw) sv
  have line x := tab.section_l Z (x := x) hw key mw (fn.mono_target_l I (lim.1.transitive _ dn)) iw idx code ha
  refine bound t tv y yn ((line y).mpr ⟨yn,(uniq y yn).mpr rfl⟩) ?_
  intro x _ h
  have ⟨xn,hit⟩ := (line x).mp h
  exact (uniq x xn).mp hit

end YesMetaZFC.SetTheory.InnerModel
