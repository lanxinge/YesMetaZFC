import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFirstTheory
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaProjectum
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateNameBound

/-! # 首次坍缩处的第一投射

在真实的 Σ₁ 分离投射 σ 上分情况。若 σ<ν，用层内最早见证；
若 σ=ν，用 κ 理论上的原子图。两种证明都只使用该层上实际的存在式。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω c X θ A B D F G H P Q R S T U V W : M.Domain}
variable {a b p q r s t u v w x y z i j m n α β γ δ η κ ξ ρ σ τ ν : M.Domain}
variable {C E L N d f g h l : M.Domain}
variable {e e' x' y' f' g' u' v' p' q' t' r' : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

variable (l : M.Models KP) in
set_predicate Rnm_bounded_d / rnm_bounded_m (X B p U ν) in M using l,l.1 :=
  ⟪∀ D ∈ U, ∃ b ∈ ν, ∀ y ∈ ν, ∀ w ∈ D, Rnm_name_d(X,B,p,w,y) → y ∈ b⟫

variable (l : M.Models KP) in
set_predicate Rnm_small_d / rnm_small_m (ω c X p U ν) in M using l,(kp_pair_l l),l.1 :=
  ⟪∀ D ∈ U, ∃ b ∈ ν, ∀ y ∈ ν, ∀ a n F r i m s, Ss1_formula_d(ω,a,n,F,r) →
    i ∈ ω → m ∈ ω → Formula.satisfies_isFunctionFromTo_iff(s,m,D) →
    (∀ z ∈ X, Ssk_wit_d(ω,c,X,p,a,i,s,z) ↔ Formula.satisfies_extensionalEq_iff_eq(z,y)) → y ∈ b⟫

variable (hw : M.IsOmega ω) (lim : M.IsLimitOrdinal ν) (lu : Ja_value_d A ν U)
    (ht : Ra_height_d ν U) (kn : M.mem κ ν) (num : Ra_local_size_d κ ν U)
    (cut : Ra_power_cut_d A ν U κ α X) (hs : Spred_d I c X B R) (cl : Ra_closed_d B X)
include hw lim lu ht kn num cut hs cl

omit lim lu ht cut in
/-- 只用实际投射的不可压缩性，排除开区间 (κ,ν)。 -/
theoremₛ Ra_pr1_d.gap_l (on : M.IsOrdinal ν) (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (ux : M.MemberSubset U X) (proj : Ra_pr1_d k ω c X σ) :
    M.MemberSubset σ κ ∨ M.MemberSubset ν σ := by
  rcases KP.ordinal_trichotomy_l k proj.1 (on.mem kn) with eq | lt | gt
  · exact .inl (eq ▸ fun _ h => h)
  · exact .inl ((on.mem kn).transitive σ lt)
  rcases KP.ordinal_trichotomy_l k on proj.1 with eq | lt | sn
  · exact .inr (eq ▸ fun _ h => h)
  · exact .inr (proj.1.transitive ν lt)
  obtain_dep ⟨f,fu,fn⟩ := num σ sn
  exact (proj.no_small_injection_l Z hw oa lx hs cl gt (ux _ fu)
    ((co_inj0_iff_l k).mp fn)).elim

theoremₛ Ra_power_cut_d.sigma_l (ot : M.IsOrdinal θ) (kt : M.mem κ θ)
    (drop : Rth_drop_d k ω c X θ κ n D ρ)
    (defW : Ra_def_subset_d I ω c X κ W) (miss : ¬ M.mem W U) :
    ∃ σ, Ra_pr1_d k ω c X σ ∧ M.MemberSubset σ X ∧
      (Num_d 0 n ↔ M.MemberSubset σ κ) ∧ (M.MemberSubset σ κ ∨ M.MemberSubset ν σ) ∧
      ((∃ C, Ra_approach_d k κ ν U C) ∨ ∀ p, M.mem p X →
        Rnm_bounded_d k X B p U ν ∧ Rnm_small_d k ω c X p U ν ∧
        (Ra_r1_gen_d k ω c X σ p → M.mem ν σ)) := by
  have ux := ja_value_mono_l K cut.above lu cut.level
  have tr := ja_value_trans_l K cut.level
  obtain_dep ⟨σ,pr,sub⟩ := ra_pr1_exists_l Z hw hs tr
  have zero := drop.zero_iff_l Z hw cut.ordinal cut.level hs cl lim lu ht kn num ux kt pr ot
  refine ⟨σ,pr,sub,zero,pr.gap_l Z hw kn num hs cl lim.1 cut.ordinal cut.level ux,?_⟩
  by_cases yes : ∃ C, Ra_approach_d k κ ν U C
  · exact .inl yes
  refine .inr fun p px => ?_
  have small : Rnm_small_d k ω c X p U ν :=
    fun _ du => (cut.sigma_bound_l Z hw lim lu ht kn num hs cl px du).resolve_left yes
  refine ⟨fun _ du => (cut.names_bound_l Z hw lim lu ht kn num hs cl px du).resolve_left yes,small,?_⟩
  intro gen
  rcases KP.ordinal_trichotomy_l k lim.1 pr.1 with eq | lt | sn
  · obtain_dep ⟨G,base⟩ := rth_base_l Z ω c X θ
    have full := pr.full_l Z hw cut.ordinal cut.level hs cl lim lu ht kn num ux kn kt base (eq ▸ kn)
    exact (yes (Ra_r1_gen_d.club_l Z hw lim lu ht kn num ux cut.old hs cut.ordinal cut.level cl
      base full ((ht κ).mp kn).1 defW miss px (eq.symm ▸ gen))).elim
  · exact lt
  obtain_dep ⟨b,bn,bound⟩ := small σ ((ht σ).mp sn).1
  obtain_dep ⟨a,m,F,r,i,j,s,ha,iw,jw,fn,uniq⟩ := gen b (ux b ((ht b).mp bn).1)
  exact (KP.mem_irrefl_d k b (bound b bn a m F r i j s ha iw jw fn uniq)).elim

end YesMetaZFC.SetTheory.InnerModel
