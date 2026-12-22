import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateHullBound
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateCoreSoundness

/-! # 有界关系谓词与旧高度处的投射

谓词的两个坐标取自一个旧集合。把坐标域和第一投射同时放进传递种子，
实际作出第一核并用关系支撑上的健全性认回原层。于是若没有短 club，
第一投射至少是旧高度。在等号情形，任一旧域上的可定义子集已经在旧层中。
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

variable (hw : M.IsOmega ω) (lim : M.IsLimitOrdinal ν) (lu : Ja_value_d A ν U)
    (ht : Ra_height_d ν U) (kn : M.mem κ ν) (num : Ra_local_size_d κ ν U)
    (cut : Ra_power_cut_d A ν U κ α X)
include hw lim lu ht kn num cut

theoremₛ Ra_power_cut_d.relation_l (du : M.mem D U) (rel : M.IsSetRelationOn I A D) :
    ∃ c R σ p, Spred_d I c X A R ∧ Ra_p1_d k ω c X σ p ∧ M.MemberSubset σ X ∧
      ((∃ C, Ra_approach_d k κ ν U C) ∨
        (M.MemberSubset ν σ ∧ (ν = σ →
          ∀ E, M.mem E U → ∀ W, Ra_def_subset_d I ω c X E W → M.mem W U))) := by
  have oa := cut.ordinal
  have lx := cut.level
  have ax := ja_value_closed_l K oa lx
  have tr := ja_value_trans_l K lx
  have tu := ja_value_trans_l K lu
  have ux := ja_value_mono_l K cut.above lu lx
  have cu := ja_value_closed_l K lim.1 lu
  obtain_dep ⟨c,R,hs⟩ := spred_exists_l I Z ⟨D,ux _ du⟩ (tr A (ux _ (cu.relation_l k du rel)))
  obtain_dep ⟨σ,p,hp,sx⟩ := ja_p1_exists_l Z hw oa lx hs (fun _ _ => Iff.rfl)
  refine ⟨c,R,σ,p,hs,hp,sx,?_⟩
  by_cases yes : ∃ C, Ra_approach_d k κ ν U C
  · exact .inl yes
  have px : M.mem p X := hp.2.1.2.2.elim (fun _ h => h.2.1)
  have generate {V} (tv : M.TransitiveSet V) (vx : M.MemberSubset V X)
      (dv : M.MemberSubset D V) (sv : M.MemberSubset σ V) :
      ∃ T γ L, (∀ x, M.mem x T ↔ M.mem x V ∨ x = p) ∧ M.IsOrdinal γ ∧
        Ra_order_value_d A γ X L ∧ Ra_sw_hull_d k ω A X L T X := by
    have rv : M.IsSetRelationOn I A V := ⟨rel.1,fun x y e =>
      ⟨dv x (rel.2 x y e).1,dv y (rel.2 x y e).2⟩⟩
    obtain_dep ⟨H,C,P,j,b,core⟩ := ra_c1_exists_l Z hw oa lx hs tv vx px
    have eq := (core.rel_sound_l Z hw oa lx hs tv rv sv hp).2.2.2.1
    exact eq ▸ core.hull
  have low : M.MemberSubset ν σ := by
    rcases KP.ordinal_trichotomy_l k lim.1 hp.1.1 with eq | lt | sn
    · exact eq ▸ fun _ h => h
    · exact hp.1.1.transitive _ lt
    have su := ((ht σ).mp sn).1
    obtain_dep ⟨q,qu,pair⟩ := cu.1.pair_l k du su
    obtain_dep ⟨V,vu,tv,qv⟩ := ja_transitive_enclosure_l Z lu qu
    obtain ⟨dv,sv⟩ := pair.mem_l M tv qv
    obtain_dep ⟨T,γ,L,seed,og,ord,hull⟩ :=
      generate tv (fun z h => ux _ (tu _ vu z h)) (tv _ dv) (tv _ sv)
    have small : Rnm_small_d k ω c X p U ν :=
      fun _ eu => (cut.sigma_bound_l Z hw lim lu ht kn num hs ax px eu).resolve_left yes
    obtain_dep ⟨b,bn,bound⟩ :=
      hull.bounded_l Z hw oa lx hs (fun _ _ => Iff.rfl) og ord seed lim lu ux vu small
    exact (KP.mem_irrefl_d k b (bound b bn (ux _ ((ht b).mp bn).1))).elim
  refine .inr ⟨low,?_⟩
  intro eq E eu W defW
  obtain_dep ⟨T,γ,L,seed,og,ord,hull⟩ :=
    generate tu ux (tu _ du) (fun x h => ((ht x).mp (eq.symm ▸ h)).1)
  have names y (yx : M.mem y X) :=
    hull.names_l Z hw oa lx hs (fun _ _ => Iff.rfl) og ord seed cu.1
      (fun _ h => h) (ja_nat_subset_l Z hw lu du) ux yx
  obtain_dep ⟨G,base⟩ := rth_base_l Z ω c X ν
  have full := hp.1.full_l Z hw oa lx hs ax lim lu ht kn num ux kn kn base (low _ kn)
  exact Classical.byContradiction fun out => yes
    (base.names_club_l Z hw lim lu ht kn num ux cut.old tr ax.1 hs full eu defW out px names)

omit cut in
/-- 第一次加入新 κ 子集时，等号也被排除。 -/
theoremₛ Ra_first_power_d.relation_l (first : Ra_first_power_d A ν U κ α X W)
    (du : M.mem D U) (rel : M.IsSetRelationOn I A D) :
    (∃ C, Ra_approach_d k κ ν U C) ∨ ∃ c R σ p, Spred_d I c X A R ∧ Ra_p1_d k ω c X σ p ∧
      M.MemberSubset σ X ∧ M.mem ν σ := by
  obtain_dep ⟨c,R,σ,p,hs,hp,sx,alt⟩ := first.toRa_power_cut_d.relation_l Z hw lim lu ht kn num du rel
  rcases alt with club | ⟨low,closed⟩
  · exact .inl club
  refine .inr ⟨c,R,σ,p,hs,hp,sx,?_⟩
  rcases KP.ordinal_trichotomy_l k lim.1 hp.1.1 with eq | lt | gt
  · obtain_dep ⟨E,ew,ek,out⟩ := first.fresh
    have ux := ja_value_mono_l K first.above lu first.level
    have ku := ((ht κ).mp kn).1
    have kx := ux κ ku
    have defE := ra_def_of_step_l Z hw first.ordinal first.level first.step hs
      ew ek (ja_value_trans_l K first.level _ kx)
    exact (out (ux _ (closed eq κ ku E defE))).elim
  · exact lt
  · exact (KP.mem_irrefl_d k σ (low _ gt)).elim

end YesMetaZFC.SetTheory.InnerModel
