import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateAllGrades
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateRelationClub

/-! # 有界关系谓词的首个新子集给出短 club

固定缺失子集，在可解释它且满足凝聚选择的层中取最小高度。
若第一投射未下降，就在等高层加入真值，直到得到严格的第一投射。
按此投射取名字图，或给出更低的候选，或在旧高度得到短 club。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω c X θ A B D F G H P Q R S T U V W : M.Domain}
variable {a b p q r s t u v w x y z i j m n α β γ δ η κ ξ ρ σ τ ν : M.Domain}
variable {C E L N d f g : M.Domain}
variable {e e' x' y' f' g' u' v' p' q' t' r' : M.Domain}
variable {Y O W' L' b' a' : M.Domain}
variable {A' B' C' D' N' T' X' Z₀ J : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

theoremₛ Ra_first_power_d.club_l (hw : M.IsOmega ω) (lim : M.IsLimitOrdinal ν)
    (lu : Ja_value_d A ν U) (ht : Ra_height_d ν U) (kn : M.mem κ ν)
    (num : Ra_local_size_d κ ν U) (first : Ra_first_power_d A ν U κ α X T)
    (inn : M.mem i ν) (rel : M.IsSetRelationOn I A i) :
    ∃ C, Ra_approach_d k κ ν U C := by
  apply Classical.byContradiction
  intro no
  have oa := first.ordinal
  have lx := first.level
  have ux := ja_value_mono_l K first.above lu lx
  have cu := ja_value_closed_l K lim.1 lu
  have ku := ((ht κ).mp kn).1
  have au := cu.relation_l k ((ht i).mp inn).1 rel
  obtain_dep ⟨q,qu,tag⟩ := cu.1.pair_l k ku au
  obtain_dep ⟨N,nu,tn,qn⟩ := ja_transitive_enclosure_l Z lu qu
  obtain ⟨kn',an⟩ := tag.mem_l M tn qn
  have nx := ja_value_trans_l K lx _ (ux _ nu)
  obtain_dep ⟨W,wt,wk,out⟩ := first.fresh
  have wu : ¬ M.mem W U := fun h => out (ux _ h)
  obtain_dep ⟨c₀,R₀,σ,p,src,hp,sx,ns⟩ :=
    (first.relation_l Z hw lim lu ht kn num ((ht i).mp inn).1 rel).resolve_left no
  obtain_dep ⟨τ,mul,_⟩ := ZF.ordinalMultiplication_existsUnique Z I ω oa
  have hx := ja_height_l Z hw oa mul lx
  have nt := (hx ν).mpr ⟨sx _ ns,lim.1⟩
  have defW := ra_def_of_step_l Z hw oa lx first.step src wt wk (ja_value_trans_l K lx _ (ux _ ku))
  have initial : Rwc_bad_d k ω A X N κ W ν α :=
    ⟨X,τ,A,c₀,R₀,⟨oa,lx,hx,nt,fun _ _ _ h _ => h⟩,
      ⟨src,ja_value_closed_l K oa lx,defW,κ,ux _ ku,rw_cond_base_l Z hw oa lx src tn nx an κ⟩,.inr rfl⟩
  obtain_dep ⟨a,_,step⟩ := KP.ordinal_successor_l k oa
  obtainₛ F,read := ⟪b ∈ a | Rwc_bad_d(ω,A,X,N,κ,W,ν,b)⟫
  obtain_dep ⟨β,bf,min⟩ := KP.mem_minimal_exists_d k ⟨α,(read _).mpr ⟨step.predecessor_mem,initial⟩⟩
  obtain_dep ⟨ba',Y,θ,B,c,R,stage,model,form⟩ := (read β).mp bf
  have ba : M.MemberSubset β α := ((step _).mp ba').elim (oa.transitive β)
    (fun eq x h => (eq x).mp h)
  have ob := stage.1
  have ly := stage.2.1
  have height := stage.2.2.1
  have vn := stage.2.2.2.1
  have ot := (height.nonempty_limit_l Z ob ly ((height _).mp vn).1).1
  have kt := ot.transitive ν vn _ kn
  have wy : ¬ M.mem W Y := fun h => out (ja_value_mono_l K ba ly lx _ h)
  have smaller : ∃ E e S σ, Rwc_model_d k ω X N κ W Y E e S ∧ Ra_pr1_d k ω e Y σ ∧ M.mem σ θ := by
    by_cases lb : M.IsLimitOrdinal β
    · exact model.reduce_l Z hw oa lx lb ly height kt wy
    have eq := form.resolve_left lb
    subst B
    obtain_dep ⟨σ,pr,sub⟩ := ra_pr1_exists_l Z hw model.1 (ja_value_trans_l K ly)
    rcases KP.ordinal_trichotomy_l k pr.1 ot with eq | lt | gt
    · subst σ
      have wt := KP.ordinal_mem_transitive_of_subset_l k (hw.isOrdinal k) lim.1
        (ra_limit_omega_l Z hw lim) ot.transitive vn
      exact (lb (pr.top_limit_l Z hw ob ly model.1 wt height)).elim
    · exact ⟨A,c,R,σ,model,pr,lt⟩
    · exact (KP.mem_irrefl_d k θ ((height θ).mpr ⟨sub _ gt,ot⟩)).elim
  obtain_dep ⟨E,e,S,σ,good,pr,lt⟩ := smaller
  obtain_dep ⟨γ,gb,bad⟩ := (good.descend_l Z hw lim lu ht kn num first.toRa_power_cut_d
    wu tn nu kn' an inn rel ba stage pr lt).resolve_left no
  exact min γ ((read γ).mpr ⟨(step γ).mpr (.inl (ba γ gb)),bad⟩) gb

end YesMetaZFC.SetTheory.InnerModel
