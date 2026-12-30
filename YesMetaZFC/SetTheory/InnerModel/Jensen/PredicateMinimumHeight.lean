import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateCounterexampleDescent
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateAllGrades
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateRelationClub

/-! # 首个新子集处的凝聚选择给出短 club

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
variable {A' B' C' D' N' T' X' c' R' Z₀ J : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

/-- 带有严格第一投射的最小层。 -/
structure Rwc_bottom_d (l : M.Models KP)
    (ω A α X B' c' N κ W ν β Y θ B c R g σ : M.Domain) : Prop where
  below : M.MemberSubset β α
  stage : Rwc_stage_d A X ν β Y θ
  model : Rwc_model_d l ω X N κ W Y B c R
  marker : Rwc_marker_d Y A B
  lift : Rwc_transfer_d l ω X X B' c' Y B c g
  projection : Ra_pr1_d l ω c Y σ
  strict : M.mem σ θ

/-- 旧高度以下的终止情形。 -/
structure Rwc_minimum_d (l : M.Models KP)
    (ω A α X B' c' N κ W ν β Y θ B c R g σ : M.Domain)
    : Prop extends Rwc_bottom_d l ω A α X B' c' N κ W ν β Y θ B c R g σ where
  low : M.mem σ ν

/-- 任意种子的下降在两种情形之一停止。第二种保留不能由投射层生成的实际结构。 -/
theoremₛ Rwc_model_d.bottom_l (hw : M.IsOmega ω) (lim : M.IsLimitOrdinal ν)
    (lu : Ja_value_d A ν U) (ht : Ra_height_d ν U) (kn : M.mem κ ν)
    (num : Ra_local_size_d κ ν U) (big : Ra_power_cut_d A ν U κ α X)
    (base : Rwc_model_d k ω X N κ W X B' c' R')
    (mark : Rwc_marker_d X A B') (out : ¬ M.mem W X)
    (support : Ra_acceptable_d k A α ∨ ∃ i, M.mem i ν ∧ M.IsSetRelationOn I A i)
    (no : ¬ ∃ C, Ra_approach_d k κ ν U C) :
    ∃ β Y θ B c R g σ, Rwc_bottom_d k ω A α X B' c' N κ W ν β Y θ B c R g σ ∧
      (M.mem σ ν ∨ ∃ γ V, Rwc_ungenerated_d k ω A N U ν β Y B σ γ V) := by
  have oa := big.ordinal
  have lx := big.level
  have ux := ja_value_mono_l K big.above lu lx
  have wu : ¬ M.mem W U := fun h => out (ux _ h)
  have lt : M.mem ν α := by
    rcases KP.ordinal_trichotomy_l k lim.1 oa with eq | h | h
    · subst α
      obtain rfl := ja_value_unique_l K lx lu
      exact (no (base.2.2.1.club_l Z hw lim lu ht kn num base.1 base.2.1 wu)).elim
    · exact h
    exact (KP.mem_irrefl_d k α (big.above _ h)).elim
  haveₛ⟨r,rx,part⟩ := ja_ordinal_part_l Z oa lx (ja_value_mem_l K lt lu lx)
  have nx : M.mem ν X := Z.1.eq_of_same_members r ν (fun x => (part x).trans (ht x).symm) ▸ rx
  haveₛ⟨τ,mul,_⟩ := ZF.ordinalMultiplication_existsUnique Z I ω oa
  haveₛ hx := ja_height_l via []
  haveₛ⟨f,identity⟩ := Rwc_extension_d.transfer_l Z
    (show Rwc_extension_d k ω X X B' c' B' c' from Rwc_extension_d.refl_l)
  have initial : Rwc_bad_d k ω A X B' c' N κ W ν α :=
    ⟨X,τ,B',c',R',f,⟨oa,lx,hx,(hx ν).mpr ⟨nx,lim.1⟩,fun _ _ _ h _ => h⟩,
      base,mark,identity⟩
  haveₛ⟨a,_,step⟩ := KP.ordinal_successor_l k oa
  obtainₛ F,read := ⟪b ∈ a | Rwc_bad_d(ω,A,X,B',c',N,κ,W,ν,b)⟫
  haveₛ⟨β,bf,min⟩ := KP.mem_minimal_exists_d k ⟨α,(read _).mpr ⟨step.predecessor_mem,initial⟩⟩
  haveₛ⟨ba',Y,θ,B,c,R,g,stage,model,form,lift⟩ := (read β).mp bf
  have ba : M.MemberSubset β α := ((step _).mp ba').elim (oa.transitive β)
    (fun eq x h => (eq x).mp h)
  have ob := stage.1
  have ly := stage.2.1
  have height := stage.2.2.1
  have vn := stage.2.2.2.1
  have ot := (height.nonempty_limit_l Z ob ly ((height _).mp vn).1).1
  have kt := ot.transitive ν vn _ kn
  have wy : ¬ M.mem W Y := fun h => out (ja_value_mono_l K ba ly lx _ h)
  have smaller : ∃ E e S σ, Rwc_model_d k ω X N κ W Y E e S ∧ Rwc_marker_d Y A E ∧
      Ra_pr1_d k ω e Y σ ∧ M.mem σ θ ∧ Rwc_extension_d k ω X Y B c E e := by
    by_cases lb : M.IsLimitOrdinal β
    · exact model.reduce_l Z hw oa lx lb ly height kt form wy
    haveₛ⟨σ,pr,sub⟩ := ra_pr1_exists_l Z hw model.1 (ja_value_trans_l K ly)
    rcases KP.ordinal_trichotomy_l k pr.1 ot with eq | lt | gt
    · subst σ
      have wt := KP.ordinal_mem_transitive_of_subset_l k (hw.isOrdinal k) lim.1
        (ra_limit_omega_l Z hw lim) ot.transitive vn
      have old := (rs_rules_l model.1).lift (form.form_l Z model.1 (ja_value_trans_l K ly) model.2.1)
      exact (lb (pr.limit_index_l Z hw ob ly model.1 model.2.1 old wt ob ly height (fun _ h => h))).elim
    · exact ⟨B,c,R,σ,model,form,pr,lt,Rwc_extension_d.refl_l⟩
    · exact (KP.mem_irrefl_d k θ ((height θ).mpr ⟨sub _ gt,ot⟩)).elim
  haveₛ⟨E,e,S,σ,good,keep,pr,lt,ext⟩ := smaller
  haveₛ⟨h,step'⟩ := ext.transfer_l Z
  haveₛ⟨t,all⟩ := lift.compose_l Z step'
  refine ⟨β,Y,θ,E,e,S,t,σ,⟨ba,stage,good,keep,all,pr,lt⟩,?_⟩
  apply Classical.or_iff_not_imp_left.mpr
  intro ns'
  have ns : M.MemberSubset ν σ := by
    rcases KP.ordinal_trichotomy_l k lim.1 pr.1 with eq | h | h
    · exact eq ▸ fun _ h => h
    · exact pr.1.transitive _ h
    exact (ns' h).elim
  have alt := (good.descend_l Z hw lim lu ht kn num big wu support ba stage
    keep all ns pr lt).resolve_left no
  exact alt.resolve_left fun ⟨γ,gb,bad⟩ =>
    min γ ((read γ).mpr ⟨(step γ).mpr (.inl (ba γ gb)),bad⟩) gb

/-- 种子只需包含于旧载体，可以是整个旧载体。下降只在第一投射不低于 ν 时进行。 -/
theoremₛ Rwc_model_d.minimum_l (hw : M.IsOmega ω) (lim : M.IsLimitOrdinal ν)
    (lu : Ja_value_d A ν U) (ht : Ra_height_d ν U) (kn : M.mem κ ν)
    (num : Ra_local_size_d κ ν U) (big : Ra_power_cut_d A ν U κ α X)
    (nu : M.MemberSubset N U) (base : Rwc_model_d k ω X N κ W X B' c' R')
    (mark : Rwc_marker_d X A B') (out : ¬ M.mem W X)
    (support : Ra_acceptable_d k A α ∨ ∃ i, M.mem i ν ∧ M.IsSetRelationOn I A i)
    (no : ¬ ∃ C, Ra_approach_d k κ ν U C) :
    ∃ β Y θ B c R g σ, Rwc_minimum_d k ω A α X B' c' N κ W ν β Y θ B c R g σ := by
  haveₛ⟨β,Y,θ,B,c,R,g,σ,here,alt⟩ := base.bottom_l Z hw lim lu ht kn num big mark out support no
  exact ⟨β,Y,θ,B,c,R,g,σ,here,alt.resolve_right fun ⟨_,_,bad⟩ =>
    bad.seed (fun _ h => bad.cover _ (nu _ h))⟩

/-- 不要求构造谓词是旧层的元素。只要它能由标号读出，最小高度论证就适用。
一个旧种子和一个高参数上的凝聚选择便足够。 -/
theoremₛ Rwc_model_d.club_l (hw : M.IsOmega ω) (lim : M.IsLimitOrdinal ν)
    (lu : Ja_value_d A ν U) (ht : Ra_height_d ν U) (kn : M.mem κ ν)
    (num : Ra_local_size_d κ ν U) (big : Ra_power_cut_d A ν U κ α X)
    (du : M.mem D U) (base : Rwc_model_d k ω X D κ W X B' c' R')
    (mark : Rwc_marker_d X A B') (out : ¬ M.mem W X)
    (support : Ra_acceptable_d k A α ∨ ∃ i, M.mem i ν ∧ M.IsSetRelationOn I A i) :
    ∃ C, Ra_approach_d k κ ν U C := by
  apply Classical.byContradiction
  intro no
  haveₛ⟨_,N,_,nu,⟨_,_,ln,_⟩,dn,kn'⟩ := ja_layer_pair_l Z lim lu ht du ((ht _).mp kn).1
  have sub := ja_value_trans_l K ln D dn
  haveₛ⟨p,px,cond⟩ := base.2.2.2
  have strong : Rw_cond_d k ω X N X B' c' p :=
    fun H h nh ph => cond H h (fun x xd => nh _ (sub x xd)) ph
  have full : Rwc_model_d k ω X N κ W X B' c' R' := ⟨base.1,base.2.1,base.2.2.1,p,px,strong⟩
  haveₛ⟨β,Y,θ,B,c,R,g,σ,at'⟩ := full.minimum_l Z hw lim lu ht kn num big
    (ja_value_trans_l K lu _ nu) mark out support no
  have cut := at'.stage.cut_l Z hw lim lu ht big at'.below
  haveₛ⟨q,qy,cond'⟩ := at'.model.2.2.2
  have ns := (cond'.lower_l Z hw lim lu ht kn num big cut at'.model.1 at'.model.2.1
    nu kn' qy at'.projection).resolve_left no
  exact KP.mem_irrefl_d k σ (ns _ at'.low)

/-- 可接受性提供下降时的低子集一致性，此时关系只需支撑在旧层的一个集合上。 -/
theoremₛ Ra_first_power_d.support_club_l (hw : M.IsOmega ω) (lim : M.IsLimitOrdinal ν)
    (lu : Ja_value_d A ν U) (ht : Ra_height_d ν U) (kn : M.mem κ ν)
    (num : Ra_local_size_d κ ν U) (first : Ra_first_power_d A ν U κ α X T)
    (du : M.mem D U) (rel : M.IsSetRelationOn I A D)
    (support : Ra_acceptable_d k A α ∨ ∃ i, M.mem i ν ∧ M.IsSetRelationOn I A i) :
    ∃ C, Ra_approach_d k κ ν U C := by
  have oa := first.ordinal
  have lx := first.level
  have ux := ja_value_mono_l K first.above lu lx
  have cu := ja_value_closed_l K lim.1 lu
  have ku := ((ht κ).mp kn).1
  have au := cu.relation_l k du rel
  haveₛ⟨q,qu,tag⟩ := cu.1.pair_l k ku au
  haveₛ⟨N,nu,tn,qn⟩ := ja_transitive_enclosure_l Z lu qu
  obtain ⟨kn',an⟩ := tag.mem_l M tn qn
  have nx := ja_value_trans_l K lx _ (ux _ nu)
  haveₛ⟨W,wt,wk,out⟩ := first.fresh
  haveₛ⟨c,R,src⟩ := spred_exists_l I Z ⟨κ,ux _ ku⟩ (fun x h => ux x (ja_value_trans_l K lu _ au x h))
  have defW := ra_def_of_step_l Z hw oa lx first.step src wt wk (ja_value_trans_l K lx _ (ux _ ku))
  have base : Rwc_model_d k ω X N κ W X A c R :=
    ⟨src,ja_value_closed_l K oa lx,defW,κ,ux _ ku,rw_cond_base_l Z hw oa lx src tn nx an κ⟩
  exact base.club_l Z hw lim lu ht kn num first.toRa_power_cut_d nu (.inl rfl) out support

/-- 关系支撑在旧序数上时可省去可接受性。 -/
theoremₛ Ra_first_power_d.club_l (hw : M.IsOmega ω) (lim : M.IsLimitOrdinal ν)
    (lu : Ja_value_d A ν U) (ht : Ra_height_d ν U) (kn : M.mem κ ν)
    (num : Ra_local_size_d κ ν U) (first : Ra_first_power_d A ν U κ α X T)
    (inn : M.mem i ν) (rel : M.IsSetRelationOn I A i) :
    ∃ C, Ra_approach_d k κ ν U C :=
  first.support_club_l Z hw lim lu ht kn num ((ht _).mp inn).1 rel (.inr ⟨i,inn,rel⟩)

end YesMetaZFC.SetTheory.InnerModel
