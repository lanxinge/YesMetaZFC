import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFixedSegment
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateInnerMaster

/-! # 从有界反射壳收回第二行理论

把关系支撑、低序数及全部待查条目放进同一个传递种子 N。
若壳的坍塌与原层等高，低段固定会违反壳的有界性。
若坍塌较矮，原层就能用该小结构和拉回的截点同时计算全部条目。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω c X θ A B D F G H P Q R S T U V W : M.Domain}
variable {a b p q r s t u v w x y z i j m n α β γ δ η κ ξ ρ σ τ ν : M.Domain}
variable {C E L N d f g h l : M.Domain}
variable {e e' x' y' f' g' u' v' p' q' t' r' : M.Domain}
variable {Y O W' L' b' a' : M.Domain}
variable {z' T' A' Y' B' : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

variable (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (hs : Spred_d I c X A R) (os : M.IsOrdinal σ)
    (base : Rth_base_d k ω c X θ D)
    (tab : Rth_positive_d k ω c X D σ a p t)
include hw oa lx hs os base tab

theoremₛ Rth_reflect_d.recover_l (on : M.IsOrdinal ν) (sub : M.MemberSubset ν X)
    (num : Ra_local_size_d κ ν X) (nx : M.mem N X) (tr : M.TransitiveSet N)
    (kn : M.mem κ N) (an : M.mem a N) (mark : M.mem A N) (tn : M.MemberSubset t N)
    (nh : M.MemberSubset N H)
    (bn : M.mem b ν) (bound : ∀ y, M.mem y ν → M.mem y H → M.mem y b)
    (ref : Rth_reflect_d k ω c A X D σ a p t H) : M.mem t X := by
  obtain_dep ⟨γ,L,og,ord,sw⟩ := ref.skolem
  obtain_dep ⟨d,S,incl⟩ := smdl_substructure_l I Z hs.1 ref.sub ⟨p,ref.param⟩
  have elem := sw.elementary_l Z hw oa lx og ord hs (fun _ _ => Iff.rfl) ref.param incl
  obtain_dep ⟨Y,B,F,j,β,ob,ly,ba,iso,emb,bij,inv,pred⟩ :=
    ra_sigma1_hull_collapse_l Z hw oa lx hs incl elem
  have fix y (yn : M.mem y N) : Rd_entry_d y y j := by
    obtain_dep ⟨v,_,yv⟩ := iso.function.2.1 y (nh y yn)
    have canonical := iso.toMc_map_d.canonical_l K (ja_value_trans_l K ly) yv
    have eq := mc_fixed_transitive_l K tr nh yn canonical
    exact (inv y y).mpr (eq.symm ▸ yv)
  have eq : B = A := by
    refine Z.1.eq_of_same_members B A fun x => (pred x).trans ⟨?_,?_⟩
    · rintro ⟨y,ya,yx⟩
      have xx := (inv y x).mpr yx
      exact bij.1.2 y x y (fix y (tr A mark y ya)) xx ▸ ya
    · exact fun xa => ⟨x,xa,(inv x x).mp (fix x (tr A mark x xa))⟩
  subst B
  obtain_dep ⟨e,S',c',R',sy,sx',f⟩ := emb
  obtain ⟨rfl,rfl⟩ := spred_unique_l I Z.1 hs sx'
  have lt : M.mem β α := by
    rcases KP.ordinal_trichotomy_l k ob oa with eq | lt | gt
    · subst β
      obtain rfl := ja_value_unique_l K ly lx
      have tx := ja_value_trans_l K ly
      have bb := (f.s0_l I).fixed_segment_l k sy hs tx tx (fix _ kn)
        (fun x h => fix _ (tr _ kn x h)) on sub num b bn
      exact (KP.mem_irrefl_d k b (bound b bn (bij.1.1.output_mem_of_pairMember bb))).elim
    · exact lt
    · exact (KP.mem_irrefl_d k α (ba _ gt)).elim
  obtain_dep ⟨δ,p',od,dy,pp,read⟩ := ref.pull_l Z ob ly oa lx sy hs f hw bij base os (fix a an) tab
  have ny : M.MemberSubset N Y := fun x h => f.inject.1.input_mem_of_pairMember (fix x h)
  apply ja_inner_second_l Z hw ob ly sy oa lx (ja_value_mem_l K lt ly lx)
    (ja_value_trans_l K lx _ nx _ mark) od dy (ny _ an) (f.inject.1.input_mem_of_pairMember pp) nx ny
  exact fun z => (and_iff_right_of_imp (tn z)).symm.trans
    (and_congr_right fun zn => read z z (fix z zn))

omit os in
/-- 构造谓词本身已在旧层中时，只需给出第一投射的实际单值生成。
    后一行的全部低表由反射得到，无须预设第二次生成。 -/
theoremₛ Rth_positive_d.recover_l (lim : M.IsLimitOrdinal ν) (lu : Ja_value_d A ν U)
    (hu : Ra_height_d ν U) (kn : M.mem κ ν) (num : Ra_local_size_d κ ν U)
    (cut : Ra_power_cut_d A ν U κ β Y) (lb : M.IsLimitOrdinal β) (ht : Ra_height_d σ Y)
    (proj : Ra_pr1_d k ω c X σ) (yx : M.MemberSubset Y X)
    (power : ∀ r, M.mem r σ → ∀ W, M.mem W X → M.MemberSubset W r → M.mem W Y)
    (sx : M.mem s X) (gen : Ra_r1_gen_d k ω c X σ s)
    (ns : M.mem ν σ) (st : M.MemberSubset σ θ) (au : M.mem A U)
    (an : M.mem a ν) (px : M.mem p X) :
    (∃ C, Ra_approach_d k κ ν U C) ∨ M.mem t X := by
  obtain_dep ⟨O,ou,pair⟩ := (ja_value_closed_l K lim.1 lu).1.pair_l k ((hu _).mp kn).1 au
  rcases tab.hull_l Z hw lim lu hu kn num cut lb ht oa lx hs proj yx power sx gen ns st base an px ou with
    club | ⟨H,N,b,nu,tr,on',aN,tn,nh,bn,bound,ref⟩
  · exact .inl club
  have ux : M.MemberSubset U X := fun x h => yx _ (ja_value_mono_l K cut.above lu cut.level x h)
  have small : Ra_local_size_d κ ν X := by
    intro i h
    obtain_dep ⟨f,fu,inj⟩ := num i h
    exact ⟨f,ux _ fu,inj⟩
  obtain ⟨kN,mark⟩ := pair.mem_l M tr on'
  exact .inr (ref.recover_l Z hw oa lx hs proj.1 base tab lim.1 (fun i h => ux _ ((hu i).mp h).1)
    small (ux _ nu) tr kN aN mark tn nh bn bound)

end YesMetaZFC.SetTheory.InnerModel
