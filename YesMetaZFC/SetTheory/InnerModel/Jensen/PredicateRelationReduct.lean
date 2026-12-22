import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateRelationClub
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateReductDiagrams
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicatePositiveBound
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSecondRecovery

/-! # 有界谓词下首次新增子集的第一归约

选取真正的第一标准参数，取其主码和实际投射层。对投射幂集的计算
只用有界关系谓词的局部可接受性。将同一缺失子集的定义搬到该层，
在低层取有界壳，再从传递坍塌收回第二行的低理论。首个缺失级至少是第三行。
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

variable (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (hs : Spred_d I c X A R)
include hw oa lx hs

/-- 在第一投射自身上使用标准参数。支撑只要求两个坐标都在该投射以下。 -/
theoremₛ Ra_r1_d.relation_gen_l (hp : Ra_p1_d k ω c X σ p)
    (rel : M.IsSetRelationOn I A σ) (red : Ra_r1_d k ω A α c X σ p β V Q e S) :
    Ra_r1_gen_d k ω c X σ p := by
  have low : M.MemberSubset σ X := fun t h => red.initial t ((red.height t).mp h).1
  obtain_dep ⟨H,B,D,j,b,core⟩ := hp.core_l Z hw oa lx hs low
  have eq := (core.rel_sound_l Z hw oa lx hs hp.1.1.transitive rel (fun _ h => h) hp).2.2.2.1
  obtain_dep ⟨T,γ,L,seed,og,ord,hull⟩ := core.hull
  have lim := ja_pr1_limit_l Z hw oa lx low hp.1
  exact fun _ xx => hull.ordinal_def_l Z hw oa lx hs (fun _ _ => Iff.rfl)
    red.index.1 red.level red.height red.initial lim og ord seed (eq.symm ▸ xx)

theoremₛ Ra_r1_d.relation_l (hp : Ra_p1_d k ω c X σ p)
    (ws : M.mem ω σ) (is' : M.mem i σ) (rel : M.IsSetRelationOn I A i)
    (red : Ra_r1_d k ω A α c X σ p β V Q e S) :
    M.IsLimitOrdinal β ∧ Ra_r1_gen_d k ω c X σ p ∧ Ra_closed_d Q V ∧
      (∀ a, M.mem a σ → ∀ W, M.mem W X → M.MemberSubset W a → M.mem W V) ∧
      ∃ E t L, Rnm_diagram_d k V X A p E ∧ Ra_closed_d E V ∧ Spred_d I t V E L ∧
        ∀ D, M.MemberSubset D V → ∀ W, Ra_def_subset_d I ω c X D W → Ra_def_subset_d I ω t V D W := by
  have px := hp.2.1.2.2.elim fun _ h => h.2.1
  have vx := red.initial
  have ob := red.index.1
  have ba := red.index.2.1
  have lv := red.level
  have ht := red.height
  have lim := hp.1.limit_index_l Z hw oa lx hs ws ob lv ht ba
  have power : ∀ a, M.mem a σ → ∀ W, M.mem W X → M.MemberSubset W a → M.mem W V :=
    fun _ h _ => hp.1.relation_power_l Z hw oa lx ob lv ht hs ba is' rel h
  have inc := hp.1.1.transitive i is'
  have rs : M.IsSetRelationOn I A σ := ⟨rel.1,fun x y h =>
    ⟨inc _ (rel.2 x y h).1,inc _ (rel.2 x y h).2⟩⟩
  have gen := red.relation_gen_l Z hw oa lx hs hp rs
  have amen := hp.1.master_closed_l Z hw oa lx lim lv ht vx power hs ws px red.code
  have cl := ja_value_closed_l K oa lx
  obtain_dep ⟨E,t,L,diag,ce,dst⟩ := hp.1.diagram_l Z hw oa lx hs cl lim lv ht vx power px
  have names y (yx : M.mem y X) := gen.names_l Z hw oa lx hs cl ce.1
    (ja_nat_subset_l Z hw lv ((ht ω).mp ws).1) (fun x h => ((ht x).mp h).1) vx px yx
  exact ⟨lim,gen,amen,power,E,t,L,diag,ce,dst,fun _ sub _ defW =>
    diag.subset_l Z (ja_value_trans_l K lv) dst ce.1 vx hs names hw (ja_value_trans_l K lx) sub defW⟩

omit oa lx hs in
theoremₛ Ra_first_power_d.reduct_l (lim : M.IsLimitOrdinal ν) (lu : Ja_value_d A ν U)
    (ht : Ra_height_d ν U) (kn : M.mem κ ν) (num : Ra_local_size_d κ ν U)
    (first : Ra_first_power_d A ν U κ α X W) (inn : M.mem i ν) (rel : M.IsSetRelationOn I A i) :
    (∃ C, Ra_approach_d k κ ν U C) ∨
    ∃ c R σ p β V Q e S, Spred_d I c X A R ∧ Ra_p1_d k ω c X σ p ∧ M.mem ν σ ∧
      Ra_r1_d k ω A α c X σ p β V Q e S ∧ ¬ M.mem Q X ∧ Ra_closed_d Q V ∧
      Ra_r1_gen_d k ω c X σ p ∧ M.IsLimitOrdinal β ∧ M.mem U V ∧ Ra_power_cut_d A ν U κ β V ∧
      (∀ a, M.mem a σ → ∀ Z₀, M.mem Z₀ X → M.MemberSubset Z₀ a → M.mem Z₀ V) ∧
      (∃ θ G, Ra_height_d θ X ∧ Rth_base_d k ω c X θ G ∧ Rth_project_d θ X G σ ∧
        (∀ q, M.mem q X → Rth_bounded_d k ω c X G σ q ν) ∧
        (∀ a, M.mem a ν → ∀ q, M.mem q X → ∀ T, Rth_positive_d k ω c X G σ a q T → M.mem T X) ∧
        ∃ n F ρ j, Rth_first_d k ω c X A θ U ν κ n F ρ ∧ Num_d 1 j ∧ M.mem j n) ∧
      ∃ E t L D, Rnm_diagram_d k V X A p E ∧ Ra_closed_d E V ∧ Spred_d I t V E L ∧
        M.mem D W ∧ M.MemberSubset D κ ∧ ¬ M.mem D X ∧ ¬ M.mem D V ∧
        Ra_def_subset_d I ω c X κ D ∧ Ra_def_subset_d I ω t V κ D := by
  rcases first.relation_l Z hw lim lu ht kn num ((ht i).mp inn).1 rel with club | ⟨c,R,σ,p,hs,hp,sx,ns⟩
  · exact .inl club
  by_cases yes : ∃ C, Ra_approach_d k κ ν U C
  · exact .inl yes
  have oa := first.ordinal
  have lx := first.level
  have os := hp.1.1
  have ws := KP.ordinal_mem_transitive_of_subset_l k (hw.isOrdinal k) lim.1
    (ra_limit_omega_l Z hw lim) os.transitive ns
  obtain_dep ⟨β,V,Q,e,S,red,out⟩ := hp.reduct_l Z hw oa lx sx
  obtain_dep ⟨lb,gen,cq,power,E,t,L,diag,ce,dst,move⟩ :=
    red.relation_l Z hw oa lx hs hp ws (os.transitive _ ns i inn) rel
  have uv := Ra_layer_d.mem_l Z (show Ra_layer_d A ν U from ⟨ν,lim.1,lu,ht⟩)
    (show Ra_layer_d A σ V from ⟨β,lb.1,red.level,red.height⟩) ns
  have sub := ja_value_trans_l K red.level U uv
  have nb := ja_index_le_of_ordinals_l Z hw lim.1 lb.1 lu red.level (fun x xu _ => sub x xu)
  have cut : Ra_power_cut_d A ν U κ β V := ⟨lb.1,nb,red.level,
    fun D dv => first.old D (red.initial D dv)⟩
  obtain_dep ⟨D,dw,dk,no⟩ := first.fresh
  have kv := sub _ ((ht κ).mp kn).1
  have defD := ra_def_of_step_l Z hw oa lx first.step hs dw dk (ja_value_trans_l K lx _ (red.initial _ kv))
  obtain_dep ⟨θ,mul,_⟩ := ZF.ordinalMultiplication_existsUnique Z I ω oa
  have htX := ja_height_l Z hw oa mul lx
  have st : M.MemberSubset σ θ := fun a h => (htX _).mpr ⟨sx _ h,os.mem h⟩
  obtain_dep ⟨G,base⟩ := rth_base_l Z ω c X θ
  have px := hp.2.1.2.2.elim fun _ h => h.2.1
  have bounded q (qx : M.mem q X) : Rth_bounded_d k ω c X G σ q ν := by
    obtain_dep ⟨T,tab⟩ := rth_positive_exists_l Z hw c X G σ ν q
    obtain_dep ⟨_,P,_,_,cp,read,_⟩ := tab.named_l Z hw oa lx hs (ja_value_closed_l K oa lx) hp.1
      lb red.level red.height red.initial power px gen st base (sx _ ns) qx
    exact (tab.bound_l Z hw lim lu ht kn num cut lb cp read).resolve_left yes
  have au := (ja_value_closed_l K lim.1 lu).relation_l k ((ht i).mp inn).1 rel
  have second a (an : M.mem a ν) q (qx : M.mem q X) T (tab : Rth_positive_d k ω c X G σ a q T) : M.mem T X :=
    (tab.recover_l Z hw oa lx hs base lim lu ht kn num cut lb red.height hp.1 red.initial power
      px gen ns st au an qx).resolve_left yes
  have ot := (htX.nonempty_limit_l Z oa lx px).1
  have nt : M.MemberSubset ν θ := fun x h => st x (os.transitive ν ns x h)
  obtain_dep ⟨n,F,ρ,level⟩ := defD.first_l Z hw lim lu ht kn num
    (ja_value_mono_l K first.above lu lx) first.old oa lx ot (fun _ h => ((htX _).mp h).1) nt hs no
  have rn := KP.ordinal_mem_transitive_of_subset_l k
    (level.drop.1.unfold_l.2.1.ordinal_l ot) (lim.1.mem kn) level.drop.2.1 lim.1.transitive kn
  obtain_dep ⟨q,T,qx,tab,miss⟩ := level.missing
  obtain_dep ⟨z,zero,zw⟩ := hw.1.1
  obtain_dep ⟨j,oj,step⟩ := KP.ordinal_successor_l k (hw.members_areOrdinals k z zw)
  have jn : M.mem j n := by
    rcases tab with ⟨_,mc⟩ | ⟨m,mn,P,r,_,prev,hit⟩
    · exact (miss (hp.1.all_tables_l Z hw oa lx hs ws (os.transitive ν ns ρ rn) qx mc)).elim
    by_cases ne : ∃ v, M.mem v m
    · have om := hw.members_areOrdinals k m prev.unfold_l.1
      have zm := om.empty_mem_of_nonempty k ne zero
      have sub' : M.MemberSubset j m := fun v h => ((step v).mp h).elim
        (om.transitive z zm v) (fun eq => (Z.1.eq_of_same_members v z eq).symm ▸ zm)
      exact KP.ordinal_mem_transitive_of_subset_l k oj om sub' (hw.members_areOrdinals k n level.drop.1.unfold_l.1).transitive mn
    have small : Num_d 0 m := fun i h => ne ⟨i,h⟩
    obtain rfl := prev.first_eq_l Z hw oa lx hs hp.1 ws htX small
    obtain rfl := Z.1.eq_of_same_members P G (fun x => (prev.zero_l small x).trans (base x).symm)
    exact (miss (second ρ rn q qx T hit)).elim
  exact .inr ⟨c,R,σ,p,β,V,Q,e,S,hs,hp,ns,red,out,cq,gen,lb,uv,cut,power,
    ⟨θ,G,htX,base,hp.1.pure_l Z hw oa lx hs ws htX base,bounded,second,n,F,ρ,j,level,⟨z,zero,step⟩,jn⟩,
    E,t,L,D,diag,ce,dst,dw,dk,no,fun dv => no (red.initial _ dv),defD,
    move κ (ja_value_trans_l K red.level _ kv) D defD⟩

end YesMetaZFC.SetTheory.InnerModel
