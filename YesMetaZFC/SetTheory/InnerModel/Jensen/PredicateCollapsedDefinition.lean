import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateCondensationAlternative
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateDefinable

/-! # 在原层中计算坍塌结构上的存在式

只要求下方载体传递且下方谓词属于原层。不要求下方结构本身是某个
指定的 Jensen 层。把上方实参拉回，沿同一个有限程序取满足集。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω c X θ A B D F G H P Q R S T U V W : M.Domain}
variable {a b p q r s t u v w x y z i j m n α β γ δ η κ ξ ρ σ τ ν : M.Domain}
variable {C E L N d f g h l : M.Domain}
variable {e e' x' y' f' g' u' v' p' q' t' r' : M.Domain}
variable {Y O W' L' b' a' : M.Domain}
variable {A' B' C' D' N' T' X' Z₀ J : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

variable (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (tv : M.TransitiveSet V) (src : Spred_d I e V C S)
    (vx : M.mem V X) (cx : M.mem C X) (dx : M.mem D X) (dv : M.MemberSubset D V)
    (wd : M.MemberSubset W D)
local_alias "N₀" => smdl_structure_l I (R := S) src.1.2.1
include hw oa lx tv src vx cx dx dv wd

theoremₛ ja_s1_collect_l {d} {φ : Formula 1 (d+1)}
    (pr : Pr_sigma1_d φ) (cf : φ.FreeClosed) (η : Env N₀ d)
    (read : ∀ x : N₀.Domain, M.mem x.val D → (M.mem x.val W ↔ Formula.satisfies (η.push x) φ)) :
    M.mem W X := by
  obtain_dep ⟨p,pv⟩ := src.1.2.1
  obtain_dep ⟨a,n,F,r,i,m,s,ha,iw,mw,fn,code⟩ := pr_s1_query_l Z hw src tv
    (fun _ h => h) pv pr cf η (fun j => (η.bound j).property)
  have defW : Ra_s1_subset_d I ω e V D W := by
    refine ⟨a,n,F,r,m,s,p,i,ha,mw,fn,pv,iw,fun z => ?_⟩
    refine (and_iff_right_of_imp (wd z)).symm.trans (and_congr_right fun zd => ?_)
    let x : N₀.Domain := ⟨z,dv _ zd⟩
    exact (read x zd).trans (code x).symm
  exact (defW.def_l I).mem_l Z hw oa lx vx (ja_rel_mem_l Z oa lx vx cx src) dx dv src.1

variable (hs : Spred_d I c Y B R)
    (emb : Spred_s1map_d I e S c R j src.1 hs.1) (bij : M.IsSetBijectionFromTo I j V H)
local_alias "N₁" => smdl_structure_l I (R := R) hs.1.2.1
include hs emb bij

theoremₛ Spred_s1map_d.collect_l {d} {φ : Formula 1 (d+1)}
    (pr : Pr_sigma1_d φ) (cf : φ.FreeClosed) (η : Env N₁ d)
    (inside : ∀ i, M.mem (η.bound i).val H)
    (read : ∀ x, M.mem x D → ∀ y : N₁.Domain, Rd_entry_d x y.val j →
      (M.mem x W ↔ Formula.satisfies (η.push y) φ)) :
    M.mem W X := by
  obtain_dep ⟨z,pre⟩ := Classical.axiomOfChoice (fun i => bij.2 _ (inside i))
  obtain_dep ⟨p,pv⟩ := src.1.2.1
  let ξ : Env N₀ d := ⟨fun i => ⟨z i,(pre i).1⟩,fun _ => ⟨p,pv⟩⟩
  apply ja_s1_collect_l Z hw oa lx tv src vx cx dx dv wd pr cf ξ
  intro x xd
  obtain_dep ⟨y,yy,xy⟩ := emb.inject.1.2.2 x.val x.property
  let u : N₁.Domain := ⟨y,yy⟩
  exact (read x.val xd u xy).trans
    (emb.source φ cf pr (ξ.push x) (η.push u) (Fin.cases xy (fun i => (pre i).2))).symm

omit wd in
theoremₛ Spred_s1map_d.collect_native_l (ob : M.IsOrdinal β) (ly : Ja_value_d T β Y)
    (cl : Ra_closed_d B Y) (h : Rw_hull_d k ω c Y H) (fix : ∀ x, M.mem x D → Rd_entry_d x x j)
    (ha : Ss1_formula_d I ω a n F r) (iw : M.mem i ω)
    (uh : M.mem u H) (sh : M.mem s H)
    (defW : ∀ x, M.mem x W ↔ M.mem x D ∧ Ssk_wit_d I ω c Y u a i s x) :
    M.mem W X := by
  have ah := rd_sformula_mem_l Z hw h.2.2.1 h.2.1 ha.1
  let η : Env N₁ 4 := ⟨fun j => [⟨u,h.1 _ uh⟩,⟨a,h.1 _ ah⟩,⟨i,h.1 _ (h.2.1 i iw)⟩,
    ⟨s,h.1 _ sh⟩].get j,fun _ => ⟨u,h.1 _ uh⟩⟩
  have inside : ∀ i, M.mem (η.bound i).val H :=
    Fin.cases uh (Fin.cases ah (Fin.cases (h.2.1 i iw) (Fin.cases sh (fun i => i.elim0))))
  apply emb.collect_l Z hw oa lx tv src vx cx dx dv (fun x h => ((defW x).mp h).1)
    hs bij pr_swt_sigma1_l pr_swt_closed_l η inside
  intro x xd y xy
  have eq := emb.inject.1.1.2 x x y.val (fix x xd) xy
  have test := pr_swt_read_l Z hw ob ly hs cl (η.push y) ha iw
  subst x
  exact ((defW _).trans (and_iff_right xd)).trans test.symm

end YesMetaZFC.SetTheory.InnerModel
