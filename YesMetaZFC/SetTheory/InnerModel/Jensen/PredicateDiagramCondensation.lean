import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateCollapseRestriction

/-! # 第一投射层的原子图继承凝聚选择

低壳 U 中保留投射层 V 和旧参数 p 的名字。用 U 中的全部单值结果形成高壳 H，
则 U=H∩V。高壳若坍到原层内部，按原子图公式计算新谓词的原像。
若高壳坍回自身，最小参数和投射层都固定，同一公式迫使新谓词也固定。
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

theoremₛ Rnm_diagram_d.cond_l (hw : M.IsOmega ω)
    (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (ob : M.IsOrdinal β) (ly : Ja_value_d A β Y) (hs : Spred_d I c Y B R)
    (cl : Ra_closed_d B Y) (proj : Ra_pr1_d k ω c Y σ)
    (lg : M.IsLimitOrdinal γ) (lv : Ja_value_d A γ V) (ht : Ra_height_d σ V) (vy : M.mem V Y)
    (tn : M.TransitiveSet N) (an : M.mem A N)
    (py : M.mem p Y) (cond : Rw_cond_d k ω X N Y B c p)
    (od : M.IsOrdinal δ) (ord : Ra_order_value_d A δ Y L)
    (sy : M.mem s Y) (gen : Rnm_hull_d k Y B s V Y)
    (first : ∀ r, M.mem r Y → Rnm_hull_d k Y B r V Y → s = r ∨ Rd_entry_d s r L)
    (dst : Spred_d I e V E S) (diag : Rnm_diagram_d k V Y B s E) :
    ∃ z, M.mem z V ∧ Rw_cond_d k ω X N V E e z := by
  have ty := ja_value_trans_l K ly
  have tv := ja_value_trans_l K lv
  have cv := (ja_value_closed_l K lg.1 lv).1
  have sub := ty V vy
  obtain_dep ⟨_,v,vv,nv'⟩ := (gen V).mp vy
  obtain_dep ⟨_,w,wv,np⟩ := (gen p).mp py
  obtain_dep ⟨z,zv,code⟩ := cv.pair_l k vv wv
  refine ⟨z,zv,?_⟩
  intro U h nu zu
  obtain ⟨vu,wu⟩ := h.pair_l Z hw dst tv zu code
  obtain_dep ⟨H,hull⟩ := rnm_hull_l Z Y B s U
  have uy : M.MemberSubset U Y := fun x a => sub _ (h.1 x a)
  have uh := hull.seed_l h.2.2.1 uy
  have nh : M.MemberSubset N H := fun i a => uh _ (nu i a)
  have high := hull.internal_l Z hw ob ly hs cl h.2.2.1 h.2.1 uy (nu _ an) sy
  have sh := hull.param_l Z hw ob ly hs cl h.2.2.1 h.2.1 uy sy
  have ph := (hull _).mpr ⟨py,w,wu,np⟩
  have vh := (hull _).mpr ⟨vy,v,vu,nv'⟩
  have low := diag.pull_l Z hw tv cv sub dst h hull
  obtain_dep ⟨Z₀,C,F,j,d,Q,tz,iso,bij,inv,_,alt,src,emb⟩ := cond.collapse_l Z hw ty hs high nh ph
  obtain_dep ⟨T,tz',tv'⟩ := bij.2 V vh
  have vt := (inv _ _).mp tv'
  have m := emb.s0_l I
  have tt := (m.transitive_l I k src hs tz ty tv').mpr tv
  obtain_dep ⟨P,G,image,pt,pull⟩ := rw_restrict_l Z tz iso inv vt tt h.1 low dst.2.1
  have into {x y} (xt : M.mem x T) (xy : Rd_entry_d x y j) := (m.mem_l k src hs xy tv').mp xt
  obtain ⟨φ,pr,cf,read⟩ := rnm_cell_formula_l Z hs ty
  let N₀ := smdl_structure_l I (R := R) hs.1.2.1
  let η : Env N₀ 1 := ⟨fun _ => ⟨s,sy⟩,fun _ => ⟨s,sy⟩⟩
  have law x (xt : M.mem x T) (y : N₀.Domain) (xy : Rd_entry_d x y.val j) :
      M.mem x P ↔ Formula.satisfies (η.push y) φ :=
    (pull _ _ xt xy).trans ((diag _).trans
      ((and_iff_right (into xt xy)).trans (read (η.push y)).symm))
  refine ⟨T,P,G,image,?_⟩
  rcases alt with ⟨zx,cx⟩ | ⟨rfl,rfl⟩
  · have tx := ja_value_trans_l K lx _ zx T tz'
    exact .inl ⟨tx,emb.collect_l Z hw oa lx tz src zx cx tx (tz _ tz') pt hs bij pr cf η (fun _ => sh) law⟩
  obtain ⟨rfl,rfl⟩ := spred_unique_l I Z.1 hs src
  have aa := rw_fixed_l K tn nh tz iso inv A an
  obtain_dep ⟨t,_,ts⟩ := bij.2 s sh
  have pre x (xu : M.mem x U) : ∃ y, M.mem y T ∧ Rd_entry_d y x j := by
    obtain_dep ⟨y,_,yx⟩ := bij.2 x (uh _ xu)
    exact ⟨y,(m.mem_l k src src yx tv').mpr (h.1 _ xu),yx⟩
  obtain ⟨eqV,eqS⟩ := hull.fixed_generator_l Z hw ob ly src cl proj lg lv ht vy od ord emb aa tv'
    ts bij.1.1.2.2 pre first
  subst T t
  refine .inr ⟨rfl,Z.1.eq_of_same_members P E fun x => ?_⟩
  have inside (xv : M.mem x V) : M.mem x P ↔ M.mem x E := by
    obtain_dep ⟨y,yy,xy⟩ := emb.inject.1.2.2 x (sub _ xv)
    let x₀ : N₀.Domain := ⟨x,sub _ xv⟩
    let y₀ : N₀.Domain := ⟨y,yy⟩
    have pair : ∀ i, Rd_entry_d ((η.push x₀).bound i).val ((η.push y₀).bound i).val j :=
      Fin.cases xy (fun _ => ts)
    exact (law x xv y₀ xy).trans ((emb.source φ cf pr _ _ pair).symm.trans
      ((read (η.push x₀)).trans ((and_iff_right xv).symm.trans (diag x).symm)))
  exact ⟨fun xp => (inside (pt _ xp)).mp xp,fun xE => (inside (dst.2.1 _ xE)).mpr xE⟩

end YesMetaZFC.SetTheory.InnerModel
