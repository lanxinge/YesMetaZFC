import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateHullTransfer
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateDiagramCondensation
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateConstructionTrace

/-! # 沿投射层原子图提升整壳与取回实际坍塌 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S j d g P x a A V h H D F p : M.Domain}
variable {α β m E B Q s T U G C z v y w η : M.Domain}
variable {γ σ δ L C' F' N₀ Z₀ Z₁ : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

variable (hw : M.IsOmega ω) (ob : M.IsOrdinal β) (ly : Ja_value_d A β Y)
    (hs : Spred_d I c Y B R) (tv : M.TransitiveSet V) (cv : Rd_closed_d V)
    (vy : M.mem V Y) (sy : M.mem s Y)
    (dst : Spred_d I e V E S) (diag : Rnm_diagram_d k V Y B s E)
include Z hw ly hs tv cv vy sy dst diag

/-- 只要大壳含有投射层和取名参数，原子图在小壳上的坍塌可由大坍塌取回。
此结论不要求大壳已满足凝聚。 -/
theoremₛ Rnm_diagram_d.carry_l (h : Rw_hull_d k ω e V U)
    (high : Rw_hull_d k ω c Y H) (vh : M.mem V H) (sh : M.mem s H)
    (hull : Rnm_hull_d k Y B s U H) : Rwc_carry_d H B U E := by
  have ty := ja_value_trans_l K ly
  have sub := ty _ vy
  have low := diag.pull_l Z hw tv cv sub dst h hull
  intro Z₀ C F orig
  haveₛ⟨Z₁,C',F',j,d,Q,tz,iso,bij,inv,mark,src,emb⟩ := high.collapse_l Z hw ty hs sh
  obtain ⟨rfl,rfl,rfl⟩ := orig.unique_l Z (rwc_iso_iff_l.mpr ⟨tz,iso,mark⟩)
  haveₛ⟨T,tz',tv'⟩ := bij.2 V vh
  have vt := (inv _ _).mp tv'
  have m := emb.s0_l I
  have tt := (m.transitive_l I k src hs tz ty tv').mpr tv
  haveₛ⟨P,G,image,pt,pull⟩ := rw_restrict_l Z tz iso inv vt tt h.1 low dst.2.1
  have into {x y} (xt : M.mem x T) (xy : Rd_entry_d x y j) := (m.mem_l k src hs xy tv').mp xt
  obtain ⟨φ,pr,cf,read⟩ := rnm_cell_formula_l Z hs ty
  let N₀ := smdl_structure_l I (R := R) hs.1.2.1
  let η : Env N₀ 1 := ⟨fun _ => ⟨s,sy⟩,fun _ => ⟨s,sy⟩⟩
  have law x (xt : M.mem x T) (y : N₀.Domain) (xy : Rd_entry_d x y.val j) :
      M.mem x P ↔ Formula.satisfies (η.push y) φ :=
    (pull _ _ xt xy).trans ((diag _).trans
      ((and_iff_right (into xt xy)).trans (read (η.push y)).symm))
  refine ⟨T,P,G,image,?_⟩
  intro D α X oa lx zx cx
  have tx := ja_value_trans_l K lx _ zx T tz'
  exact ⟨tx,emb.collect_l Z hw oa lx tz src zx cx tx (tz _ tz') pt hs bij pr cf η (fun _ => sh) law⟩

include ob in
/-- 低壳沿名字求值图上升。对所有参数只选一次图。 -/
theoremₛ Rnm_diagram_d.transfer_l (cl : Ra_closed_d B Y) (marker : Rwc_marker_d Y A B)
    (gen : Rnm_hull_d k Y B s V Y)
    (oa : M.IsOrdinal α) (lx : Ja_value_d A α X) (proj : Ra_pr1_d k ω c Y σ)
    (lg : M.IsLimitOrdinal γ) (lv : Ja_value_d A γ V) (ht : Ra_height_d σ V)
    (od : M.IsOrdinal δ) (ord : Ra_order_value_d A δ Y L)
    (first : ∀ r, M.mem r Y → Rnm_hull_d k Y B r V Y → s = r ∨ Rd_entry_d s r L) :
    ∃ g, Rwc_transfer_d k ω X Y B c V E e g := by
  have ty := ja_value_trans_l K ly
  have sub := ty _ vy
  obtainₛ g,rel,edge := ⟪a,x ∈ Y | Rnm_name_d(Y,B,s,a,x)⟫ using I
  haveₛ⟨_,v,vv,nv'⟩ := (gen V).mp vy
  refine ⟨g,sub,?_⟩
  intro p py
  haveₛ⟨_,w,wv,np⟩ := (gen p).mp py
  haveₛ⟨z,zv,code⟩ := cv.pair_l k vv wv
  refine ⟨z,zv,?_⟩
  intro U h zu
  obtain ⟨vu,wu⟩ := fillₛ h.pair_l via []
  haveₛ⟨H,hull⟩ := rnm_hull_l Z Y B s U
  have uy : M.MemberSubset U Y := fun x a => sub _ (h.1 x a)
  have high := hull.internal_l Z hw ob ly hs cl h.2.2.1 h.2.1 uy (.inr marker) sy
  have sh := hull.param_l Z hw ob ly hs cl h.2.2.1 h.2.1 uy sy
  have ph := (hull _).mpr ⟨py,w,wu,np⟩
  have vh := (hull _).mpr ⟨vy,v,vu,nv'⟩
  refine ⟨H,high,ph,diag.pull_l Z hw tv cv sub dst h hull,?_,
    diag.carry_l Z hw ly hs tv cv vy sy dst h high vh sh hull,
    diag.cond_l Z hw oa lx ob ly hs cl proj lg lv ht vy marker od ord sy gen first dst h hull high sh vh⟩
  intro x xy
  refine (hull x).trans ((and_iff_right xy).trans (exists_congr fun a => and_congr_right fun au => ?_))
  exact ((edge a x).trans ((and_iff_right (uy _ au)).trans (and_iff_right xy))).symm

end YesMetaZFC.SetTheory.InnerModel
