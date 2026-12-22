import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateNameComposition

/-! # 单值名字定义的闭包

旧层 V 只需有全部内部自然数并对基本运算封闭。用 V 中的名字和一个
固定的高参数 p 定义 H。H 包含 V 的每个成员与 p，对单值存在式和基本运算封闭。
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
set_predicate Rnm_hull_d / rnm_hull_m (X B p V H) in M using l,l.1 :=
  ⟪∀ y, y ∈ H ↔ y ∈ X ∧ ∃ w ∈ V, Rnm_name_d(X,B,p,w,y)⟫

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

theoremₛ rnm_hull_l (X B p V : M.Domain) : ∃ H, Rnm_hull_d k X B p V H := by
  obtainₛ H,read := ⟪y ∈ X | ∃ w ∈ V, Rnm_name_d(X,B,p,w,y)⟫
  exact ⟨H,read⟩

theoremₛ Rnm_hull_d.sub_l {l : M.Models KP} (h : Rnm_hull_d l X B p V H) : M.MemberSubset H X :=
  fun y yh => ((h y).mp yh).1

theoremₛ Rnm_hull_d.seed_l {l : M.Models KP} (cv : Rd_closed_d V) (vx : M.MemberSubset V X)
    (h : Rnm_hull_d l X B p V H) : M.MemberSubset V H := by
  intro y yv
  obtain_dep ⟨w,wv,t,tv,num,tag⟩ := cv.tag_l l 0 yv
  exact (h y).mpr ⟨vx _ yv,w,wv,Ra_tag_d.literal_l l ⟨t,vx _ tv,num,tag⟩⟩

variable (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (hs : Spred_d I c X B R) (cl : Ra_closed_d B X)
    (cv : Rd_closed_d V) (wv : M.MemberSubset ω V) (vx : M.MemberSubset V X)
    (px : M.mem p X) (hull : Rnm_hull_d k X B p V H)
local_alias "N₀" => smdl_structure_l I (R := R) hs.1.2.1
include hw oa lx hs cl cv wv vx px hull

theoremₛ Rnm_hull_d.unique_value_l {d} {φ : Formula 1 (d+1)} (pr : Pr_sigma1_d φ) (cf : φ.FreeClosed)
    (ξ : Env N₀ d) (args : ∀ i, M.mem (ξ.bound i).val H)
    (yx : M.mem y X) (test : ∀ x : N₀.Domain, Formula.satisfies (ξ.push x) φ ↔ x.val = y) :
    M.mem y H := by
  have tr := ja_value_trans_l K lx
  obtain ⟨ψ,hψ,cψ,exec⟩ := rnm_compose_l Z tr hs pr cf
  obtain_dep ⟨w,names⟩ := Classical.axiomOfChoice fun i => ((hull _).mp (args i)).2
  let v (i : Fin d) : N₀.Domain := ⟨w i,vx _ (names i).1⟩
  let η : Env N₀ (d+1) := ⟨Fin.lastCases ⟨p,px⟩ v,fun _ => ⟨p,px⟩⟩
  have par i : η.bound (Fin.castSucc i) = v i :=
    Fin.lastCases_castSucc (motive := fun _ => N₀.Domain) (last := ⟨p,px⟩) (cast := v) i
  have last : (η.bound (Fin.last d)).val = p :=
    congrArg (fun u : N₀.Domain => u.val)
      (Fin.lastCases_last (motive := fun _ => N₀.Domain) (last := ⟨p,px⟩) (cast := v))
  obtain_dep ⟨e,_,ew⟩ := hw.1.1
  obtain_dep ⟨a,n,F,r,i,m,s,ha,iw,mw,fn,read⟩ := pr_s1_default_query_l Z hw hs tr vx px (wv _ ew)
    hψ cψ η (fun j => (par j).symm ▸ (names j).1) last
  refine (hull y).mpr ⟨yx,rnm_program_name_l Z hw oa lx hs cl cv wv (fun _ h => h) vx px yx ha iw mw fn ?_⟩
  intro z zx
  let x : N₀.Domain := ⟨z,zx⟩
  refine (read x).trans ((exec _ ξ ?_).trans (test x))
  intro j
  change Rnm_name_d k X B (η.bound (Fin.last d)).val (η.bound j.castSucc).val (ξ.bound j).val
  rw [last,par]
  exact (names j).2

theoremₛ Rnm_hull_d.param_l : M.mem p H := by
  let φ : Formula 1 2 := Formula.extensionalEq .newest (.bound 1)
  let η : Env N₀ 1 := ⟨fun _ => ⟨p,px⟩,fun _ => ⟨p,px⟩⟩
  obtain_dep ⟨e,_,ew⟩ := hw.1.1
  have tr := ja_value_trans_l K lx
  obtain_dep ⟨a,n,F,r,i,m,s,ha,iw,mw,fn,read⟩ :=
    pr_s1_default_query_l Z hw hs tr vx px (wv _ ew) (d := 0) (p := pr_base_m φ)
      (.bounded (.pure (.atom ..))) (pr_base_closed_l _ (by simp [φ])) η (fun j => j.elim0) rfl
  refine (hull p).mpr ⟨px,rnm_program_name_l Z hw oa lx hs cl cv wv (fun _ h => h) vx px px ha iw mw fn ?_⟩
  intro z zx
  exact (read ⟨z,zx⟩).trans ((pr_base_sat_l I k hs tr _ φ (.atom ..)).trans
    (Formula.satisfies_extensionalEq_iff_eq Z.1 _ .newest (.bound 1)))

theoremₛ Rnm_hull_d.rud_l : Rd_closed_d H := by
  intro o a b d ah bh dh y val
  have sub := hull.sub_l
  have yx := cl.1 o a b d (sub _ ah) (sub _ bh) (sub _ dh) y val
  let ξ : Env N₀ 3 := ⟨Fin.cases ⟨a,sub _ ah⟩ (Fin.cases ⟨b,sub _ bh⟩ (fun _ => ⟨d,sub _ dh⟩)),
    fun _ => ⟨a,sub _ ah⟩⟩
  apply hull.unique_value_l Z hw oa lx hs cl cv wv vx px (.bounded (.pure (jc_rud_s o).delta0))
    (pr_base_closed_l _ (jc_rud_s o).code.closed) ξ (Fin.cases ah (Fin.cases bh (fun _ => dh))) yx
  intro x
  rw [pr_base_sat_l I k hs (ja_value_trans_l K lx) _ _ (jc_rud_s o).delta0]
  have read : Formula.satisfies (pr_env_l I (hs := hs) (ξ.push x)) (jc_rud_s o).code.erase ↔
      Rd_fun_d o a b d x.val := by
    simp only [jc_rud_s,schema_read,rd_graph_sat_l k]
    rfl
  exact read.trans ⟨fun h => rd_fun_unique_l Z.1 h val,fun eq => eq.symm ▸ val⟩

end YesMetaZFC.SetTheory.InnerModel
