import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateProjectionGeneration
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSetOrderImage

/-! # 单值名字不能在投射以下编号

给每个名字 w 问它是否有一个不含 w 的值。问题本身只用正的求值证书。
假如答案集属于被命名的层，取它的单值名字即得到矛盾。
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

variable (hw : M.IsOmega ω) (ob : M.IsOrdinal β) (ly : Ja_value_d A β Y)
    (hs : Spred_d I c Y B R) (cl : Ra_closed_d B Y)
    (proj : Ra_pr1_d k ω c Y σ)
local_alias "N₀" => smdl_structure_l I (R := R) hs.1.2.1
include hw ob ly hs cl proj

theoremₛ Rnm_hull_d.diagonal_l (sy : M.mem s Y) (vy : M.mem V Y)
    (gen : Rnm_hull_d k Y B s V Y) (ds : M.mem d σ) (low : M.MemberSubset d Y)
    (fy : M.mem f Y) (inj : M.IsSetInjectionFromTo I f V d) : False := by
  have ty := ja_value_trans_l K ly
  obtain ⟨φ,hφ,cφ,law₀⟩ := rnm_value_formula_l Z
  have eval := law₀ hs ty
  let arg : Fin 3 → Term 3 := fun i => .bound (([1,0,2] : List (Fin 3)).get i)
  let test := set! (x y _) ⟪¬ ⌜pr_mem_m⌝ₚ(y, x)⟫
  have dt : Pr_delta_d test := .neg (.member ..)
  have ct : test.FreeClosed := pr_mem_closed_l _ _ rfl rfl
  obtain ⟨ψ,hψ,cψ,check⟩ := pr_s1_guard_l dt ct (hφ.bind_l arg)
    ((Definitional.Formula.freeClosed_bind_iff_of_closed arg (fun _ => rfl) φ).mpr cφ)
  let η : Env N₀ 1 := ⟨fun _ => ⟨s,sy⟩,fun _ => ⟨s,sy⟩⟩
  haveₛ⟨u,n,F,r,i,m,t,ha,iw,mw,fn,query⟩ := pr_s1_query_l Z hw hs ty (fun _ h => h)
    sy (p := .existsE ψ) (.existsE hψ) cψ η (fun _ => sy)
  obtainₛ D,read := ⟪w ∈ V | Ssk_wit_d(ω,c,Y,s,u,i,t,w)⟫ using I
  have defD : Ra_s1_subset_d I ω c Y V D := ⟨u,n,F,r,m,t,s,i,ha,mw,fn,sy,iw,read⟩
  haveₛ⟨E,ey,_,dec⟩ := proj.image_separation_l via []
  haveₛ dy := ja_preimage_mem_l via []
  haveₛ⟨_,w,wv,name⟩ := (gen D).mp dy
  let a : N₀.Domain := ⟨w,ty V vy w wv⟩
  have row (x : N₀.Domain) : Formula.satisfies ((η.push a).push x) ψ ↔
      ¬ M.mem w x.val ∧ Rnm_value_d k Y B s w x.val := by
    let ξ := (η.push a).push x
    refine (check ξ).trans (and_congr ?_ ?_)
    · exact (Formula.satisfies_neg_iff ..).trans (not_congr (pr_mem_sat_l I k hs ξ (.bound 1) .newest))
    · exact (Formula.satisfies_bind_closed_l ⟨φ,cφ⟩ ξ .newest arg).trans (eval _)
  have law := (read w).trans ((and_iff_right wv).trans ((query a).trans (Formula.satisfies_exists_iff ..)))
  have no (wd : M.mem w D) : False := by
    obtain ⟨x,ok⟩ := law.mp wd
    have ⟨out,val⟩ := (row x).mp ok
    exact out ((name.2 _ x.property val).symm ▸ wd)
  exact no (law.mpr ⟨⟨D,dy⟩,(row _).mpr ⟨no,name.1⟩⟩)

omit hw ob ly hs cl proj in
include Z in
/-- 只要存在生成参数，就能取到构造序列良序下的首个参数。 -/
theoremₛ Rnm_hull_d.first_l (og : M.IsOrdinal γ) (ord : Ra_order_value_d A γ Y L)
    (sy : M.mem s Y) (gen : Rnm_hull_d k Y B s V Y) :
    ∃ u, M.mem u Y ∧ Rnm_hull_d k Y B u V Y ∧
      ∀ t, M.mem t Y → Rnm_hull_d k Y B t V Y → u = t ∨ Rd_entry_d u t L := by
  obtainₛ P,read := ⟪z ∈ Y | Rnm_hull_d(Y,B,z,V,Y)⟫
  have wo := (ra_order_coherence_l K og ord).2.1
  haveₛ⟨u,up,first⟩ := wo.least P (fun z h => ((read z).mp h).1) ⟨s,(read s).mpr ⟨sy,gen⟩⟩
  have ⟨uy,h⟩ := (read u).mp up
  exact ⟨u,uy,h,fun t ty gt => (first t ((read t).mpr ⟨ty,gt⟩)).imp_left (Z.1.eq_of_same_members u t)⟩

theoremₛ Rw_cond_d.least_generator_l (og : M.IsOrdinal γ) (ord : Ra_order_value_d A γ Y L)
    (oa : M.IsOrdinal α) (lx : Ja_value_d A α X) (cond : Rw_cond_d k ω X N Y B c p) (py : M.mem p Y)
    (tv : M.TransitiveSet V) (cv : Rd_closed_d V) (wv : M.MemberSubset ω V)
    (vy : M.MemberSubset V Y) (nv : M.MemberSubset N V) (access : M.mem A V ∨ Rwc_marker_d Y A B)
    (sx : M.mem σ X) (sv : M.MemberSubset σ V)
    (old : ∀ W, M.mem W X → M.MemberSubset W σ → M.mem W Y) :
    ∃ s, M.mem s Y ∧ Rnm_hull_d k Y B s V Y ∧
      ∀ t, M.mem t Y → Rnm_hull_d k Y B t V Y → s = t ∨ Rd_entry_d s t L := by
  haveₛ⟨W,out,defW⟩ := proj.2.1
  have wd : M.MemberSubset W σ := by
    haveₛ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,read⟩ := defW
    exact fun x wx => ((read x).mp wx).1
  haveₛ⟨s,sy,gen⟩ := cond.generate_l Z hw oa lx ob ly hs cl py tv cv wv vy nv access sx sv defW
    (fun wx => out (old W wx wd))
  exact gen.first_l Z og ord sy

end YesMetaZFC.SetTheory.InnerModel
