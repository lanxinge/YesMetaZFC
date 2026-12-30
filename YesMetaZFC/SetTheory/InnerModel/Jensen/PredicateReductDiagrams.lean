import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateRelationAgreement
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateDiagramQuotient
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateTheoryRestriction

/-! # 在真正的第一投射层上截取名字图

给定旧域，用投射层内的较早层给它编号。将存在式沿该编号取像，
在高层对投射以下的序数作分离，再借助小子集一致性收回投射层。
这一步不需要投射层本身是高层的元素。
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

/-- 任意子域上的原子图都由一个一级查询给出，不必先证明它是投射层。 -/
theoremₛ Rnm_diagram_d.s1_l (hw : M.IsOmega ω) (hs : Spred_d I c X B R)
    (tr : M.TransitiveSet X) (yx : M.MemberSubset V X) (px : M.mem p X)
    (diag : Rnm_diagram_d k V X B p E) : Ra_s1_subset_d I ω c X V E := by
  let N₀ := smdl_structure_l I (R := R) hs.1.2.1
  let η : Env N₀ 1 := ⟨fun _ => ⟨p,px⟩,fun _ => ⟨p,px⟩⟩
  obtain ⟨φ,pr,hc,read⟩ := rnm_cell_formula_l Z hs tr
  haveₛ⟨u,n,F,r,i,b,s,ha,iw,bw,fn,code⟩ :=
    pr_s1_query_l Z hw hs tr (fun _ h => h) px pr hc η (fun j => (η.bound j).property)
  refine ⟨u,n,F,r,b,s,p,i,ha,bw,fn,px,iw,fun w => (diag w).trans ?_⟩
  refine and_congr_right fun wy => ?_
  let x : N₀.Domain := ⟨w,yx _ wy⟩
  exact (read (η.push x)).symm.trans (code x).symm

variable {Y : M.Domain}
variable (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (hs : Spred_d I c X B R) (cl : Ra_closed_d B X)
    (proj : Ra_pr1_d k ω c X σ)
    (lb : M.IsLimitOrdinal β) (ly : Ja_value_d V β Y) (ht : Ra_height_d σ Y)
    (yx : M.MemberSubset Y X)
    (power : ∀ a, M.mem a σ → ∀ W, M.mem W X → M.MemberSubset W a → M.mem W Y)
include hw oa lx hs cl proj lb ly ht yx power

theoremₛ Ra_pr1_d.trace_l (defE : Ra_s1_subset_d I ω c X Y E) : Ra_closed_d E Y := by
  have ty := ja_value_trans_l K ly
  haveₛ⟨u,n,F,r,b,s,p,i,ha,bw,fn,px,iw,read⟩ := defE
  refine ⟨(ja_value_closed_l K lb.1 ly).1,?_⟩
  intro D dy W cap
  haveₛ⟨T,a,f,_,tr,dt,as',fy,inj⟩ := ja_earlier_number_l via []
  have ay := ((ht a).mp as').1
  haveₛ⟨g,gy,code⟩ := ja_restrict_injection_l Z lb.1 ly fy dy ay inj (tr D dt)
  have defW : Ra_s1_subset_d I ω c X D W := by
    refine ⟨u,n,F,r,b,s,p,i,ha,bw,fn,px,iw,fun x => (ra_cut_iff_l.mp cap x).trans ?_⟩
    exact and_congr_right fun xd => (read x).trans (and_iff_right (ty D dy x xd))
  haveₛ⟨Q,qx,qa,dec⟩ := proj.image_separation_l Z hw oa lx hs cl as'
    (ja_value_trans_l K lx a (yx _ ay)) (yx _ gy) code defW
  exact ja_preimage_mem_l Z lb.1 ly gy (power a as' Q qx qa) dec

theoremₛ Ra_pr1_d.diagram_l (px : M.mem p X) :
    ∃ E e S, Rnm_diagram_d k Y X B p E ∧ Ra_closed_d E Y ∧ Spred_d I e Y E S := by
  obtainₛ E,diag := ⟪w ∈ Y | Rnm_cell_d(X,B,p,w)⟫
  have defE := Rnm_diagram_d.s1_l Z hw hs (ja_value_trans_l K lx) yx px diag
  haveₛ⟨j,_,jw⟩ := hw.1.1
  have jy := ((ht j).mp (ja_pr1_omega_l Z hw oa lx proj _ jw)).1
  haveₛ⟨e,S,dst⟩ := spred_exists_l I Z ⟨j,jy⟩ (fun z h => ((diag z).mp h).1)
  exact ⟨E,e,S,diag,(fillₛ proj.trace_l via []),dst⟩

omit hs cl proj in
/-- 任一纯理论表只要属于大层，且序数实参界低于投射，就能原样降回投射层。 -/
theoremₛ Rth_table_d.lower_l (ds : M.mem d σ) (tab : Rth_table_d k ω c X θ n d p Q)
    (qx : M.mem Q X) : M.mem Q Y := by
  haveₛ⟨δ,db,Z₀,lz,dz⟩ := (ja_limit_l K lb ly d).mp ((ht d).mp ds).1
  haveₛ⟨T,a,f,_,tr,zt,as',fy,inj⟩ := ja_earlier_number_l Z hw lb ly ht (ja_value_mem_l K db lz ly)
  have low := tab.bounded_l Z hw (ja_value_closed_l K (lb.1.mem db) lz).1
    (ja_nat_subset_l Z hw lz dz) (ja_value_trans_l K lz d dz)
  haveₛ⟨E,ex,ea,dec⟩ := ja_compress_subset_l Z oa lx (yx _ ((ht a).mp as').1)
    (yx _ fy) inj qx (fun z h => tr Z₀ zt _ (low _ h))
  exact ja_preimage_mem_l Z lb.1 ly fy (power _ as' E ex ea) dec

omit hs cl in
/-- 第一主码在自己的投射层上可截取，包括投射等于原高度的情形。 -/
theoremₛ Ra_pr1_d.master_closed_l (src : Spred_d I c X A R) (ws : M.mem ω σ)
    (px) (tab : Ra_mc_d k ω c X σ p Q) : Ra_closed_d Q Y := by
  haveₛ⟨e,zero,_⟩ := hw.1.1
  have big : Rth_table_d k ω c X σ e σ p Q := .inl ⟨zero,tab⟩
  apply big.closed_on_l Z hw proj.1 lb ly ht proj.1
  intro a at'
  haveₛ⟨T,low⟩ := ra_mc_exists_l Z (c := c) (C := X) (ρ := a) (p := p) hw
  haveₛ tx := proj.all_tables_l via [ja_value_closed_l K oa lx, rs_cut_l Z src (ja_value_trans_l K lx)]
  have small : Rth_table_d k ω c X σ e a p T := .inl ⟨zero,low⟩
  exact ⟨T,small.lower_l Z hw oa lx lb ly ht yx power at' tx,small⟩

end YesMetaZFC.SetTheory.InnerModel
