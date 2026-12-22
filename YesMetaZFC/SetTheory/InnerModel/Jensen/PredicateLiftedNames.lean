import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateTaggedWitnesses
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateReductDiagrams

/-! # 从投射层的见证壳提升到原载体

给定投射层中的一批名字 K，取它们在原层中的全部单值结果 H。
先把“名字的值恰好在投射层”这类查询也放进低壳的闭包条件。
于是 H 在投射层上的迹恰好是 K。高层的规范 Skolem 取值本身也是单值存在式。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω c X θ A B D F G H P Q R S T U V W : M.Domain}
variable {a b p q r s t u v w x y z i j m n α β γ δ η κ ξ ρ σ τ ν : M.Domain}
variable {C E L N d f g h l : M.Domain}
variable {e e' x' y' f' g' u' v' p' q' t' r' : M.Domain}
variable {Y O W' L' b' a' : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

variable (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (hs : Spred_d I c X B R) (cl : Ra_closed_d B X)
local_alias "N₀" => smdl_structure_l I (R := R) hs.1.2.1
include hw oa lx hs cl

theoremₛ Ra_pr1_d.low_values_l (proj : Ra_pr1_d k ω c X σ)
    (lb : M.IsLimitOrdinal β) (ly : Ja_value_d V β Y) (ht : Ra_height_d σ Y)
    (yx : M.MemberSubset Y X)
    (power : ∀ r, M.mem r σ → ∀ W, M.mem W X → M.MemberSubset W r → M.mem W Y)
    (sx : M.mem s X) :
    ∃ F, Ra_closed_d F Y ∧ ∀ v, M.mem v F ↔ M.mem v Y ∧
      ∃ w, M.mem w Y ∧ ∃ y, M.mem y Y ∧ KPair_d M v w y ∧ Rnm_value_d k X B s w y := by
  have tr := ja_value_trans_l K lx
  have ty := ja_value_trans_l K ly
  obtain ⟨φ,pr,hc,val⟩ := rnm_value_formula_l Z hs tr
  let g : Formula 1 4 := kpair0_m (.bound 2) (.bound 1) .newest
  let arg : Fin 3 → Term 4 := fun j => .bound (([1,0,3] : List (Fin 4)).get j)
  have dg : g.IsDelta0 := kpair0_delta_l ..
  have cg : g.FreeClosed := kpair0_m_freeClosed _ _ _ rfl rfl rfl
  obtain ⟨ψ,hψ,cψ,test⟩ := pr_s1_guard_l (.pure dg) (pr_base_closed_l g cg) (pr.bind_l arg)
    ((Definitional.Formula.freeClosed_bind_iff_of_closed arg (fun _ => rfl) φ).mpr hc)
  let η : Env N₀ 1 := ⟨fun _ => ⟨s,sx⟩,fun _ => ⟨s,sx⟩⟩
  obtain_dep ⟨u,n,G,r,i,b,t,ha,iw,bw,fn,query⟩ := pr_s1_query_l Z hw hs tr (fun _ h => h) sx
    (p := .existsE (.existsE ψ)) (.existsE (.existsE hψ)) cψ η (fun _ => sx)
  obtainₛ F,cut := ⟪v ∈ Y | Ssk_wit_d(ω,c,X,s,u,i,t,v)⟫ using I
  have defF : Ra_s1_subset_d I ω c X Y F := ⟨u,n,G,r,b,t,s,i,ha,bw,fn,sx,iw,cut⟩
  refine ⟨F,proj.trace_l Z hw oa lx hs cl lb ly ht yx power defF,?_⟩
  intro v
  refine (cut v).trans (and_congr_right fun vy => ?_)
  let x : N₀.Domain := ⟨v,yx _ vy⟩
  have row (w y : N₀.Domain) :
      Formula.satisfies (((η.push x).push w).push y) ψ ↔
        KPair_d M v w.val y.val ∧ Rnm_value_d k X B s w.val y.val := by
    let ξ := ((η.push x).push w).push y
    exact (test ξ).trans (and_congr
      ((pr_base_sat_l I k hs tr ξ g dg).trans (kpair0_sat_l Z.1 _ (.bound 2) (.bound 1) .newest))
      ((Formula.satisfies_bind_closed_l ⟨φ,hc⟩ ξ .newest arg).trans (val _)))
  apply (query x).trans
  simp only [Formula.satisfies_exists_iff]
  constructor
  · rintro ⟨w,y,h⟩
    have ok := (row w y).mp h
    obtain ⟨wy,yy⟩ := ok.1.mem_l M ty vy
    exact ⟨_,wy,_,yy,ok⟩
  · rintro ⟨w,wy,y,yy,ok⟩
    exact ⟨⟨w,yx _ wy⟩,⟨y,yx _ yy⟩,(row ..).mpr ok⟩

omit hw oa lx hs cl in
theoremₛ Rnm_hull_d.low_l {l : M.Models KP} (cy : Rd_closed_d Y) (cv : Rd_closed_d V)
    (vy : M.MemberSubset V Y) (yx : M.MemberSubset Y X)
    (read : ∀ v, M.mem v F ↔ M.mem v Y ∧
      ∃ w, M.mem w Y ∧ ∃ y, M.mem y Y ∧ KPair_d M v w y ∧ Rnm_value_d l X B s w y)
    (seek : Rnm_search_d Y V F) (hull : Rnm_hull_d l X B s V H) (yy : M.mem y Y) :
    M.mem y H ↔ M.mem y V := by
  refine ⟨?_,hull.seed_l cv (fun _ h => yx _ (vy _ h)) y⟩
  intro yh
  obtain_dep ⟨_,w,wv,name⟩ := (hull y).mp yh
  obtain_dep ⟨t,ty,code⟩ := cy.pair_l l (vy _ wv) yy
  have tf := (read _).mpr ⟨ty,w,vy _ wv,y,yy,code,name.1⟩
  obtain_dep ⟨z,zv,r,pair,rf⟩ := Rnm_search_d.edge_l l seek wv yy ty tf code
  obtain_dep ⟨_,_,_,_,_,tag,val⟩ := (read _).mp rf
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M pair tag
  exact name.2 _ (yx _ (vy _ zv)) val ▸ zv

omit hs cl in
theoremₛ Rnm_hull_d.skolem_l (src : Spred_d I c X A R)
    (og : M.IsOrdinal γ) (ord : Ra_order_value_d A γ X L)
    (cv : Rd_closed_d V) (wv : M.MemberSubset ω V) (vx : M.MemberSubset V X)
    (sx : M.mem s X) (hull : Rnm_hull_d k X A s V H) : Ra_sw_closed_d k ω A X L H := by
  have cl := ja_value_closed_l K oa lx
  have ch := hull.rud_l Z hw oa lx src cl cv wv vx sx
  have wh : M.MemberSubset ω H := fun i h => hull.seed_l cv vx _ (wv _ h)
  refine ⟨hull.sub_l,?_⟩
  intro u uh a n F r ha i iw b bw t fn x xx val
  have ah := rd_sformula_mem_l Z hw ch wh ha.1
  have th := rd_finite_seq_mem_l Z hw ch uh bw fn
  let N₁ := smdl_structure_l I (R := R) src.1.2.1
  let η : Env N₁ 4 := ⟨fun j => [⟨u,hull.sub_l _ uh⟩,⟨a,hull.sub_l _ ah⟩,⟨i,hull.sub_l _ (wh _ iw)⟩,
    ⟨t,hull.sub_l _ th⟩].get j,fun _ => ⟨x,xx⟩⟩
  have args : ∀ j, M.mem (η.bound j).val H :=
    Fin.cases uh (Fin.cases ah (Fin.cases (wh i iw) (Fin.cases th (fun j => j.elim0))))
  apply hull.unique_value_l Z hw oa lx src cl cv wv vx sx pr_skw_sigma1_l pr_skw_closed_l η args xx
  intro y
  have read : Formula.satisfies (η.push y) pr_skw_m ↔ Ra_sw_val_d k A X L u a i t y.val :=
    pr_skw_read_l Z oa lx og ord src (fun _ _ => Iff.rfl) _
  exact read.trans ⟨fun h => h.unique_l val (ra_order_coherence_l K og ord).2.1,
    fun eq => eq.symm ▸ val⟩

end YesMetaZFC.SetTheory.InnerModel
