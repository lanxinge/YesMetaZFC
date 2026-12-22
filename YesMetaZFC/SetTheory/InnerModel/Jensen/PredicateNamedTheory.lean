import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateNamedQueries

/-! # 从低参数名字核对一张高参数理论表

对每条记录 ⟨b,w,T⟩，先在名字图中确定 w 有唯一的值 q。
在包住记录的较早层内，所有可能属于 T₀(b,q) 的条目均可见。
于是用同一个有界检查即可排除多余条目和漏项，且 q 不必在这个较早层里。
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
set_predicate Rnm_record_d / rnm_record_m (ω c X B Y s r) in M using l,l.1 :=
  ⟪∃ b ∈ Y, ∃ w ∈ Y, ∃ T ∈ Y, rd_triple0_sat_l(r,b,w,T) ∧ KP.ord0_sat_l(b) ∧
    ∃ q ∈ X, Rnm_name_d(X,B,s,w,q) ∧ Ra_mc_d(ω,c,X,b,q,T)⟫

variable (l : M.Models KP) in
private set_predicate Rnm_check_d / rnm_check_m (V E P i j r) in M using l,l.1 :=
  ⟪∃ b ∈ V, ∃ w ∈ V, ∃ T ∈ V, rd_triple0_sat_l(r,b,w,T) ∧ KP.ord0_sat_l(b) ∧
    (∃ u ∈ E, rd_triple0_sat_l(u,i,w,w)) ∧ ¬ (∃ u ∈ E, rd_triple0_sat_l(u,j,w,w)) ∧
    ∀ z ∈ V, z ∈ T ↔ ∃ u ∈ P, rd_triple0_sat_l(u,b,w,z)⟫

private theoremₛ rnm_check_delta_l {d} (V E P i j r : Term d) :
    (rnm_check_m V E P i j r).IsDelta0 :=
  .existsMem _ (.existsMem _ (.existsMem _ (.conj (rd_triple0_delta_l ..) (.conj (KP.ord0_delta_l ..)
    (.conj (.existsMem _ (rd_triple0_delta_l ..)) (.conj (.neg (.existsMem _ (rd_triple0_delta_l ..)))
      (.forallMem _ (.iff (.mem ..) (.existsMem _ (rd_triple0_delta_l ..))))))))))

private theoremₛ rnm_answer_local_l (l : M.Models KP) (cv : Rd_closed_d V) (cut : Ra_cut_d E V G)
    (iv : M.mem i V) (wv : M.mem w V) : Rnm_answer_d E i w w ↔ Rnm_answer_d G i w w := by
  exact ⟨fun ⟨u,ue,tag⟩ => ⟨u,(ra_cut_iff_l.mp cut u).mpr
    ⟨cv .triple i w w iv wv wv u (rd_triple_value_l l.1 tag),ue⟩,tag⟩,
    fun ⟨u,ug,tag⟩ => ⟨u,((ra_cut_iff_l.mp cut u).mp ug).2,tag⟩⟩

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

variable (hw : M.IsOmega ω) (tr : M.TransitiveSet X)
    (lb : M.IsLimitOrdinal β) (ly : Ja_value_d A β Y) (yx : M.MemberSubset Y X)
    (diag : Rnm_diagram_d k Y X B s E)
    (jobs : ∀ u, M.mem u P ↔ M.mem u Y ∧ Rnm_job_d k ω c X B s false a p u)
include hw tr lb ly yx diag jobs

private theoremₛ rnm_check_l (db : M.mem δ β) (lv : Ja_value_d A δ V)
    (rv : M.mem r V) (cap : Ra_cut_d E V G) (cut : Ra_cut_d P V F)
    (iv : M.mem i V) (zero : Num_d 0 i) (jv : M.mem j V) (one : Num_d 1 j) :
    Rnm_record_d k ω c X B Y s r ↔ Rnm_check_d V G F i j r := by
  have tv := ja_value_trans_l K lv
  have cv := (ja_value_closed_l K (lb.1.mem db) lv).1
  have cy := (ja_value_closed_l K lb.1 ly).1
  have vy := ja_value_trans_l K ly _ (ja_value_mem_l K db lv ly)
  have domain {w} (wv : M.mem w V) :
      (Rnm_answer_d G i w w ∧ ¬ Rnm_answer_d G j w w) ↔
        ∃ q, M.mem q X ∧ Rnm_name_d k X B s w q := by
    rw [← rnm_answer_local_l k cv cap iv wv,← rnm_answer_local_l k cv cap jv wv]
    exact diag.domain_l cy yx (vy _ iv) zero (vy _ jv) one (vy _ wv)
  have line {b w q T} (bv : M.mem b V) (wv : M.mem w V) (qx : M.mem q X) (name : Rnm_name_d k X B s w q)
      (tab : Ra_mc_d k ω c X b q T) (z) (zv : M.mem z V) :
      M.mem z T ↔ ∃ u, M.mem u F ∧ Rd_triple_d u b w z := by
    constructor
    · intro zt
      obtain_dep ⟨u,tag⟩ := pc_triple_exists_l k b w z
      have uv := cv .triple b w z bv wv zv u (rd_triple_value_l Z.1 tag)
      have uy := vy u uv
      have up := (jobs u).mpr ⟨uy,(name.table_l tr qx (yx _ uy) tag).mpr ((tab _).mp zt)⟩
      exact ⟨u,(ra_cut_iff_l.mp cut u).mpr ⟨uv,up⟩,tag⟩
    · rintro ⟨u,uf,tag⟩
      have ⟨uy,hit⟩ := (jobs u).mp ((ra_cut_iff_l.mp cut u).mp uf).2
      exact (tab z).mpr ((name.table_l tr qx (yx u uy) tag).mp hit)
  constructor
  · rintro ⟨b,_,w,_,T,_,tag,ob,q,qx,name,tab⟩
    have ⟨u,wt,bu⟩ := tag
    obtain ⟨bv,uv⟩ := bu.mem_l M tv rv
    obtain ⟨wv,tt⟩ := wt.mem_l M tv uv
    have ⟨valid,unique⟩ := (domain wv).mpr ⟨q,qx,name⟩
    exact ⟨b,bv,w,wv,T,tt,tag,ob,valid,unique,line bv wv qx name tab⟩
  · rintro ⟨b,bv,w,wv,T,tt,tag,ob,valid,unique,test⟩
    obtain_dep ⟨q,qx,name⟩ := (domain wv).mp ⟨valid,unique⟩
    obtain_dep ⟨Q,tab⟩ := ra_mc_exists_l Z (c := c) (C := X) (ρ := b) (p := q) hw
    have low : Rth_table_d k ω c X b i b q Q := .inl ⟨zero,tab⟩
    have all := low.bounded_l Z hw cv (ja_nat_subset_l Z hw lv rv) (tv b bv)
    have read := line bv wv qx name tab
    have eq : T = Q := Z.1.eq_of_same_members T Q fun z =>
      ⟨fun zt => (read z (tv _ tt _ zt)).mpr ((test z (tv _ tt _ zt)).mp zt),
        fun zq => (test z (all z zq)).mpr ((read z (all z zq)).mp zq)⟩
    exact ⟨b,vy _ bv,w,vy _ wv,T,vy _ tt,tag,ob,q,qx,name,eq.symm ▸ tab⟩

/-- 整张准确记录图在投射层上可截取。只对名字查询和原子图各取一次截面。 -/
theoremₛ Rnm_diagram_d.records_l (ce : Ra_closed_d E Y) (cp : Ra_closed_d P Y) :
    ∃ G, Ra_closed_d G Y ∧ ∀ r, M.mem r G ↔ M.mem r Y ∧ Rnm_record_d k ω c X B Y s r := by
  obtainₛ G,read := ⟪r ∈ Y | Rnm_record_d(ω,c,X,B,Y,s,r)⟫
  refine ⟨G,⟨ce.1,?_⟩,read⟩
  intro D dy Q cap
  obtain_dep ⟨δ,db,V,lv,dv⟩ := (ja_limit_l K lb ly D).mp dy
  have vy := ja_value_mem_l K db lv ly
  have tv := ja_value_trans_l K lv
  have ty := ja_value_trans_l K ly
  have cv := (ja_value_closed_l K (lb.1.mem db) lv).1
  obtain_dep ⟨i,iv,zero⟩ := cv.numeral_l k dv 0
  obtain_dep ⟨j,jv,one⟩ := cv.numeral_l k dv 1
  obtain_dep ⟨L,ec⟩ := ra_cut_exists_l k E V
  obtain_dep ⟨F,fc⟩ := ra_cut_exists_l k P V
  have lly := ce.2 _ vy _ ec
  have fy := cp.2 _ vy _ fc
  let φ : Delta0UnarySchema 5 := {
    code := closedₛ rnm_check_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) .newest
    delta0 := deltaₛ rnm_check_delta_l .. }
  let η : Env M 5 := ⟨fun t => [V,L,F,i,j].get t,fun _ => Y⟩
  have sat r : φ.denote η r ↔ Rnm_check_d V L F i j r := readₛ rnm_check_sat_l k ..
  obtain_dep ⟨W,wy,sep⟩ := ja_separation_l Z lb.1 ly dy φ η
    (Fin.cases vy (Fin.cases lly (Fin.cases fy (Fin.cases (ty _ vy _ iv)
      (Fin.cases (ty _ vy _ jv) (fun t => t.elim0))))))
  have eq : Q = W := by
    refine Z.1.eq_of_same_members Q W fun r => (ra_cut_iff_l.mp cap r).trans (Iff.trans ?_ (sep r).symm)
    refine and_congr_right fun rd => (read r).trans ((and_iff_right (ty D dy _ rd)).trans ?_)
    exact (rnm_check_l Z hw tr lb ly yx diag jobs db lv (tv D dv _ rd) ec fc iv zero jv one).trans (sat r).symm
  exact eq.symm ▸ wy

end YesMetaZFC.SetTheory.InnerModel
