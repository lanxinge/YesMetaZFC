import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateNamedTheory

/-! # 第二行理论在第一投射层上的投影

以 ⟨b,w,T⟩ 为见证，其中 w 是实际高参数 q 的单值名字。
候选表 T 和见证本身都可以位于投射层。对记录的准确性和矩阵分别取迹，
再按第二个坐标合并两个条件。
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

include Z in
theoremₛ Ra_closed_d.restrict_output_l (ob : M.IsOrdinal β) (ly : Ja_value_d A β Y)
    (ch : Ra_closed_d H Y) (cg : Ra_closed_d G Y) :
    ∃ W, Ra_closed_d W Y ∧ ∀ z v, M.mem z Y → M.mem v Y →
      (Rd_entry_d z v W ↔ M.mem v G ∧ Rd_entry_d z v H) := by
  obtainₛ W,read := ⟪w ∈ Y | w ∈ H ∧ ∃ z ∈ Y, ∃ v ∈ Y, kpair0_sat_l(w,z,v) ∧ v ∈ G⟫
  refine ⟨W,⟨ch.1,?_⟩,?_⟩
  · intro D dy Q cap
    obtain_dep ⟨V,vy,tv,dv⟩ := ja_transitive_enclosure_l Z ly dy
    have ty := ja_value_trans_l K ly
    obtain_dep ⟨P,ph⟩ := ra_cut_exists_l k H V
    obtain_dep ⟨R,rg⟩ := ra_cut_exists_l k G V
    let φ : Delta0UnarySchema 3 := {
      code := closedₛ .conj (.mem .newest (.bound 2))
        (Formula.existsMem (.bound 1) (Formula.existsMem (.bound 4)
          (kpair0_m (.bound 2) (.bound 1) .newest)))
      delta0 := deltaₛ .conj (.mem ..) (.existsMem _ (.existsMem _ (kpair0_delta_l ..))) }
    let η : Env M 3 := ⟨Fin.cases V (Fin.cases P (fun _ => R)),fun _ => Y⟩
    have sat w : φ.denote η w ↔ M.mem w P ∧ ∃ z, M.mem z V ∧ ∃ v, M.mem v R ∧ KPair_d M w z v := by
      simp only [φ,schema_read,Formula.satisfies_conj_iff,Formula.satisfies_mem_iff,
        Formula.satisfies_existsMem_iff,kpair0_sat_l Z.1]
      rfl
    obtain_dep ⟨T,ty',sep⟩ := ja_separation_l Z ob ly dy φ η
      (Fin.cases vy (Fin.cases (ch.2 _ vy _ ph) (fun _ => cg.2 _ vy _ rg)))
    have eq : Q = T := by
      refine Z.1.eq_of_same_members Q T fun w => (ra_cut_iff_l.mp cap w).trans (Iff.trans ?_ (sep w).symm)
      refine and_congr_right fun wd => (read w).trans (Iff.trans ?_ (sat w).symm)
      have wv := tv D dv w wd
      constructor
      · rintro ⟨_,wh,z,_,v,_,tag,vg⟩
        obtain ⟨zv,vv⟩ := tag.mem_l M tv wv
        exact ⟨(ra_cut_iff_l.mp ph w).mpr ⟨wv,wh⟩,z,zv,v,(ra_cut_iff_l.mp rg v).mpr ⟨vv,vg⟩,tag⟩
      · rintro ⟨wp,z,zv,v,vr,tag⟩
        have ⟨vv,vg⟩ := (ra_cut_iff_l.mp rg v).mp vr
        exact ⟨ty _ vy _ wv,((ra_cut_iff_l.mp ph w).mp wp).2,z,ty _ vy _ zv,v,ty _ vy _ vv,tag,vg⟩
    exact eq.symm ▸ ty'
  · intro z v zy vy
    constructor
    · rintro ⟨w,tag,ww⟩
      obtain_dep ⟨_,wh,_,_,_,_,pair,vg⟩ := (read w).mp ww
      exact ⟨(kpair_injective_l M pair tag).2 ▸ vg,w,tag,wh⟩
    · rintro ⟨vg,w,tag,wh⟩
      exact ⟨w,tag,(read w).mpr ⟨ch.1 .opair z v z zy vy zy w (rd_opair_value_l Z.1 tag),
        wh,z,zy,v,vy,tag,vg⟩⟩

/-- 参数 s 负责生成 X，参数 p 属于待查询的理论，二者彼此独立。 -/
theoremₛ Rth_positive_d.named_l (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (hs : Spred_d I c X B R) (cl : Ra_closed_d B X) (proj : Ra_pr1_d k ω c X σ)
    (lb : M.IsLimitOrdinal β) (ly : Ja_value_d V β Y) (ht : Ra_height_d σ Y)
    (yx : M.MemberSubset Y X)
    (power : ∀ r, M.mem r σ → ∀ W, M.mem W X → M.MemberSubset W r → M.mem W Y)
    (sx : M.mem s X) (gen : Ra_r1_gen_d k ω c X σ s)
    (st : M.MemberSubset σ θ) (base : Rth_base_d k ω c X θ D)
    (ax : M.mem a X) (px : M.mem p X) (tab : Rth_positive_d k ω c X D σ a p t) :
    ∃ G W, Ra_closed_d G Y ∧ (∀ r, M.mem r G ↔ M.mem r Y ∧ Rnm_record_d k ω c X B Y s r) ∧
      Ra_closed_d W Y ∧ (∀ z, M.mem z Y → (M.mem z t ↔ ∃ v, M.mem v Y ∧ Rd_entry_d z v W)) ∧
      ∀ z v, M.mem z Y → M.mem v Y → Rd_entry_d z v W →
        ∃ b w T, Rd_triple_d v b w T ∧ M.mem b σ ∧ M.mem T Y ∧
          ∃ q, M.mem q X ∧ Rnm_name_d k X B s w q ∧ Rth_at_d D b q T ∧
            ∃ u, Rd_quad_d u p b q T ∧ Ra_mc_row_d k ω c X a u z := by
  have tx := ja_value_trans_l K lx
  have sy : M.MemberSubset σ Y := fun b h => ((ht b).mp h).1
  obtain_dep ⟨e,zero,_⟩ := hw.1.1
  have wy : M.MemberSubset ω Y := fun i iw => sy _ (ja_pr1_omega_l Z hw oa lx proj _ iw)
  obtain_dep ⟨E,_,_,diag,ce,_⟩ := proj.diagram_l Z hw oa lx hs cl lb ly ht yx power sx
  obtain_dep ⟨P,cp,query⟩ := proj.jobs_l Z hw oa lx hs cl lb ly ht yx power sx ax px false
  obtain_dep ⟨G,cg,record⟩ := diag.records_l Z hw tx lb ly yx query ce cp
  obtain_dep ⟨H,ch,job⟩ := proj.jobs_l Z hw oa lx hs cl lb ly ht yx power sx ax px true
  obtain_dep ⟨W,cw,read⟩ := ch.restrict_output_l Z lb.1 ly cg
  have back : ∀ z v, M.mem z Y → M.mem v Y → Rd_entry_d z v W →
        ∃ b w T, Rd_triple_d v b w T ∧ M.mem b σ ∧ M.mem T Y ∧
          ∃ q, M.mem q X ∧ Rnm_name_d k X B s w q ∧ Rth_at_d D b q T ∧
            ∃ u, Rd_quad_d u p b q T ∧ Ra_mc_row_d k ω c X a u z := by
    intro z v zy vy zv
    obtain_dep ⟨vg,x,pair,xh⟩ := (read z v zy vy).mp zv
    obtain_dep ⟨_,b,by',w,_,T,tY,tag,ob,q,qx,name,readT⟩ := (record v).mp vg
    have bs := (ht b).mpr ⟨by',ob⟩
    have tX := yx T tY
    have line := base.read_l.mpr ⟨st _ bs,qx,tX,readT⟩
    obtain ⟨xy,hit⟩ := (job x).mp xh
    exact ⟨b,w,T,tag,bs,tY,q,qx,name,line,(name.matrix_l tx cl.1 ax px qx (yx _ xy) pair tag).mp hit⟩
  refine ⟨G,W,cg,record,cw,?_,back⟩
  intro z zy
  rw [tab z]
  constructor
  · rintro ⟨b,bs,q,qx,T,tX,line,mat⟩
    have readT := (base.read_l.mp line).2.2.2
    have low : Rth_table_d k ω c X θ e b q T := .inl ⟨zero,readT⟩
    have tY := low.lower_l Z hw oa lx lb ly ht yx power bs tX
    have by' := sy b bs
    obtain_dep ⟨w,wy',name⟩ := gen.names_l Z hw oa lx hs cl ce.1 wy sy yx sx qx
    obtain_dep ⟨v,tag⟩ := pc_triple_exists_l k b w T
    have vy := ce.1 .triple b w T by' wy' tY v (rd_triple_value_l Z.1 tag)
    have vg := (record _).mpr ⟨vy,b,by',w,wy',T,tY,tag,proj.1.mem bs,q,qx,name,readT⟩
    obtain_dep ⟨x,xy,pair⟩ := ce.1.pair_l k zy vy
    have xh := (job x).mpr ⟨xy,(name.matrix_l tx cl.1 ax px qx (yx x xy) pair tag).mpr mat⟩
    exact ⟨v,vy,(read z v zy vy).mpr ⟨vg,x,pair,xh⟩⟩
  · rintro ⟨v,vy,zv⟩
    obtain_dep ⟨b,_,T,_,bs,ty,q,qx,_,line,hit⟩ := back z v zy vy zv
    exact ⟨b,bs,q,qx,T,yx _ ty,line,hit⟩

end YesMetaZFC.SetTheory.InnerModel
