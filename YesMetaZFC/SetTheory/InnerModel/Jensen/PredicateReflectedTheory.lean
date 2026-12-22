import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateLiftedNames
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateNamedProjection

/-! # 高参数壳反射完整理论和成功记录

若低壳能读回高名字的低值，并能对准确表及成功包选见证，
则提升后的壳 H 对低于第一投射的全部理论取值封闭，
且在指定的第二行理论为真的每个低输入上包含实际的成功见证。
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
    (lb : M.IsLimitOrdinal β) (ly : Ja_value_d A β Y) (ht : Ra_height_d σ Y)
    (yx : M.MemberSubset Y X)
    (power : ∀ r, M.mem r σ → ∀ W, M.mem W X → M.MemberSubset W r → M.mem W Y)
    (base : Rth_base_d k ω c X θ D)
    (hull : Rnm_hull_d k X A s V H)
    (low : ∀ y, M.mem y Y → (M.mem y H ↔ M.mem y V))
include hw oa lx lb ly ht yx power base hull low

theoremₛ Rnm_hull_d.records_l (os : M.IsOrdinal σ) (all : ∀ b, M.mem b σ → Rth_full_d X D b)
    (record : ∀ r, M.mem r G ↔ M.mem r Y ∧ Rnm_record_d k ω c X A Y s r)
    (seek : Rnm_search_d Y V G) (vy : M.MemberSubset V Y)
    (bs : M.mem b σ) (bh : M.mem b H) (qh : M.mem q H) :
    ∃ T, M.mem T H ∧ Rth_at_d D b q T := by
  have by' := ((ht b).mp bs).1
  have bv := (low b by').mp bh
  obtain_dep ⟨qx,w,wv,name⟩ := (hull q).mp qh
  obtain_dep ⟨T,tx,line⟩ := all b bs q qx
  have ⟨_,_,_,tab⟩ := base.read_l.mp line
  obtain_dep ⟨e,zero,_⟩ := hw.1.1
  have code : Rth_table_d k ω c X θ e b q T := .inl ⟨zero,tab⟩
  have ty := code.lower_l Z hw oa lx lb ly ht yx power bs tx
  obtain_dep ⟨r,tag⟩ := pc_triple_exists_l k b w T
  have ry := (ja_value_closed_l K lb.1 ly).1 .triple b w T by' (vy _ wv) ty r (rd_triple_value_l Z.1 tag)
  have rg := (record r).mpr ⟨ry,b,by',w,vy _ wv,T,ty,tag,os.mem bs,q,qx,name,tab⟩
  obtain_dep ⟨T',tv,u,ug,triple⟩ := Rnm_search_d.triple_l k seek bv wv ty ry rg tag
  obtain_dep ⟨_,_,_,_,_,_,_,other,_,q',qx',name',tab'⟩ := (record u).mp ug
  obtain ⟨rfl,rfl,rfl⟩ := triple.unique_l other
  obtain rfl := name.unique_l qx' name'
  obtain rfl := tab.unique_l k tab'
  exact ⟨T,(low T ty).mpr tv,line⟩

omit hw oa lx lb ly ht yx power base low in
theoremₛ Rnm_hull_d.success_l (cy : Rd_closed_d Y) (vy : M.MemberSubset V Y)
    (vh : M.MemberSubset V H)
    (sy : Spred_d I e Y E S) (tr : M.TransitiveSet Y)
    (wit : Rnm_witnesses_d k Y S V sy.1.2.1) (seek : Rnm_search_d Y V W)
    (read : ∀ z, M.mem z Y → (M.mem z t ↔ ∃ v, M.mem v Y ∧ Rd_entry_d z v W))
    (back : ∀ z v, M.mem z Y → M.mem v Y → Rd_entry_d z v W →
      ∃ b w T, Rd_triple_d v b w T ∧ M.mem b σ ∧ M.mem T Y ∧
        ∃ q, M.mem q X ∧ Rnm_name_d k X A s w q ∧ Rth_at_d D b q T ∧
          ∃ u, Rd_quad_d u p b q T ∧ Ra_mc_row_d k ω c X a u z)
    (zv : M.mem z V) (zt : M.mem z t) :
    ∃ b, M.mem b σ ∧ M.mem b H ∧ ∃ q, M.mem q H ∧ ∃ T, M.mem T H ∧ Rth_at_d D b q T ∧
      ∃ u, Rd_quad_d u p b q T ∧ Ra_mc_row_d k ω c X a u z := by
  have zy := vy _ zv
  obtain_dep ⟨v,vY,x,pair,xw⟩ := (read z zy).mp zt
  have xy := cy .opair z v z zy vY zy x (rd_opair_value_l Z.1 pair)
  obtain_dep ⟨r,rv,zr⟩ := Rnm_search_d.edge_l k seek zv vY xy xw pair
  obtain_dep ⟨b,w,T,⟨u,wt,bu⟩,bs,_,q,qx,name,line,hit⟩ := back z r zy (vy _ rv) zr
  obtain ⟨bv,uv⟩ := Rnm_witnesses_d.pair_l Z sy tr vy wit rv bu
  obtain ⟨wv,tv⟩ := Rnm_witnesses_d.pair_l Z sy tr vy wit uv wt
  exact ⟨b,bs,vh _ bv,q,(hull q).mpr ⟨qx,w,wv,name⟩,T,vh _ tv,line,hit⟩

end YesMetaZFC.SetTheory.InnerModel
