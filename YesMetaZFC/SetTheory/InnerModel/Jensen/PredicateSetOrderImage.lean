import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateCofinalImage
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateOrderSegment

/-! # 由构造谓词截面的传递保持规范序

规范序的局部证书只查询微层上的截面。自嵌入若传递这些查询，
规范序中的每个元素都不晚于它的像。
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

/-- 沿 j 正向传递截面证书。A、B 可以在相应论域之外。 -/
def Ra_cut_map_d (A B j : M.Domain) : Prop :=
  ∀ ⦃x y u v⦄, Rd_entry_d x u j → Rd_entry_d y v j → Ra_cut_d A x y → Ra_cut_d B u v

variable (emb : Ra_delta_map_d k X Y j)
include emb

theoremₛ Ra_delta_map_d.cut_map_l (ab : Rd_entry_d A B j) : Ra_cut_map_d A B j := by
  intro x y u v xu yv cut
  transferₛ from cut via emb.delta using [ab,xu,yv,ra_cut_delta_l] reading ra_cut_sat_l

theoremₛ Ra_delta_map_d.order_l (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (ob : M.IsOrdinal β) (ly : Ja_value_d B β Y)
    (og : M.IsOrdinal γ) (ol : Ra_order_value_d A γ X L)
    (od : M.IsOrdinal δ) (or' : Ra_order_value_d B δ Y R)
    (ab : Ra_cut_map_d A B j) (xu : Rd_entry_d x u j) (yv : Rd_entry_d y v j)
    (xy : Rd_entry_d x y L) : Rd_entry_d u v R := by
  haveₛ⟨a,T,tx,S,ot,lt,yt⟩ := ja_order_cover_l Z oa lx (emb.inject.1.input_mem_of_pairMember yv)
  obtain ⟨b,p,U,D,cut,cert⟩ := (ja_order_seg_cert_l Z oa lx tx (fun _ _ => Iff.rfl)).mpr ⟨a,ot,lt⟩
  have sx := (cert.2.1.mem_l M (ja_value_trans_l K lx) p.property).2
  haveₛ⟨T',ty,tt⟩ := emb.inject.1.2.2 T tx
  haveₛ⟨S',sy,ss⟩ := emb.inject.1.2.2 S sx
  haveₛ⟨b',by',bb⟩ := emb.inject.1.2.2 b.val b.property
  haveₛ⟨p',py,pp⟩ := emb.inject.1.2.2 p.val p.property
  haveₛ⟨V,vy,uv⟩ := emb.inject.1.2.2 U.val U.property
  haveₛ⟨D',dy,dd⟩ := emb.inject.1.2.2 D.val D.property
  have cap := ab uv dd cut
  have check : Ra_osc_d D' b' p' V T' S' := by
    transferₛ from cert via emb.delta using [dd,bb,pp,uv,tt,ss,k,ra_osc_delta_l] reading ra_osc_sat_l
  haveₛ⟨b₀,o₀,lt'⟩ := (ja_order_seg_cert_l Z ob ly ty (fun _ _ => Iff.rfl)).mp
    ⟨⟨b',by'⟩,⟨p',py⟩,⟨V,vy⟩,⟨D',dy⟩,cap,check⟩
  obtain ⟨xt,edge⟩ := ((ra_order_inside_l K ot og lt ol tx).2 x y yt).mp xy
  have vt : M.mem v T' := by transferₛ from yt via emb.delta using [yv,tt] reading Formula.satisfies_mem_iff
  have ut : M.mem u T' := by transferₛ from xt via emb.delta using [xu,tt] reading Formula.satisfies_mem_iff
  have old : Rd_entry_d u v S' := by
    transferₛ from edge via emb.delta using [xu,yv,ss,rd_entry0_delta_l] reading rd_entry0_sat_l
  exact ((ra_order_inside_l K o₀ od lt' or' ty).2 u v vt).mpr ⟨ut,old⟩

omit emb in
theoremₛ Ra_delta_map_d.nondecreasing_l (oa lx og ol)
    (self : Ra_delta_map_d k X X j) (aa : Ra_cut_map_d A A j) (xy : Rd_entry_d x y j) :
    x = y ∨ Rd_entry_d x y L := by
  have wo := (ra_order_coherence_l K og ol).2.1
  have xx := self.inject.1.input_mem_of_pairMember xy
  have yx := self.inject.1.output_mem_of_pairMember xy
  rcases wo.linear.2.2 x xx y yx with eq | lt | gt
  · exact .inl (Z.1.eq_of_same_members x y eq)
  · exact .inr lt
  exfalso
  obtainₛ D,read := ⟪a ∈ X | ∃ b ∈ X, rd_entry0_sat_l(a,b,j) ∧ rd_entry0_sat_l(b,a,L)⟫
  haveₛ⟨a,ad,least⟩ := wo.least D (fun z h => ((read z).mp h).1)
    ⟨x,(read x).mpr ⟨xx,y,yx,xy,gt⟩⟩
  haveₛ⟨ax,b,bx,ab,ba⟩ := (read a).mp ad
  haveₛ⟨v,vx,bv⟩ := self.inject.1.2.2 b bx
  have vb := self.order_l Z oa lx oa lx og ol og ol aa bv ab ba
  rcases (least b ((read _).mpr ⟨bx,v,vx,bv,vb⟩)).imp_left (Z.1.eq_of_same_members a b) with rfl | lt
  · balance [wo.linear.2.1.1]
  · exact wo.linear.2.1.1 a ax (wo.linear.2.1.2 _ ax _ bx _ ax lt ba)

end YesMetaZFC.SetTheory.InnerModel
