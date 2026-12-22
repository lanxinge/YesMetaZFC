import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateMasterImage
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSecondHull

/-! # 沿逆坍塌读回第二行理论

先在下方载体中取上方投射的序数原像 δ。用壳中真实存在的整表控制
下方可能通过检验的候选表。δ 只表示拉回的截点，计算不需要把它
预先认成下方结构的第一投射。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω c X θ A B D F G H P Q R S T U V W : M.Domain}
variable {a b p q r s t u v w x y z i j m n α β γ δ η κ ξ ρ σ τ ν : M.Domain}
variable {C E L N d f g h l : M.Domain}
variable {e e' x' y' f' g' u' v' p' q' t' r' : M.Domain}
variable {Y O W' L' b' a' : M.Domain}
variable {z' T' u' : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

variable (ob : M.IsOrdinal β) (ly : Ja_value_d B β Y)
    (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (sy : Spred_d I e Y B S) (sx : Spred_d I c X A R)
    (emb : Spred_s1map_d I e S c R j sy.1 sx.1)
include ly lx sy sx emb

theoremₛ Spred_s1map_d.ordinal_cut_l (os : M.IsOrdinal σ) :
    ∃ δ, M.IsOrdinal δ ∧ M.MemberSubset δ Y ∧
      ∀ b' b, Rd_entry_d b' b j → (M.mem b' δ ↔ M.mem b σ) := by
  have ty := ja_value_trans_l K ly
  have tx := ja_value_trans_l K lx
  have m := emb.s0_l I
  obtainₛ δ,read := ⟪y ∈ Y | ∃ x ∈ σ, rd_entry0_sat_l(y,x,j)⟫
  have mem {y x} (yx : Rd_entry_d y x j) : M.mem y δ ↔ M.mem x σ := by
    refine (read y).trans ⟨?_,fun h => ⟨emb.inject.1.input_mem_of_pairMember yx,x,h,yx⟩⟩
    rintro ⟨_,z,zs,yz⟩
    exact emb.inject.1.1.2 y z x yz yx ▸ zs
  refine ⟨δ,KP.ordinal_of_transitive_l k ?_ ?_,fun y h => ((read y).mp h).1,fun _ _ h => mem h⟩
  · intro y yd v vy
    obtain_dep ⟨yy,x,xs,yx⟩ := (read y).mp yd
    obtain_dep ⟨u,_,vu⟩ := emb.inject.1.2.2 v (ty y yy v vy)
    exact (mem vu).mpr (os.transitive x xs u ((m.mem_l k sy sx vu yx).mp vy))
  · intro y yd
    obtain_dep ⟨_,x,xs,yx⟩ := (read y).mp yd
    exact (m.ordinal_l k sy sx ty tx yx).mpr (os.mem xs)

theoremₛ Spred_s1map_d.quad_iff_l (pp : Rd_entry_d p' p j) (bb : Rd_entry_d b' b j)
    (qq : Rd_entry_d q' q j) (tt : Rd_entry_d T' T j) (uu : Rd_entry_d u' u j) :
    Rd_quad_d u' p' b' q' T' ↔ Rd_quad_d u p b q T := by
  let η (p b q T u : M.Domain) : Env M 5 := ⟨fun i => [p,b,q,T,u].get i,fun _ => u⟩
  let φ : Formula 1 5 := se_quad_m (.bound 4) (.bound 0) (.bound 1) (.bound 2) (.bound 3)
  have sat p b q T u : Formula.satisfies (η p b q T u) φ ↔ Rd_quad_d u p b q T :=
    (se_quad_sat_l Z.1 _ (.bound 4) (.bound 0) (.bound 1) (.bound 2) (.bound 3)).trans se_quad_l
  have point : ∀ i, Rd_entry_d ((η p' b' q' T' u').bound i) ((η p b q T u).bound i) j :=
    Fin.cases pp (Fin.cases bb (Fin.cases qq (Fin.cases tt (Fin.cases uu (fun i => i.elim0)))))
  exact (sat ..).symm.trans (((emb.s0_l I).base_l I k sy sx (ja_value_trans_l K ly)
    (ja_value_trans_l K lx) (se_quad_delta_l ..) (by simp -implicitDefEqProofs) _ _ point).trans (sat ..))

variable (hw : M.IsOmega ω) (bij : M.IsSetBijectionFromTo I j Y H)
    (base : Rth_base_d k ω c X θ D) (ref : Rth_reflect_d k ω c A X D σ a p t H)
include ob oa hw bij base ref

/-- 下方的候选表若正确，与壳中实际表的原像相等，因此其像恰是上方的完整表。 -/
theoremₛ Rth_reflect_d.table_iff_l (bs : M.mem b σ) (bb : Rd_entry_d b' b j)
    (qq : Rd_entry_d q' q j) (tt : Rd_entry_d T' T j) :
    Ra_mc_d k ω e Y b' q' T' ↔ Rth_at_d D b q T := by
  have down {W W'} (ww : Rd_entry_d W' W j) (line : Rth_at_d D b q W) :
      Ra_mc_d k ω e Y b' q' W' :=
    emb.mc_preimage_l Z hw ob ly oa lx sy sx (ja_value_closed_l K ob ly)
      (ja_value_closed_l K oa lx) bb qq ww (base.read_l.mp line).2.2.2
  refine ⟨fun tab => ?_,down tt⟩
  obtain_dep ⟨W,wh,line⟩ := ref.records b bs (bij.1.1.output_mem_of_pairMember bb)
    q (bij.1.1.output_mem_of_pairMember qq)
  obtain_dep ⟨W',_,ww⟩ := bij.2 _ wh
  obtain rfl := tab.unique_l k (down ww line)
  exact bij.1.1.1.2 _ _ _ ww tt ▸ line

variable (l : M.Models KP) in
set_predicate Rth_cut_row_d / rth_cut_row_m (ω e Y δ a p z) in M using l,l.1 :=
  ⟪∃ b ∈ δ, ∃ q ∈ Y, ∃ T ∈ Y, Ra_mc_d(ω,e,Y,b,q,T) ∧
    ∃ u ∈ Y, Se_quad_d(u,p,b,q,T) ∧ Ra_mc_row_d(ω,e,Y,a,u,z)⟫

theoremₛ Rth_reflect_d.pull_l (os : M.IsOrdinal σ) (aa : Rd_entry_d a' a j)
    (tab : Rth_positive_d k ω c X D σ a p t) :
    ∃ δ p', M.IsOrdinal δ ∧ M.MemberSubset δ Y ∧ Rd_entry_d p' p j ∧
      ∀ z' z, Rd_entry_d z' z j → (M.mem z t ↔ Rth_cut_row_d k ω e Y δ a' p' z') := by
  have cy := ja_value_closed_l K ob ly
  have cx := ja_value_closed_l K oa lx
  obtain_dep ⟨δ,od,dy,cut⟩ := emb.ordinal_cut_l Z ly lx sy sx os
  obtain_dep ⟨p',_,pp⟩ := bij.2 p ref.param
  refine ⟨δ,p',od,dy,pp,?_⟩
  intro z' z zz
  constructor
  · intro zt
    obtain_dep ⟨b,bs,bh,q,qh,T,th,line,u,pack,row⟩ := ref.success z zt
    obtain_dep ⟨b',_,bb⟩ := bij.2 b bh
    obtain_dep ⟨q',qy,qq⟩ := bij.2 q qh
    obtain_dep ⟨T',ty,tt⟩ := bij.2 T th
    obtain_dep ⟨u',uy,uu⟩ := bij.2 u (pack.closed_l k ref.rud ref.param bh qh th)
    have small := (ref.table_iff_l Z ob ly oa lx sy sx emb hw bij base bs bb qq tt).mpr line
    exact ⟨b',(cut _ _ bb).mpr bs,q',qy,T',ty,small,u',uy,
      se_quad_l.mpr ((emb.quad_iff_l Z ly lx sy sx pp bb qq tt uu).mpr pack),
      (emb.mc_row_l Z hw ob ly oa lx sy sx cy cx aa uu zz).mpr row⟩
  · rintro ⟨b',bd,q',qy,T',ty,small,u',uy,pack,row⟩
    obtain_dep ⟨b,_,bb⟩ := emb.inject.1.2.2 b' (dy _ bd)
    obtain_dep ⟨q,qx,qq⟩ := emb.inject.1.2.2 q' qy
    obtain_dep ⟨T,tx,tt⟩ := emb.inject.1.2.2 T' ty
    obtain_dep ⟨u,_,uu⟩ := emb.inject.1.2.2 u' uy
    have bs := (cut _ _ bb).mp bd
    have line := (ref.table_iff_l Z ob ly oa lx sy sx emb hw bij base bs bb qq tt).mp small
    exact (tab z).mpr ⟨b,bs,q,qx,T,tx,line,u,
      (emb.quad_iff_l Z ly lx sy sx pp bb qq tt uu).mp (se_quad_l.mp pack),
      (emb.mc_row_l Z hw ob ly oa lx sy sx cy cx aa uu zz).mp row⟩

end YesMetaZFC.SetTheory.InnerModel
