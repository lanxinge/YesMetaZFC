import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateParameterSequences
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicatePureRecoding
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateLevelSize

/-! # 有限参数中加入低序数时的整表存在性
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X c R j P x y b r δ A n z t h D p u v w α η : M.Domain}
variable {m B Q s T U W ξ ρ θ K C Z₀ z' : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (ht : Ra_height_d θ X) (hs : Spred_d I c X B R) (wx : M.mem ω X)
    (lev : Rth_level_d k ω c X θ n D ρ)
include Z hw oa lx ht hs wx lev

/-- 设 ξ 上关于 y 的整表在层中。向其有限参数加入任意 δ < ξ，
新整表仍在该层。ξ 可以是后继，查询也允许含内部非标准长度的赋值。 -/
theoremₛ Rth_level_d.adjoin_l (hit : Rth_at_d D ξ y T) (da : M.mem δ ξ)
    (px : M.mem p X) (add : Rp_add_d p y δ) :
    ∃ t, M.mem t X ∧ Rth_at_d D ξ p t := by
  have ot := (ht.nonempty_limit_l Z oa lx wx).1
  have tx : M.MemberSubset θ X := fun _ h => ((ht _).mp h).1
  have tr := ja_value_trans_l K lx
  have cl := (ja_value_closed_l K oa lx).1
  haveₛ⟨it,yx,Tx,_⟩ := (lev.entry_l Z hw ot).mp hit
  have ix := tx _ it
  have oi := ot.mem it
  have dx := tr _ ix _ da
  haveₛ⟨t,tab⟩ := lev.table_l Z hw ξ p
  suffices inside : M.mem t X from ⟨t,inside,(lev.entry_l Z hw ot).mpr ⟨it,px,inside,tab⟩⟩
  by_cases ne : ∃ z, M.mem z t
  case neg =>
    exact cl .diff T T T Tx Tx Tx t fun z =>
      iff_of_false (fun h => ne ⟨z,h⟩) (fun h => h.2 h.1)
  haveₛ⟨o,transport,supply⟩ := tab.transport_l Z hw ot tx lev tr cl px yx hit
  haveₛ⟨v,vx,rows⟩ := supply ne
  -- 有限实参列从旧表取得，语法和编译证书全在高度 ω 的层中。
  haveₛ⟨W,wx',tw,Tw⟩ := ja_transitive_enclosure_l Z lx Tx
  have cover m s (mw : M.mem m ω) (fn : M.IsSetFunctionFromTo I s m ξ) :=
    rp_sequences_l Z hw hs tr (tr _ ix) da vx Tw tw rows mw fn
  haveₛ⟨b,U,ba,ux,lu,hu⟩ := ja_en_prefix_layer_l Z hw oa lx (hw.isLimitOrdinal k) wx
  have ob := oa.mem ba
  have tu := ja_value_trans_l K lu
  have cu := (ja_value_closed_l K ob lu).1
  have wu : M.MemberSubset ω U := fun _ h => ((hu _).mp h).1
  haveₛ⟨φ,spec⟩ := rp_reader_l Z tr hs o
  haveₛ⟨C,cx,sheet⟩ := ja_src_table_l Z oa lx ux tu cu φ
  have read z z' (move : Rp_move_d k U W ω C ξ δ z z') : M.mem z t ↔ M.mem z' T := by
    refine transport z z' fun u v uX vX tail =>
      move.read_l Z hw wu sheet tu tr hs spec (tr _ ix) da uX vX (Rp_lift_d.shift_l (o := o) k oi ?_)
    cases o
    · obtain ⟨rfl,rfl⟩ := tail
      exact add
    haveₛ⟨w,yw,pw⟩ := tail
    exact rp_lift_l.mpr ⟨p,y,w,pw,yw,add⟩
  haveₛ⟨P,pX,prod⟩ := ja_prod_l k cl wx wx'
  haveₛ⟨Z₀,zX,box⟩ := ja_prod_l k cl ix pX
  let ψ : Delta0UnarySchema 7 := {
    code := closedₛ set! (z T U W ω C ξ δ) ⟪∃ r ∈ T, ⌜rp_move_m⌝ₚ(U,W,ω,C,ξ,δ,z,r)⟫
    delta0 := deltaₛ .existsMem _ (rp_move_delta_l ..) }
  let η := envₛ[T,U,W,ω,C,ξ,δ]
  have sat z : ψ.toUnarySchema.denote η z ↔ ∃ z', M.mem z' T ∧ Rp_move_d k U W ω C ξ δ z z' := by
    simp only [ψ,schema_read,Formula.satisfies_existsMem_iff,rp_move_sat_l k]
    rfl
  haveₛ⟨Q,qx,cut⟩ := ja_separation_l Z oa lx zX ψ η (by rowₛ)
  suffices eq : t = Q from eq.symm ▸ qx
  refine Z.1.eq_of_same_members t Q fun z => (Iff.trans ?_ (cut z).symm)
  constructor
  · intro zt
    haveₛ⟨u,row⟩ := tab.leaf_l zt
    haveₛ⟨z',move⟩ := rp_move_l Z hw wu sheet ob lu cover δ row
    haveₛ⟨x,xa,j,jw,s,sw,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,⟨r,js,xr⟩,_⟩ := id move
    exact ⟨(box z).mpr ⟨x,xa,r,(prod r).mpr ⟨j,jw,s,sw,js⟩,xr⟩,(sat z).mpr ⟨z',(read _ _ move).mp zt,move⟩⟩
  rintro ⟨_,yes⟩
  haveₛ⟨z',zt,move⟩ := (sat _).mp yes
  exact (read _ _ move).mpr zt

end YesMetaZFC.SetTheory.InnerModel
