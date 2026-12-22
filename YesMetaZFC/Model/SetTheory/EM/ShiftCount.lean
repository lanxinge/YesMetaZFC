import YesMetaZFC.Model.SetTheory.EM.ShiftTerms
import YesMetaZFC.SetTheory.InnerModel.Rudimentary.Tuple
import YesMetaZFC.SetTheory.Card.PartialImage
import YesMetaZFC.SetTheory.Card.FiniteSequenceCountable

/-! # 指定一组指标后的有限支撑计数

一个有限元表示由根函数、元数和指标列唯一求值。只计算实际有值的代码，
无需为不合法代码指定默认项，也无需选择表示。
-/

namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel Ideal
universe u
variable {M : Structure.{u}} {ω κ θ X N B W R H S x p : M.Domain} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

private set_predicate Fs_apply_d / fs_apply_m (θ X N v x) in M using Z.1 :=
  ⟪∃ F n r s P, rd_triple0_sat_l(v,F,n,r) ∧ Fn0_d(n,θ,r) ∧ Cp0_d(n,θ,θ,r,N,s) ∧
    Fn0_d(P,X,F) ∧ rd_entry0_sat_l(s,x,F)⟫

include Z

private theoremₛ fs_apply_unique_l {v y} (fn : Fn0_d θ θ N)
    (a : Fs_apply_d θ X N v x) (b : Fs_apply_d θ X N v y) : x = y := by
  obtain_dep ⟨F,n,r,s,P,tag,fr,rs,h,sx⟩ := a
  obtain_dep ⟨G,m,t,u,Q,tag',_,tu,_,uy⟩ := b
  obtain ⟨rfl,rfl,rfl⟩ := tag.unique_l tag'
  obtain rfl := cp0_unique_l Z.1 fr fn rs tu
  exact (fn0_function_l k h).1.2 _ _ _ sx uy

theoremₛ fs_term_bound_l (hw : M.IsOmega ω) (inf : M.IsInfiniteCardinal I ω κ)
    (fn : Fn0_d θ θ N) (base : M.CardinalLessOrEqual I B κ) (small : M.CardinalLessOrEqual I W κ) :
    ∃ C, M.CardinalLessOrEqual I C κ ∧ ∀ x, M.mem x C ↔
      ∃ p, M.MemberSubset p W ∧ Fs_term_d Z ω θ X N B x p := by
  obtain_dep ⟨L,seq⟩ := ZF.fseq_space_exists_l I Z hw W
  obtainₛ D,prod := ⟪ω × L⟫ using I
  obtainₛ A,sq := ⟪B × D⟫ using I
  have size := ZF.infinite_product_l I Z hw inf base
    (ZF.infinite_product_l I Z hw inf inf.2 (ZF.fseq_bound_l I Z hw inf small seq) prod) sq
  obtainₛ C,t := ⟪x ∈ X | ∃ p, p ⊆ W ∧ Fs_term_d(ω,θ,X,N,B,x,p)⟫ using I
  have read x : M.mem x C ↔ ∃ p, M.MemberSubset p W ∧ Fs_term_d Z ω θ X N B x p :=
    (t x).trans ⟨And.right,fun h => ⟨h.elim fun _ a => (a.2.bounds_l Z hw).1,h⟩⟩
  obtainₛ U,u := ⟪A ∪ C⟫
  obtainₛ G,_rel,graph := ⟪v,x ∈ U | Fs_apply_d(θ,X,N,v,x)⟫ using I
  refine ⟨C,ZF.partial_image_l I Z inf.1.1 size (R := G) ?_ ?_,read⟩
  · exact fun v _ x y _ _ vx vy =>
      fs_apply_unique_l Z fn ((graph v x).mp vx).2.2 ((graph v y).mp vy).2.2
  intro x xc
  obtain_dep ⟨p,pw,n,nw,r,s,P,F,fb,fr,ran,rs,_,funct,sx⟩ := (read x).mp xc
  have rl := (seq r).mpr ⟨n,nw,fn0_function_l k
    (fr.retarget_l (C := W) fun i v iv => pw v ((ran v).mpr ⟨i,iv⟩))⟩
  obtain_dep ⟨d,nr⟩ := I.total n r
  obtain_dep ⟨v,fd⟩ := I.total F d
  have va := (sq v).mpr ⟨F,fb,d,(prod d).mpr ⟨n,nw,r,rl,nr⟩,fd⟩
  exact ⟨v,va,(graph v x).mpr ⟨(u v).mpr (.inl va),(u x).mpr (.inr xc),F,n,r,s,P,⟨d,nr,fd⟩,
    fr,rs,funct,sx⟩⟩

end YesMetaZFC.SetTheory.Internal
