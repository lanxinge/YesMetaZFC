import YesMetaZFC.SetTheory.LargeCardinal.Extender.CountableEvaluation
import YesMetaZFC.SetTheory.CountableSelection

/-! # 为可数参数图选取全部代表

先覆盖给定图的值域，再加入已有的同步名字。使用的是背景模型内的
可数选择，保留原来的每个名字。
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable {ω X Y c e R S j d d' γ γ' f f' g g' P P' i x y a b r δ : M.Domain}
variable {A V n z t h H D D' F F' q p u v w : M.Domain}
variable {α β η χ μ m u' v' w' E E' B B' C J L Q s T c' r : M.Domain}
variable {U W G N ξ ζ Q' Y' T' X' V' W' H' U' A' a' b' x' y' i' m' n' k' : M.Domain}
variable {ρ σ τ γ₀ Y₀ S₀ W₀ D₀ U₀ A₀ X₀ V₀ H₀ d₀ b₀ j₀ : M.Domain}
variable {J' r' ζ' π κ ν θ τ' h' L' N' ι G' T₀ α' δ' C' R' p' q' : M.Domain}
variable {E₀ q₀ r₀ t₀ t₁ y₀ y₁ z₀ z₁ x₀ x₁ p₀ p₁ q₁ C₀ C₁ r₁ e₀ e₁ G₀ G₁ J₀ J₁ : M.Domain}

theoremₛ ew_representatives_l (hw : M.IsOmega ω) (dc : Dc_d I ω)
    (col : Wc_map_d G R Y J) (fn : M.IsSetFunctionFromTo I j U Y)
    (small : M.CardinalLessOrEqual I U ω) (ag : M.MemberSubset A G)
    (aw : M.CardinalLessOrEqual I A ω) :
    ∃ D, M.MemberSubset A D ∧ M.MemberSubset D G ∧ M.CardinalLessOrEqual I D ω ∧
      Ew_represents_d J j D := by
  obtainₛ W,add := ⟪U ∪ G⟫
  obtainₛ P,rel,read := ⟪x,p ∈ W | ∃ y, rd_entry0_sat_l(x,y,j) ∧ rd_entry0_sat_l(p,y,J)⟫ using I
  obtain_dep ⟨L,fl,pick⟩ := dc_uniformize_countable_l Z hw dc small (Y := G) (R := P) (by
    intro x xu
    obtain_dep ⟨y,yy,xy⟩ := fn.2.2 x xu
    obtain_dep ⟨p,pg,py⟩ := col.onto y yy
    exact ⟨p,pg,(read x p).mpr ⟨(add x).mpr (.inl xu),(add p).mpr (.inr pg),y,xy,py⟩⟩)
  obtainₛ B,ran := ⟪ranₛ(L)⟫ via (fn0_function_l k fl)
  have bw := ZF.range_size_l I Z (hw.isOrdinal k) small (fn0_function_l k fl) ran
  have bg : M.MemberSubset B G := fun p h => ((ran p).mp h).elim fun _ e => (fl.bound_l e).2
  obtainₛ D,union := ⟪A ∪ B⟫
  refine ⟨D,fun p h => (union p).mpr (.inl h),fun p h => ((union p).mp h).elim (ag p) (bg p),
    ZF.countable_union_two_l I Z hw aw bw union,?_⟩
  intro x y xy
  obtain_dep ⟨p,_,xp⟩ := fl.2.1 x (fn.input_mem_of_pairMember xy)
  obtain_dep ⟨_,_,v,xv,pv⟩ := (read x p).mp (pick x p xp)
  exact ⟨p,(union p).mpr (.inr ((ran p).mpr ⟨x,xp⟩)),fn.1.2 x v y xv xy ▸ pv⟩

end YesMetaZFC.SetTheory.LargeCardinal
