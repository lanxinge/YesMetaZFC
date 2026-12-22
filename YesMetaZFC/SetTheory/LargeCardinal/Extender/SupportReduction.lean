import YesMetaZFC.SetTheory.LargeCardinal.Extender.SupportInterpretation
import YesMetaZFC.SetTheory.LargeCardinal.Extender.SupportDifference

/-! # 低层名字的前驱仍有低层代表

对取值几乎处处属于 C 的名字，只在越界处改值。所得函数是低层集合
dⁿ × C 的子集，故由幂集一致性收回低层。整个论证在坍塌以前完成。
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
variable {π κ ν θ τ' h' L' N' ι G' T₀ α' δ' C' R' p' q' : M.Domain}
variable {E₀ q₀ r₀ t₀ t₁ y₀ y₁ z₀ z₁ x₀ x₁ p₀ p₁ q₁ C₀ C₁ r₁ e₀ e₁ G₀ G₁ J₀ J₁ : M.Domain}

variable (hw : M.IsOmega ω) (ob : M.IsOrdinal b) (lv : InnerModel.Ja_value_d P b V)
    (agree : Ra_agree_d d V X) (src : Eg_source_d ω d X) (base : Ew_source_d k ω d ζ X F)
include hw ob lv agree src base

theoremₛ Ew_node_d.reduce_l (np : Ew_node_d ω d ζ X p) (cv : M.mem C V)
    (large : Ew_big_d ω d ζ F (fun e => ∀ x, Ew_value_d d ζ p e x → M.mem x C)) :
    ∃ q, Ew_node_d ω d ζ V q ∧ Ew_cmp_d true ω d ζ F p q := by
  obtain_dep ⟨e,fe,hit⟩ := large.point_l Z base
  obtain_dep ⟨x,_,px,_⟩ := np.value_l k fe
  have low := ja_generated_source_l Z hw ob lv agree.index
  obtain_dep ⟨n,a,f,pt,nw,inj,fx,fun'⟩ := np
  obtain_dep ⟨D,dv,sp⟩ := low.space n nw
  obtain_dep ⟨g,gx,gn,keep⟩ := src.retarget_l Z nw sp (agree.sub _ cv) ⟨x,hit x px⟩
    fx (fun'.at_l Z.1 sp)
  obtain_dep ⟨B,bv,prod⟩ := ja_prod_l k low.closed dv cv
  have gv := agree.subset_l k low.closed src.closed bv gx (by
    intro r rg
    obtain_dep ⟨t,td,y,yc,tag⟩ := gn.1 r rg
    exact (prod r).mpr ⟨t,td,y,yc,tag⟩)
  obtain_dep ⟨q,qt⟩ := pc_triple_exists_l k n a g
  have nq : Ew_node_d ω d ζ V q :=
    ⟨n,a,g,qt,nw,inj,gv,D,sp,gn.mono_target_l (low.transitive _ cv)⟩
  refine ⟨q,nq,(ew_cmp_iff_l true).mpr (large.mono_l fun u hu h y z py qz => ?_)⟩
  obtain_dep ⟨t,ct,ty⟩ := (Ew_value_d.read_l pt).mp py
  exact nq.unique_l k hu ((Ew_value_d.read_l qt).mpr
    ⟨t,ct,keep t ((sp t).mpr ct.1) y (h y py) ty⟩) qz

theoremₛ Ew_node_d.below_l (np : Ew_node_d ω d ζ X p) (nq : Ew_node_d ω d ζ V q)
    (pq : Ew_cmp_d false ω d ζ F p q) :
    ∃ r, Ew_node_d ω d ζ V r ∧ Ew_cmp_d true ω d ζ F p r := by
  obtain_dep ⟨n,a,f,tag,name⟩ := nq
  obtain_dep ⟨C,cv,tc,fc⟩ := ja_transitive_enclosure_l Z lv name.2.2.1
  refine np.reduce_l Z hw ob lv agree src base cv (((ew_cmp_iff_l false).mp pq).mono_l ?_)
  intro e fe h x px
  obtain_dep ⟨t,ct⟩ := cp0_exists_l k name.2.1.1 fe
  obtain_dep ⟨D,sp,fn⟩ := (name.bound_l tc fc).2.2.2
  obtain_dep ⟨y,yc,ty⟩ := fn.2.1 t ((sp t).mpr ct.1)
  exact tc _ yc _ (h x y px ((Ew_value_d.read_l tag).mpr ⟨t,ct,ty⟩))

end YesMetaZFC.SetTheory.LargeCardinal
