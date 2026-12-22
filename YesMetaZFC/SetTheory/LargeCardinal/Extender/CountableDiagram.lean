import YesMetaZFC.SetTheory.LargeCardinal.Extender.CountableRecord
import YesMetaZFC.SetTheory.LargeCardinal.Extender.CountableRealization

/-! # 可数名字集的有限基图

用 D 的四次幂作为全体检验的指标。三元运算连同结果正好四个位置。
对任意一张满足这些检验的赋值，全部名字的求值同时保持有限基和基数。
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

variable (l : M.Models KP) in
set_predicate Ew_read_d / ew_read_m (d ζ X P Y Q J w e) in M using l,l.1 :=
  ⟪∀ p q r s, Rd_quad_d(w,p,q,r,s) → ∀ a b c h,
    rd_entry0_sat_l(p,a,J) → rd_entry0_sat_l(q,b,J) → rd_entry0_sat_l(r,c,J) → rd_entry0_sat_l(s,h,J) →
    ∀ x y z t, Ew_value_d(d,ζ,p,e,x) → Ew_value_d(d,ζ,q,e,y) → Ew_value_d(d,ζ,r,e,z) →
      Ew_value_d(d,ζ,s,e,t) → Ra_record_d(X,P,Y,Q,a,b,c,h,x,y,z,t)⟫

def Ew_diagram_d (d ζ X P Y Q J D e : M.Domain) : Prop :=
  Fn0_d ζ d e ∧ ∀ p q r s, M.mem p D → M.mem q D → M.mem r D → M.mem s D →
    ∀ a b c h, Rd_entry_d p a J → Rd_entry_d q b J → Rd_entry_d r c J → Rd_entry_d s h J →
    ∀ x y z t, Ew_value_d d ζ p e x → Ew_value_d d ζ q e y → Ew_value_d d ζ r e z →
      Ew_value_d d ζ s e t → Ra_record_d X P Y Q a b c h x y z t

variable (hw : M.IsOmega ω) (ob : M.IsOrdinal β) (lx : InnerModel.Ja_value_d A β X)
    (dx : M.mem d X) (base : Ew_source_d k ω d ζ X F)
include hw ob lx dx base
variable (raw : Ew_raw_d ω d ζ X F G R) (col : Wc_map_d G R Y J)
include raw col
variable (diag : Ew_diag_d d ζ J j) (fin : Ra_fin_map_d k X P Y Q j)
    (co : Ra_cofinal_d Y j) (cl : Ra_closed_d P X)
include diag fin co cl
variable (acc : Ra_acceptable_d k A β)
include acc

theoremₛ Ew_raw_d.diagram_l (dg : M.MemberSubset D G) (size : M.CardinalLessOrEqual I D ω) :
    ∃ U R, M.CardinalLessOrEqual I U ω ∧ ((∃ p, M.mem p D) → ∃ w, M.mem w U) ∧
      (∀ w, M.mem w U → Ew_big_d ω d ζ F (fun e => Rd_entry_d w e R)) ∧
      ∀ e, Fn0_d ζ d e → (∀ w, M.mem w U → Rd_entry_d w e R) → Ew_diagram_d d ζ X P Y Q J D e := by
  obtainₛ B,b := ⟪D ×ₖ D⟫
  obtainₛ T,t := ⟪D ×ₖ B⟫
  obtainₛ U,u := ⟪D ×ₖ T⟫
  have sw := ZF.countable_product_l I Z hw size
    (ZF.countable_product_l I Z hw size (ZF.countable_product_l I Z hw size size b) t) u
  obtainₛ E,space := ⟪ζ ⟶ d⟫ using I
  obtainₛ W,add := ⟪U ∪ E⟫
  obtainₛ L,rel,read := ⟪w,e ∈ W | Ew_read_d(d,ζ,X,P,Y,Q,J,w,e)⟫ using I
  refine ⟨U,L,sw,?_,?_,?_⟩
  · rintro ⟨p,pd⟩
    obtain_dep ⟨z,pp⟩ := I.total p p
    obtain_dep ⟨v,pz⟩ := I.total p z
    obtain_dep ⟨w,pv⟩ := I.total p v
    exact ⟨w,(u w).mpr ⟨p,pd,v,(t v).mpr ⟨p,pd,z,(b z).mpr ⟨p,pd,p,pd,pp⟩,pz⟩,pv⟩⟩
  · intro w wu
    obtain_dep ⟨p,pd,v,vt,tag⟩ := (u w).mp wu
    obtain_dep ⟨q,qd,y,yb,mid⟩ := (t v).mp vt
    obtain_dep ⟨r,rd,s,sd,rs⟩ := (b y).mp yb
    have code : Rd_quad_d w p q r s := ⟨y,rs,v,mid,tag⟩
    obtain_dep ⟨a,_,pa⟩ := col.function.2.1 p (dg _ pd)
    obtain_dep ⟨c,_,qc⟩ := col.function.2.1 q (dg _ qd)
    obtain_dep ⟨z,_,rz⟩ := col.function.2.1 r (dg _ rd)
    obtain_dep ⟨h,_,sh⟩ := col.function.2.1 s (dg _ sd)
    have hit := raw.record_l Z hw ob lx dx base col diag fin co cl acc pa qc rz sh
    refine hit.mono_l fun e fe ok => (read w e).mpr
      ⟨(add w).mpr (.inl wu),(add e).mpr (.inr ((space e).mpr (fn0_function_l k fe))),?_⟩
    intro p' q' r' s' quad a' c' z' h' pa' qc' rz' sh'
    obtain ⟨rfl,rfl,rfl,rfl⟩ := code.unique_l quad
    have fn := fn0_function_l k col.function
    obtain rfl := fn.1.2 p _ _ pa pa'
    obtain rfl := fn.1.2 q _ _ qc qc'
    obtain rfl := fn.1.2 r _ _ rz rz'
    obtain rfl := fn.1.2 s _ _ sh sh'
    exact ok
  · intro e fe all
    refine ⟨fe,fun p q r s pd qd rd sd => ?_⟩
    obtain_dep ⟨z,rs⟩ := I.total r s
    obtain_dep ⟨v,mid⟩ := I.total q z
    obtain_dep ⟨w,tag⟩ := I.total p v
    have wu := (u w).mpr ⟨p,pd,v,(t v).mpr ⟨q,qd,z,(b z).mpr ⟨r,rd,s,sd,rs⟩,mid⟩,tag⟩
    exact ((read w e).mp (all w wu)).2.2 p q r s ⟨z,rs,v,mid,tag⟩

end YesMetaZFC.SetTheory.LargeCardinal
