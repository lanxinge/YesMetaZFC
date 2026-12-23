import YesMetaZFC.SetTheory.LargeCardinal.Extender.SupportLowCollapse
import YesMetaZFC.SetTheory.LargeCardinal.Extender.SupportReduction
import YesMetaZFC.SetTheory.LargeCardinal.Extender.SupportEmbedding

/-! # 全商坍塌图在低层的限制

低层的所有前驱已有低层代表，故限制图的值域传递，限制图仍满足
坍塌方程。由图的唯一性，所有低层名字的值都等于原导出嵌入中的值。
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

section
variable (hw : M.IsOmega ω) (ob : M.IsOrdinal b) (lv : InnerModel.Ja_value_d P b V)
    (dv : M.mem d V) (vx : M.MemberSubset V X) (va : M.MemberSubset V A)
    (sections : ∀ f, M.mem f A → Ra_closed_d f V)
    (base : Ew_source_d k ω d ζ H F) (sep : Ew_separates_d ω d ζ A X F)
    (raw : Ew_raw_d ω d ζ A X F G R) (col : Wc_map_d G R Y J)
include hw ob lv dv vx va sections base sep raw col

theoremₛ Ew_raw_d.restriction_l (low : Ew_raw_d ω d ζ V V F G₀ R') :
    ∃ U L, Wc_map_d G₀ R' U L ∧ ∀ p x, Rd_entry_d p x L ↔ M.mem p G₀ ∧ Rd_entry_d p x J := by
  have src := ja_generated_source_l Z hw ob lv dv
  have sub : M.MemberSubset G₀ G := fun p h =>
    (raw.node p).mpr (((low.node p).mp h).enlarge_l va vx)
  obtainₛ L,res := ⟪J ↾ G₀⟫ using I
  have fn := res.isSetFunctionFromTo (fn0_function_l k col.function) sub
  obtainₛ U,ran := ⟪ranₛ(L)⟫ via fn
  have onto x (xu : M.mem x U) : ∃ p, M.mem p G₀ ∧ Rd_entry_d p x L := by
    haveₛ⟨p,px⟩ := (ran x).mp xu
    exact ⟨p,fn.input_mem_of_pairMember px,px⟩
  have equation p (pg : M.mem p G₀) x (px : Rd_entry_d p x L) y :
      M.mem y x ↔ ∃ q, M.mem q G₀ ∧ Rd_entry_d q p R' ∧ Rd_entry_d q y L := by
    have a := ((res.2 p x).mp px).2
    constructor
    · intro yx
      haveₛ⟨r,rg,rp,ry⟩ := ((col.graph_l.2 p x a).2.2 y).mp yx
      have nr := (raw.node r).mp rg
      have cmp := ((raw.edge r p).mp rp).2.2
      haveₛ⟨q,nq,eq⟩ := nr.below_l Z src sections base lv ((low.node p).mp pg) cmp
      have qg := (low.node _).mpr nq
      haveₛ⟨z,_,qz⟩ := col.function.2.1 q (sub _ qg)
      obtain rfl := (raw.equal_l Z hw base sep col ry qz).mpr eq
      exact ⟨q,qg,(low.edge q p).mpr ⟨qg,pg,nr.left_l Z eq base hw cmp⟩,(res.2 q y).mpr ⟨qg,qz⟩⟩
    · rintro ⟨q,_,qp,qy⟩
      exact (raw.member_l Z hw base sep col ((res.2 q y).mp qy).2 a).mpr
        ((low.edge q p).mp qp).2.2
  refine ⟨U,L,⟨?_,(fn0_of_function_l k fn).retarget_l (fun p x px => (ran x).mpr ⟨p,px⟩),
    onto,fun p pg x _ px y _ => equation p pg x px y⟩,res.2⟩
  intro x xu y yx
  haveₛ⟨p,pg,px⟩ := onto x xu
  haveₛ⟨q,_,_,qy⟩ := (equation p pg x px y).mp yx
  exact (ran y).mpr ⟨q,qy⟩

end

theoremₛ Ew_raw_d.low_l (hw : M.IsOmega ω) (ob : M.IsOrdinal b) (lv : InnerModel.Ja_value_d P b V)
    (agree : Ra_agree_d d V X) (oa : M.IsOrdinal β) (lx : InnerModel.Ja_value_d A β X)
    (base : Ew_source_d k ω d ζ X F) (raw : Ew_raw_d ω d ζ X X F G R) (col : Wc_map_d G R Y J)
    (map : Ra_delta_map_d k V W π) (dz : Rd_entry_d d ζ π)
    (old : Ew_source_d k ω d ζ V F) (trace : Eg_trace_d ω d ζ V π F)
    (np : Eg_word_d ω V d ζ V p) : Rd_entry_d p x J ↔ Eg_denote_d ω V π d ζ V p x := by
  haveₛ⟨G₀,R',low⟩ := ew_raw_l Z hw d ζ V V F
  have sec := agree.sections_l Z (ja_value_closed_l K ob lv).1 (ja_value_closed_l K oa lx).1
  have sep := ew_zero_separates_l Z hw oa lx (agree.sub _ agree.index) base
  haveₛ⟨U,L,r,res⟩ := raw.restriction_l Z hw ob lv agree.index agree.sub agree.sub sec base sep col low
  haveₛ⟨T,H,_,h,read⟩ := low.interpret_l via [agree.small]
  obtain rfl := r.graph_unique_l Z h
  exact ((res p x).trans (and_iff_right ((low.node p).mpr np))).symm.trans (read p x)

end YesMetaZFC.SetTheory.LargeCardinal
