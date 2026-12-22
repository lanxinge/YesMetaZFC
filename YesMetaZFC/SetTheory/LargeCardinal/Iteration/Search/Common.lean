import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.Evaluation

/-! # 两枝在共同节点的逐名一致性

落在某一较早共同节点的像中的名字由过渡方程直接处理。
在生成源只检验标记值和固定低段。
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S j d d' γ γ' f f' g g' P P' i x y a b r δ : M.Domain}
variable {A V n z t h H D D' F F' q p u v w : M.Domain}
variable {α β η χ μ u' v' w' E E' B B' C J L Q s T c' : M.Domain}
variable {U W G N ξ ζ Q' Y' T' X' V' W' H' U' A' a' b' x' y' i' m' n' k' : M.Domain}
variable {ρ σ τ γ₀ Y₀ S₀ W₀ D₀ U₀ A₀ X₀ V₀ H₀ d₀ b₀ j₀ : M.Domain}
variable {N₀ R₀ B₀ B₁ L₁ π₀ F₀ σ₀ L₀ D₁ j₁ σ₁ J' r' ζ' π κ ν θ τ' h' L' N' ι G' T₀ α' δ' C' R' p' q' : M.Domain}
variable {E₀ q₀ r₀ t₀ t₁ y₀ y₁ z₀ z₁ x₀ x₁ p₀ p₁ q₁ C₀ C₁ r₁ e₀ e₁ G₀ G₁ J₀ J₁ : M.Domain}

open Descriptive
variable {O K D₁' H₁ r₂ P₁ D₁ V₁ X₁ Y₁ : M.Domain}
variable {Φ : List Lr_formula}

set_predicate Itp_same_d / itp_same_m (i w w') in M :=
  ⟪∀ x s a b, kpair0_sat_l(s,i,x) → rd_entry0_sat_l(s,a,w) → rd_entry0_sat_l(s,b,w') →
    Formula.satisfies_extensionalEq_iff_eq(a,b)⟫

variable (left : Itp_eval_d T J O G A Y P Q H B w) (right : Itp_eval_d T J O G A Y P Q H B' w')
include left right

omit right in
theoremₛ Itp_eval_d.mark_l (sa : M.mem s A) (by' : M.mem b Y)
    (mark : Rd_entry_d s b H) : Rd_entry_d s b w := by
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,lim,seg,comp⟩ := left
  exact (comp.entry_l lim.projection seg.iso.function).mpr (seg.mark sa by' mark)

omit right in
theoremₛ Itp_eval_d.same_l (src : Itp_node_d O P i V D) (fn : Fn0_d V Y g)
    (row : Itp_row_d i V w g) (row' : Itp_row_d i V w' g) : Itp_same_d i w w' := by
  intro x s a b tag sa sb
  have xv := (src.domain x).mpr (left.name_l sa tag).2.2.1
  have xa := (row xv tag _).mpr sa
  have xb := (row' xv tag _).mpr sb
  exact fn.2.2 x xv _ (fn.bound_l xa).2 _ (fn.bound_l xb).2 xa xb

theoremₛ Itp_same_d.image_l (k : M.Models KP) (same : Itp_same_d i w w')
    (ij : M.mem i J) (ib : M.mem i B) (ib' : M.mem i B') (at' : Ep_at_d O i x)
    (edge : It_arrow_d G i j x y) (tag : KPair_d M t j y)
    (ta : Rd_entry_d t a w) (tb : Rd_entry_d t b w') : a = b := by
  obtain_dep ⟨s,key⟩ := (kp_pair_l k).total i x
  obtain_dep ⟨u,su⟩ := left.value_l ij ib key at'
  obtain_dep ⟨v,sv⟩ := right.value_l ij ib' key at'
  obtain rfl := same x s u v key su sv
  obtain ⟨jj,jb,ay,_⟩ := left.name_l ta tag
  have jb' := (right.name_l tb tag).2.1
  exact (left.unique_l ta (left.arrow_l jj jb ay key tag edge su)).trans
    (right.unique_l (right.arrow_l jj jb' ay key tag edge sv) tb)

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (hw : M.IsOmega ω) (diag : Itb_tail_d I α T J O G) (maps : Itp_maps_d k J O G P)
    (target : Ra_level_d Q Y) (qy : M.MemberSubset Q Y) (tr : M.TransitiveSet E)
    (gen : Ra_generated_d k ω D V E a)
    (fix : ∀ ⦃j h⦄, M.mem j J → It_map_d G i j h → ∀ x, M.mem x E → Rd_entry_d x x h)
include hw diag maps target qy tr gen fix
variable (ij : M.mem i J) (src : Itp_node_d O P i V D) (av : M.mem a V) (by' : M.mem b Y)
    (tag : KPair_d M s i a) (mark : Rd_entry_d s b H)
include ij src av by' tag mark

theoremₛ Itp_eval_d.root_l (rows : It_rows_d J O G A p h t) :
    M.mem i B ∧ M.mem i B' ∧ Itp_same_d i w w' := by
  have sa := (rows.tags.nodes _).mpr ⟨i,a,ij,tag,(src.domain _).mp av⟩
  have sb := left.mark_l sa by' mark
  have sb' := right.mark_l sa by' mark
  have ib := (left.name_l sb tag).2.1
  have ib' := (right.name_l sb' tag).2.1
  obtain_dep ⟨g,u,r₀⟩ := left.row_l k ij ib src
  obtain_dep ⟨g',v,r₁⟩ := right.row_l k ij ib' src
  obtain rfl := u.agree_l Z hw diag maps target qy tr gen fix v ((r₀ av tag _).mpr sb) ((r₁ av tag _).mpr sb')
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,leg⟩ := u
  exact ⟨ib,ib',left.same_l src leg.graph r₀ r₁⟩

end YesMetaZFC.SetTheory.LargeCardinal
