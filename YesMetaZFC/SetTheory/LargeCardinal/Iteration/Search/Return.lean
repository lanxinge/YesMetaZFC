import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.Criterion
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.Local
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.Projection

/-! # 迭代树中的唯一候选枝属于可数坍塌

对指定指标和任意传递目标层，在整个关系商上检查向下封闭初段。
允许另外规定必须落入初段的名字、个别取值和一元谓词。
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
variable {O K D₁' H₁ r₂ : M.Domain}
variable {Φ : List Lr_formula}

variable (k : M.Models KP) (tr : M.TransitiveSet N)
    (ne : Nonempty {x // M.mem x N}) (l : (rt_model_l N ne).Models KP)
local_alias "I" => kp_pair_l k
include k tr l
variable (solve : Lr_choices_d N)
    (diag : Itb_tail_d I α T J O G)
    (al : M.mem α N) (tn : M.mem T N) (jn : M.mem J N) (on : M.mem O N) (gn : M.mem G N)
include solve diag al tn jn on gn

theoremₛ itb_search_l :
    ∃ A p h t, M.mem A N ∧ It_rows_d J O G A p h t ∧
      ∀ {Y P Q L H}, M.TransitiveSet Y → M.mem Y N → M.mem P N → M.mem Q N → M.mem L N → M.mem H N →
        ∃ W, M.mem W N ∧ ∀ i, M.mem i W ↔ ∃ B, Itb_match_d α T J O G A Y P Q L H B ∧ M.mem i B := by
  obtain_dep ⟨A,p,h,t,E,R,an,pn,en,rn,rows,tab⟩ := itb_local_l k tr ne l jn on gn
  have proj := rows.tags.projection.mono_target_l diag.sub
  refine ⟨A,p,h,t,an,rows,?_⟩
  intro Y P Q L H ty yn pa qn ln hn
  obtain_dep ⟨W,wn,read⟩ := itb_branches_l k tr ne l solve diag.tree proj ty
    al tn an pn en rn yn pa qn ln hn
  exact ⟨W,wn,fun i => (read i).trans (exists_congr fun B => and_congr
    ⟨Itb_answer_d.match_l k rows tab diag ty,Itb_match_d.answer_l k rows tab⟩ Iff.rfl)⟩

theoremₛ Itb_match_d.return_l (tags : It_tag_d J O A p t) (ty : M.TransitiveSet Y)
    (yn : M.mem Y N) (pa : M.mem P N) (qn : M.mem Q N) (ln : M.mem L N) (hn : M.mem H N)
    (ans : Itb_match_d α T J O G A Y P Q L H B)
    (only : ∀ B', Itb_match_d α T J O G A Y P Q L H B' → B' = B) : M.mem B N := by
  obtain_dep ⟨A',_,_,_,_,rows,all⟩ := itb_search_l k tr ne l solve diag al tn jn on gn
  obtain rfl := k.1.eq_of_same_members A A' fun x => (tags.nodes x).trans (rows.tags.nodes x).symm
  obtain_dep ⟨W,wn,read⟩ := all ty yn pa qn ln hn
  have eq := k.1.eq_of_same_members W B fun i => (read i).trans
    ⟨fun h => h.elim fun C t => only C t.1 ▸ t.2,fun ib => ⟨B,ans,ib⟩⟩
  exact eq ▸ wn

end YesMetaZFC.SetTheory.LargeCardinal
