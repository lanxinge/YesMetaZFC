import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.Possible
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.Completion

/-! # 可数坍塌中分支搜索的投影

用删点核计算在某个解中能激活的名字。向树序下方投影，
得到所有外部候选枝的并。若满足指定条件的枝唯一，枝本身属于坍塌。
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S j d d' γ γ' f f' g g' P P' i x y a b r δ : M.Domain}
variable {A V n z t h H D D' F F' q p u v w : M.Domain}
variable {α β η χ μ u' v' w' E E' B B' C J L Q s T c' r : M.Domain}
variable {U W G N ξ ζ Q' Y' T' X' V' W' H' U' A' a' b' x' y' i' m' n' k' : M.Domain}
variable {ρ σ τ γ₀ Y₀ S₀ W₀ D₀ U₀ A₀ X₀ V₀ H₀ d₀ b₀ j₀ : M.Domain}
variable {N₀ R₀ B₀ B₁ L₁ π₀ F₀ σ₀ L₀ D₁ j₁ σ₁ J' r' ζ' π κ ν θ τ' h' L' N' ι G' T₀ α' δ' C' R' p' q' : M.Domain}
variable {E₀ q₀ r₀ t₀ t₁ y₀ y₁ z₀ z₁ x₀ x₁ p₀ p₁ q₁ C₀ C₁ r₁ e₀ e₁ G₀ G₁ J₀ J₁ : M.Domain}

open Descriptive
variable {Φ : List Lr_formula}

variable (k : M.Models KP) (tr : M.TransitiveSet N)
    (ne : Nonempty {x // M.mem x N}) (l : (rt_model_l N ne).Models KP)
local_alias "I" => kp_pair_l k
include k tr l
variable (solve : Lr_choices_d N)
include solve
variable (tree : It_order_d α T) (proj : Fn0_d A α p) (ty : M.TransitiveSet Y)
    (al : M.mem α N) (tn : M.mem T N) (an : M.mem A N) (pn : M.mem p N)
    (en : M.mem E N) (rn : M.mem R N) (yn : M.mem Y N)
    (pa : M.mem P N) (qn : M.mem Q N) (ln : M.mem L N) (hn : M.mem H N)
include tree proj ty al tn an pn en rn yn pa qn ln hn

theoremₛ itb_branches_l :
    ∃ U, M.mem U N ∧ ∀ i, M.mem i U ↔ ∃ B, Itb_answer_d α T A p E R Y P Q L H B ∧ M.mem i B := by
  have cl := rt_rd_closed_l tr ne l k
  obtain_dep ⟨V,vn,ys⟩ := rd_insert_closed_l k cl yn yn
  obtain_dep ⟨W,wn,vs⟩ := rd_insert_closed_l k cl vn vn
  obtain_dep ⟨G,gn,points⟩ := itb_possible_l k tr ne l an wn al tn pn en rn yn vn pa qn ln hn proj solve
  let φ : Delta0UnarySchema 6 := {
    code := closedₛ itb_on_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) .newest
    delta0 := deltaₛ itb_on_delta_l .. }
  let ρ : Env M 6 := ⟨fun i => [A,V,α,p,T,G].get i,fun _ => A⟩
  have sat i : φ.denote ρ i ↔ Itb_on_d A V α p T G i := readₛ itb_on_sat_l (hE := k.1) ..
  obtain_dep ⟨U,un,read⟩ := rt_delta_sep_l tr ne l φ ρ
    (Fin.cases an (Fin.cases vn (Fin.cases al (Fin.cases pn (Fin.cases tn (Fin.cases gn (fun i => i.elim0))))))) al
  refine ⟨U,un,fun i => (read i).trans ⟨?_,?_⟩⟩
  · rintro ⟨_,hit⟩
    obtain_dep ⟨x,xa,a,av,j,ja,xg,xj,ij⟩ := (sat i).mp hit
    obtain_dep ⟨f,marks,xf⟩ := (points x a).mp xg
    obtain_dep ⟨B,ans,on⟩ := marks.answer_l k tree proj (fun _ h => (ys _).mpr (.inl h))
    exact ⟨B,ans,(on i).mpr ⟨x,xa,a,av,j,ja,xf,xj,ij⟩⟩
  · rintro ⟨B,⟨X,D,g,trace,part⟩,ib⟩
    obtain_dep ⟨f,marks,on⟩ := part.marks_l k trace ys vs tree proj ty
    obtain_dep ⟨x,xa,a,av,j,ja,xf,xj,ij⟩ := (on i).mp ib
    exact ⟨trace.branch.subset _ ib,(sat i).mpr ⟨x,xa,a,av,j,ja,
      (points x a).mpr ⟨f,marks,xf⟩,xj,ij⟩⟩

end YesMetaZFC.SetTheory.LargeCardinal
