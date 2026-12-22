import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.Tests

/-! # 在传递 KP 集内一次制表

从集合编码的模型列和箭头列构造带标号并。
先在本地制表，再由成员满嵌入保持条目，将整张表作为外部搜索的输入。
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

theoremₛ itb_local_l (jn : M.mem J N) (on : M.mem O N) (gn : M.mem G N) :
    ∃ A p h t E R, M.mem A N ∧ M.mem p N ∧ M.mem E N ∧ M.mem R N ∧
      It_rows_d J O G A p h t ∧ Itb_table_d A h t E R := by
  obtain_dep ⟨X,π,F,r,m⟩ := it_rows_l l ⟨J,jn⟩ ⟨O,on⟩ ⟨G,gn⟩
  have rows : It_rows_d J O G X.val π.val F.val r.val :=
    m.image_l l k Subtype.val (fun _ _ e => Subtype.ext e) (rt_model_full_l tr ne)
  let φ : Delta0BinarySchema 1 := {
    code := closedₛ itb_same_m (.bound 2) (.bound 1) .newest
    delta0 := deltaₛ itb_same_delta_l .. }
  let ρ : Env M 1 := ⟨fun _ => F.val,fun _ => F.val⟩
  have eq x y : φ.denote ρ x y ↔ Itb_same_d F.val x y := readₛ itb_same_sat_l (hE := k.1) ..
  let ψ : Delta0BinarySchema 3 := {
    code := closedₛ itb_less_m (.bound 2) (.bound 3) (.bound 4) (.bound 1) .newest
    delta0 := deltaₛ itb_less_delta_l .. }
  let η : Env M 3 := ⟨fun i => [X.val,F.val,r.val].get i,fun _ => X.val⟩
  have rel x y : ψ.denote η x y ↔ Itb_less_d X.val F.val r.val x y := readₛ itb_less_sat_l (hE := k.1) ..
  obtain_dep ⟨E,en,same⟩ := rt_delta_rel_l k tr ne l X.property X.property φ ρ (fun _ => F.property)
  obtain_dep ⟨R,rn,less⟩ := rt_delta_rel_l k tr ne l X.property X.property ψ η
    (Fin.cases X.property (Fin.cases F.property (Fin.cases r.property (fun i => i.elim0))))
  refine ⟨X.val,π.val,F.val,r.val,E,R,X.property,π.property,en,rn,rows,?_,?_⟩
  · intro x y xx yx
    exact (same x y).trans ((and_iff_right xx).trans ((and_iff_right yx).trans (eq x y)))
  · intro x y xx yx
    exact (less x y).trans ((and_iff_right xx).trans ((and_iff_right yx).trans (rel x y)))

end YesMetaZFC.SetTheory.LargeCardinal
