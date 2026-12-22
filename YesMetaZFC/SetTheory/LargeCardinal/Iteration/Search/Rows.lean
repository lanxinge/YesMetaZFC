import YesMetaZFC.SetTheory.LargeCardinal.Iteration.SystemImage
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.Quotient

/-! # 树的整张名表与一条枝的限制

先在允许的全部节点 J 上给元素加标号。取枝后只按指标限制到 U。
横向箭头与分量关系不变，分量关系的一端在枝上时另一端也在。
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

variable (rows : It_rows_d J O G A p h t) (sys : It_system_d U K O G X π F r)
    (sub : M.MemberSubset U J)
include rows sys sub

theoremₛ It_system_d.subrows_l : M.MemberSubset X A := by
  intro x xx
  obtain_dep ⟨i,a,iu,xa,val⟩ := (sys.tags.nodes x).mp xx
  exact (rows.tags.nodes x).mpr ⟨i,a,sub _ iu,xa,val⟩

omit sub in
theoremₛ It_system_d.row_l (xi : Rd_entry_d x i p) : M.mem x X ↔ M.mem i U := by
  obtain_dep ⟨a,tag,val⟩ := rows.tags.label_l xi
  exact ⟨fun h => (sys.tags.projection.bound_l ((sys.tags.index _ _ _ tag).mpr h)).2,
    fun iu => (sys.tags.nodes x).mpr ⟨i,a,iu,tag,val⟩⟩

theoremₛ It_system_d.arrow_iff_l (xx : M.mem x X) (yx : M.mem y X) :
    Rd_entry_d x y F ↔ Rd_entry_d x y h := by
  obtain_dep ⟨i,a,_,xa,_⟩ := (sys.tags.nodes x).mp xx
  obtain_dep ⟨j,b,_,yb,_⟩ := (sys.tags.nodes y).mp yx
  have inc := sys.subrows_l rows sub
  rw [sys.arrows _ _ _ _ _ _ xa yb,rows.arrows _ _ _ _ _ _ xa yb,
    and_iff_right xx,and_iff_right yx,and_iff_right (inc x xx),and_iff_right (inc y yx)]

theoremₛ It_system_d.local_iff_l (xx : M.mem x X ∨ M.mem y X) :
    Rd_entry_d x y t ↔ Rd_entry_d x y r := by
  have inc := sys.subrows_l rows sub
  rw [rows.tags.relations,sys.tags.relations]
  refine ⟨?_,fun h => ⟨inc _ h.1,inc _ h.2.1,h.2.2⟩⟩
  rintro ⟨xa,ya,i,a,b,key,tag,val⟩
  have same := sys.row_l rows ((rows.tags.index _ _ _ key).mpr xa)
  have same' := sys.row_l rows ((rows.tags.index _ _ _ tag).mpr ya)
  have iu := xx.elim same.mp same'.mp
  exact ⟨same.mpr iu,same'.mpr iu,i,a,b,key,tag,val⟩

end YesMetaZFC.SetTheory.LargeCardinal
