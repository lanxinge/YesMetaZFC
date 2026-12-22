import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.Rows

/-! # 两个名字在较晚一端直接比较

不在树的任意公共后继上搜索。两端一旦同枝，较晚的一端
就能同时判断两个代表是否相等、是否有隶属关系。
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

set_predicate Itb_same_d / itb_same_m (h x y) in M :=
  ⟪rd_entry0_sat_l(x,y,h) ∨ rd_entry0_sat_l(y,x,h)⟫

theoremₛ itb_same_delta_l {n} (h x y : Term n) : (itb_same_m h x y).IsDelta0 :=
  .disj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..)

set_predicate Itb_less_d / itb_less_m (A h t x y) in M :=
  ⟪∃ z ∈ A, (rd_entry0_sat_l(x,z,h) ∧ rd_entry0_sat_l(z,y,t)) ∨
    (rd_entry0_sat_l(y,z,h) ∧ rd_entry0_sat_l(x,z,t))⟫

theoremₛ itb_less_delta_l {n} (A h t x y : Term n) : (itb_less_m A h t x y).IsDelta0 :=
  .existsMem _ (.disj (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..))
    (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..)))

structure Itb_table_d (A h t E R : M.Domain) : Prop where
  same : ∀ ⦃x y⦄, M.mem x A → M.mem y A → (Rd_entry_d x y E ↔ Itb_same_d h x y)
  less : ∀ ⦃x y⦄, M.mem x A → M.mem y A → (Rd_entry_d x y R ↔ Itb_less_d A h t x y)

variable (rows : It_rows_d J O G A p h t) (sys : It_system_d U K O G X π F r)
    (sub : M.MemberSubset U J)
include rows sys sub
theoremₛ It_system_d.tests_l (linear : ∀ i j, M.mem i U → M.mem j U → Rd_entry_d i j K ∨ Rd_entry_d j i K)
    (tab : Itb_table_d A h t E R) : Itb_tests_d X E R π F r := by
  have s := sys.system
  have inc := sys.subrows_l rows sub
  have arrow {x y} (xx : M.mem x X) (yx : M.mem y X) := sys.arrow_iff_l rows sub xx yx
  have early {x y i j} (xi : Rd_entry_d x i π) (yj : Rd_entry_d y j π) (ij : Rd_entry_d i j K)
      (same : Di_eq_d F x y) : Rd_entry_d x y F := by
    obtain_dep ⟨z,zj,xz⟩ := s.total x i j xi ij
    have zx := (s.index.bound_l zj).1
    have eq := (s.eq_at_l zj yj).mp (s.eq_trans_l ⟨z,s.identity z zx,xz⟩ same)
    exact eq ▸ xz
  constructor
  · intro x y xx yx
    refine (tab.same (inc _ xx) (inc _ yx)).trans ⟨?_,?_⟩
    · rintro (xy | yx')
      · exact ⟨y,(arrow xx yx).mpr xy,s.identity y yx⟩
      · exact ⟨x,s.identity x xx,(arrow yx xx).mpr yx'⟩
    · intro eq
      obtain_dep ⟨i,iu,xi⟩ := s.index.2.1 _ xx
      obtain_dep ⟨j,ju,yj⟩ := s.index.2.1 _ yx
      exact (linear i j iu ju).imp (fun ij => (arrow xx yx).mp (early xi yj ij eq))
        (fun ji => (arrow yx xx).mp (early yj xi ji eq.symm_l))
  · intro x y xx yx
    refine (tab.less (inc _ xx) (inc _ yx)).trans ⟨?_,?_⟩
    · rintro ⟨z,_,⟨xz,zy⟩ | ⟨yz,xz⟩⟩
      · have edge := (sys.local_iff_l rows sub (.inr yx)).mp zy
        obtain_dep ⟨i,zi,yi⟩ := s.locality _ _ edge
        exact ⟨i,z,y,zi,yi,(arrow xx (s.index.bound_l zi).1).mpr xz,s.identity y yx,edge⟩
      · have edge := (sys.local_iff_l rows sub (.inl xx)).mp xz
        obtain_dep ⟨i,xi,zi⟩ := s.locality _ _ edge
        exact ⟨i,x,z,xi,zi,s.identity x xx,(arrow yx (s.index.bound_l zi).1).mpr yz,edge⟩
    · intro rel
      obtain_dep ⟨i,iu,xi⟩ := s.index.2.1 _ xx
      obtain_dep ⟨j,ju,yj⟩ := s.index.2.1 _ yx
      rcases linear i j iu ju with ij | ji
      · obtain_dep ⟨z,zj,xz⟩ := s.total x i j xi ij
        have zx := (s.index.bound_l zj).1
        have zy := (s.rel_at_l zj yj xz (s.identity _ yx)).mp rel
        exact ⟨z,inc _ zx,.inl ⟨(arrow xx zx).mp xz,(sys.local_iff_l rows sub (.inr yx)).mpr zy⟩⟩
      · obtain_dep ⟨z,zi,yz⟩ := s.total y j i yj ji
        have zx := (s.index.bound_l zi).1
        have xz := (s.rel_at_l xi zi (s.identity _ xx) yz).mp rel
        exact ⟨z,inc _ zx,.inr ⟨(arrow yx zx).mp yz,(sys.local_iff_l rows sub (.inl xx)).mpr xz⟩⟩

end YesMetaZFC.SetTheory.LargeCardinal
