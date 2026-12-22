import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateCardinalSquare

/-! # 四元记录刻画保持基数的有限基映射

三元运算连同输出共需四个位置。低元数的判断允许重复同一个实参。
记录可以直接复合，既用于可数名字的同时求值，也用于有界的关系表。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω N W H σ f X V F B G μ A P D c c' π j' t' R S T ν : M.Domain}
variable {C W' Y Y' κ ξ θ χ ζ d x y a b α β U E h t u g p q r s i j X' N' D' W' H' T' R' E' L Q γ γ' τ ρ : M.Domain}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

variable {a' b' c₀ u' v' w' x' y' z' z v w q' m n : M.Domain}
variable (l : M.Models KP) in
set_predicate Ra_record_d / ra_record_m (X P Y Q a b c h x y z t) in M using l,l.1 :=
  ⟪(Formula.satisfies_extensionalEq_iff_eq(a,b) ↔ Formula.satisfies_extensionalEq_iff_eq(x,y)) ∧
    (a ∈ b ↔ x ∈ y) ∧ (Formula.satisfies_isTransitive_iff(a) → Formula.satisfies_isTransitive_iff(x)) ∧
    (Ra_cut_d(Q,a,b) → Ra_cut_d(P,x,y)) ∧ (Ra_card_d(a,Y) → Ra_card_d(x,X)) ∧
    ¬ (⋁ˡ r ∈ rd_menu_l, rd_graph_sat_l[r] (a,b,c,h) ∧ ¬ rd_graph_sat_l[r] (x,y,z,t))⟫

theoremₛ Ra_record_d.rud_l (rec' : Ra_record_d X P Y Q a b c h x y z t)
    (r : Rd_sym) (val : Rd_fun_d r a b c h) : Rd_fun_d r x y z t :=
  Classical.byContradiction fun no => rec'.2.2.2.2.2 ⟨r,rd_menu_mem_l r,val,no⟩

theoremₛ Ra_record_d.trans_l
    (first : Ra_record_d Y Q W B a b c h u v w m)
    (second : Ra_record_d X P Y Q u v w m x y z t) :
    Ra_record_d X P W B a b c h x y z t := by
  refine ⟨first.1.trans second.1,first.2.1.trans second.2.1,
    fun r => second.2.2.1 (first.2.2.1 r),fun r => second.2.2.2.1 (first.2.2.2.1 r),
    fun r => second.2.2.2.2.1 (first.2.2.2.2.1 r),?_⟩
  rintro ⟨o,_,yes,no⟩
  exact no (second.rud_l o (first.rud_l o yes))

variable (l : M.Models KP)
local_alias "I₀" => kp_pair_l l

theoremₛ Ra_fin_map_d.record_l (fin : Ra_fin_map_d l Y Q X P f) (card : Ra_cards_d Y X f)
    (ax : Rd_entry_d a x f) (by' : Rd_entry_d b y f)
    (cz : Rd_entry_d c z f) (ht : Rd_entry_d h t f) : Ra_record_d X P Y Q a b c h x y z t := by
  refine ⟨⟨fun eq => fin.inject.1.1.2 _ _ _ (eq ▸ ax) by',
      fun eq => fin.inject.2 _ _ _ (eq ▸ ax) by'⟩,fin.member ax by',fin.transitive ax,
    fin.cut ax by',card ax,?_⟩
  rintro ⟨o,_,yes,no⟩
  exact no (fin.rud o ax by' cz ht yes)

theoremₛ ra_record_map_l (fn : M.IsSetFunctionFromTo I₀ f Y X)
    (all : ∀ ⦃a b c h x y z t⦄, Rd_entry_d a x f → Rd_entry_d b y f →
      Rd_entry_d c z f → Rd_entry_d h t f → Ra_record_d X P Y Q a b c h x y z t) :
    Ra_fin_map_d l Y Q X P f ∧ Ra_cards_d Y X f := by
  refine ⟨⟨⟨fn,fun _ _ _ ax bx => (all ax bx ax bx).1.mpr rfl⟩,
    fun ax by' => (all ax by' ax by').2.1,fun ax => (all ax ax ax ax).2.2.1,
    fun ax by' => (all ax by' ax by').2.2.2.1,
    fun o {_ _ _ _ _ _ _ _} ax by' cz ht => (all ax by' cz ht).rud_l o⟩,
    fun _ _ ax => (all ax ax ax ax).2.2.2.2.1⟩

end YesMetaZFC.SetTheory.InnerModel
