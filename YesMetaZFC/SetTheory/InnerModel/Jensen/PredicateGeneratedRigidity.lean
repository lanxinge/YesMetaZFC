import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateCoreGeneration
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaCondensation
import YesMetaZFC.SetTheory.InnerModel.Recursion.RangeRigidity

/-! # 单参数生成层的 Σ₁ 嵌入刚性

若两张图把种子送到同一集合，则两值域都是目标中由此集合生成的
最小规范壳。传递性认回整个源和两张图。只要求目标先给出 Jensen 层。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω N W H σ f X V F B G μ A P D c c' π j' t' R S T ν : M.Domain}
variable {C Y Y' κ ξ θ χ ζ d x y a b α β U E h t u g p q r s i j X' N' D' W' H' T' R' E' L Q γ γ' τ ρ : M.Domain}

variable {a' b' c₀ u' v' w' x' y' z' z v w q' m n : M.Domain}
variable {j₀ L' P₀ f' Y₀ B' P' C' A' W₀ V' X₀ K' D₀ B₀ a₀ Z₀ Z₁ : M.Domain}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable (hw : M.IsOmega ω)
include hw

private theoremₛ Ra_generated_d.image_hull_l
    (gen : Ra_generated_d k ω A X r p) (emb : Spred_s1_emb_d I X A Y B j)
    (oy : M.IsOrdinal β) (ly : Ja_value_d B β Y)
    (og : M.IsOrdinal γ) (ord : Ra_order_value_d B γ Y L)
    (seed : ∀ y, M.mem y T ↔ ∃ x, (M.mem x r ∨ x = p) ∧ Rd_entry_d x y j) :
    M.TransitiveSet X ∧ ∃ H, Ra_sw_hull_d k ω B Y L T H ∧
      ∀ y, M.mem y H ↔ ∃ x, Rd_entry_d x y j := by
  obtain_dep ⟨A',α,S,U,cap,oa,order,read,hull⟩ := gen
  have tx := (ra_order_coherence_l K oa order).1
  obtain_dep ⟨a,od,lx⟩ := spred_sigma1_condensation_l I Z hw tx oy ly emb
  obtain_dep ⟨c,R,d,F,src,dst,map⟩ := emb
  have same : A' = A := ra_cut_unique_l Z.1 cap ⟨fun _ h => ⟨src.2.1 _ h,h⟩,fun _ _ h => h⟩
  subst A'
  have im y : M.mem y T ↔ ∃ x, M.mem x U ∧ Rd_entry_d x y j :=
    (seed y).trans (exists_congr fun x => and_congr (read x).symm Iff.rfl)
  obtain_dep ⟨H,h,ran⟩ := hull.image_l Z hw od lx oy ly oa order og ord src dst map im
  exact ⟨tx,H,h,fun y => (ran y).trans (exists_congr fun x =>
    and_iff_right_of_imp map.inject.1.input_mem_of_pairMember)⟩

theoremₛ Ra_generated_d.rigidity_l (target : Ra_level_d B Y)
    (left : Ra_generated_d k ω A X r p) (right : Ra_generated_d k ω A' X' s q)
    (f : Spred_s1_emb_d I X A Y B j) (g : Spred_s1_emb_d I X' A' Y B j')
    (same : ∀ y, (∃ x, (M.mem x r ∨ x = p) ∧ Rd_entry_d x y j) ↔
        ∃ x, (M.mem x s ∨ x = q) ∧ Rd_entry_d x y j') :
    X = X' ∧ A = A' ∧ j = j' := by
  obtain_dep ⟨β,oy,ly⟩ := target
  obtain_dep ⟨γ,L,og,ord⟩ := ja_order_rep_l Z oy ly
  obtainₛ T,cut := ⟪y ∈ Y | ∃ x, (x ∈ r ∨ x = p) ∧ rd_entry0_sat_l(x,y,j)⟫
  have seed y : M.mem y T ↔ ∃ x, (M.mem x r ∨ x = p) ∧ Rd_entry_d x y j := by
    obtain_dep ⟨_,_,_,_,_,_,m⟩ := f
    exact (cut y).trans (and_iff_right_of_imp fun h => h.elim fun _ t => m.inject.1.output_mem_of_pairMember t.2)
  obtain_dep ⟨tx,H,lh,im⟩ := left.image_hull_l Z hw f oy ly og ord seed
  obtain_dep ⟨tu,H',rh,im'⟩ := right.image_hull_l Z hw g oy ly og ord fun y => (seed y).trans (same y)
  obtain rfl := lh.unique_l k rh
  obtain_dep ⟨_,_,_,_,a,b,m⟩ := f
  obtain_dep ⟨_,_,_,_,a',b',m'⟩ := g
  have h := m.s0_l I
  have h' := m'.s0_l I
  obtain ⟨rfl,rfl⟩ := Fn0_d.range_rigidity_l k tx tu (fn0_of_function_l k m.inject.1)
    (fn0_of_function_l k m'.inject.1) (fun {_ _ _ _} => h.mem_l k a b)
    (fun {_ _ _ _} => h'.mem_l k a' b') (fun y => (im y).symm.trans (im' y))
  refine ⟨rfl,Z.1.eq_of_same_members A A' fun x => ?_,rfl⟩
  by_cases xx : M.mem x X
  · obtain_dep ⟨y,_,xy⟩ := m.inject.1.2.2 x xx
    exact (h.pred_l k a b xy).trans (h'.pred_l k a' b' xy).symm
  exact iff_of_false (mt (a.2.1 x) xx) (mt (a'.2.1 x) xx)

end YesMetaZFC.SetTheory.InnerModel
