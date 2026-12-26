import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Degree.RecordedCopy

/-! # 同序复制在任意实际迭代图上的实例 -/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S j d f i x a b r t h F p α : M.Domain}
variable {L Q s T G π O τ v q y w ξ κ : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (tree : It_tree_d Z ω c α T O G R) (models : ∀ i e, Rd_entry_d i e O → It_mem_d I e)
include Z tree models

/-- 实际迭代图中的恒等箭头给出同序复制，允许任意非填充操作。
两份记录可以在同一张纯树上使用不同的根谓词。 -/
theoremₛ It_tree_d.parallel_self_l :
    ∃ L, Ilc_parallel_d k ω α T O G R T O G R L ∧
      ∀ i t j, Ilc_link_d L i t j ↔ i = t ∧ It_map_d G i i j := by
  have diag := tree.diagram
  have total i (ia : M.mem i α) : ∃ w j, It_map_d G i i j ∧ Rd_triple_d w i i j := by
    haveₛ⟨j,ii⟩ := diag.map_l Z (diag.order.refl _ ia)
    haveₛ⟨w,tag⟩ := pc_triple_exists_l k i i j
    exact ⟨w,j,ii,tag⟩
  letₛ L := ⟪i ∈ α ↦ w | ∃ j, It_map_d(G,i,i,j) ∧ rd_triple0_sat_l(w,i,i,j)⟫ using I
  case unique =>
    rintro i _ w v ⟨j,a,p⟩ ⟨h,b,q⟩
    obtain rfl := diag.map_unique_l Z a b
    exact pn_triple_unique_l Z.1 p q
  have read i t j : Ilc_link_d L i t j ↔ i = t ∧ It_map_d G i i j := by
    constructor
    · rintro ⟨w,wl,tag⟩
      haveₛ⟨_,_,_,ii,other⟩ := (hL _).mp wl
      obtain ⟨rfl,rfl,rfl⟩ := pc_triple_inj_l tag other
      exact ⟨rfl,ii⟩
    rintro ⟨rfl,ii⟩
    haveₛ⟨w,tag⟩ := pc_triple_exists_l k i i j
    have ia := (diag.order.bound _ _ (diag.map_bound_l Z ii)).1
    exact ⟨w,(hL _).mpr ⟨i,ia,j,ii,tag⟩,tag⟩
  have index {i t j} (h : Ilc_link_d L i t j) := ((read _ _ _).mp h).1
  have mark {i t j} (h : Ilc_link_d L i t j) := ((read _ _ _).mp h).2
  refine ⟨L,⟨fun _ _ => Iff.rfl,⟨?_,fun {_ _ _} ia h => index h ▸ ia,?_,?_⟩,
    fun {_ _ _} => index,fun {_ _ _} a b => diag.map_unique_l Z (mark a) (mark b),?_,?_⟩,read⟩
  · intro i ia
    haveₛ⟨j,ii⟩ := diag.map_l Z (diag.order.refl _ ia)
    exact ⟨i,j,(read _ _ _).mpr ⟨rfl,ii⟩⟩
  · intro i t j a X Q b Y S _ h ic mx te my
    obtain rfl := index h
    have map := diag.elementary _ _ _ _ _ _ _ _ _ (mark h) ic te mx my
    exact ⟨fn0_of_function_l k map.1.1,fun _ _ _ _ xu yv => (map.relation_l I Z tree.omega mx my xu yv).mp⟩
  · intro i t j r s h f _ _ a b edge
    obtain rfl := index a
    obtain rfl := index b
    exact ⟨f,edge,fun _ _ _ _ xy xu yv => diag.identity _ _ (mark a) _ _ xu ▸
      diag.identity _ _ (mark b) _ _ yv ▸ xy⟩
  · intro i t j a X Q b Y S _ h ic mx te my
    obtain rfl := index h
    haveₛ⟨_,_,src,tx⟩ := models _ _ ic
    haveₛ⟨_,_,dst,ty⟩ := models _ _ te
    obtain ⟨rfl,rfl⟩ := smdl_unique_l I mx src.1
    obtain ⟨rfl,rfl⟩ := smdl_unique_l I my dst.1
    exact Smap_d.pure_cards_l Z tree.omega tx ty src dst (diag.elementary _ _ _ _ _ _ _ _ _ (mark h) ic te mx my)
  intro t r ξ d κ F π τ use first last
  refine ⟨d,κ,F,use,fun v dv => ?_,fun x y xk xy => ?_⟩
  · obtain rfl := diag.identity _ _ (mark first) _ _ dv
    exact KP.mem_irrefl_d k _
  exact diag.identity _ _ (mark last) _ _ xy ▸ xk

end YesMetaZFC.SetTheory.LargeCardinal
