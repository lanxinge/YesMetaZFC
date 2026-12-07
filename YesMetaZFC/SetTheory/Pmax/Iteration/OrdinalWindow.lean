import YesMetaZFC.SetTheory.HereditaryPairBound
import YesMetaZFC.Model.SetTheory.Internal.Hereditary
import YesMetaZFC.Model.SetTheory.Embedding.Theory

/-! # 遗传片段的实际局部秩及其原公式 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}

section
variable (kp : M.Models KP)

/-- 只赋予当前传递容器一个单调下降的序数秩。这个证书的验证是有界的。 -/
set_predicate Il_rank_window_d / il_rank_window_m (x A β F) in M using kp, kp.1 :=
  ⟪x ∈ A ∧ Formula.satisfies_isTransitive_iff(A) ∧ KP.ord0_sat_l(β) ∧ fn0_sat_l(A,β,F) ∧
    ∀ a ∈ A, ∀ b ∈ A, ∀ ξ ∈ β, ∀ ζ ∈ β,
      a ∈ b → rd_entry0_sat_l(a,ξ,F) → rd_entry0_sat_l(b,ζ,F) → ξ ∈ ζ⟫

/-- 每个对象属于一个有实际下降秩的传递容器。 -/
set_predicate Il_local_rank_d / il_local_rank_m () in M using kp, kp.1 :=
  ⟪∀ x, ∃ A β F, il_rank_window_sat_l(x,A,β,F)⟫

end

theorem il_rank_window_delta_l {n} (x A β F : Term n) : (il_rank_window_m x A β F).IsDelta0 := by
  refine .conj (.mem ..) (.conj (Formula.isTransitive_delta0 _) (.conj (KP.ord0_delta_l _) (.conj (fn0_delta_l ..) ?_)))
  refine .forallMem _ (.forallMem _ (.forallMem _ (.forallMem _ ?_)))
  exact .imp (.mem ..) (.imp (rd_entry0_delta_l ..) (.imp (rd_entry0_delta_l ..) (.mem ..)))

variable (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 在常用的遗传片段内构造真正的局部秩。其图落在传递闭包与一个小序数的乘积中。 -/
theorem il_h_local_rank_l {ω θ X c R : M.Domain}
    (hw : M.IsOmega ω) (lim : M.IsLimitOrdinal θ) (card : M.IsCardinal I θ) (wθ : M.mem ω θ)
    (hs : H_d I θ X) (src : Smem_d I c X R)
    (kp : (smdl_structure_l I (R := R) src.1.2.1).Models KP) :
    Il_local_rank_d (M := smdl_structure_l I (R := R) src.1.2.1) := by
  let K := smdl_structure_l I (R := R) src.1.2.1
  have tr := ZF.h_transitive_l I Z hs
  obtain_dep ⟨V,hV⟩ := ZF.v_exists_l I Z card.1
  intro (x : K.Domain)
  obtain_dep ⟨A,μ,tc,μθ,size⟩ := (hs x.val).mp x.property
  have ax := (hs A).mpr (ZF.hmem_of_subset_l I Z lim tc.1 (fun _ h => h) μθ size)
  have aV := ZF.rk_transitive_mem_l I Z tc.1 card μθ size hV
  obtain ⟨β,hβ⟩ := ZF.rk_exists_l I Z A
  have oβ := hβ.ordinal I
  have βx := ZF.h_ordinal_l I Z lim hs ((ZF.rk_mem_l I Z hβ hV).mp aV)
  obtain_dep ⟨ξ,F,oξ,fn,onto,read⟩ := ZF.rk_image_l I Z tc.1
  have fn' : Fn0_d A β F := (fn0_of_function_l (ZF.modelsKP Z) fn).retarget_l
    (fun a b ab => ZF.rk_member_l I Z ((read a b).mp ab).2 hβ ((read a b).mp ab).1)
  obtain_dep ⟨P,prod⟩ := ZF.exists_cartesianProduct Z I A β
  have px := ZF.h_product_limit_l Z hw lim wθ hs ax βx prod
  have fx := ZF.h_subsets_l I Z lim hs px F (fun p hp => (prod p).mpr (fn'.1 p hp))
  let a : K.Domain := ⟨A,ax⟩
  let b : K.Domain := ⟨β,βx⟩
  let f : K.Domain := ⟨F,fx⟩
  let ρ : Env K 4 := ⟨fun j => [x,a,b,f].get j,fun _ => x⟩
  let φ := il_rank_window_m (.bound (0 : Fin 4)) (.bound 1) (.bound 2) (.bound 3)
  have good : Formula.satisfies (image_env_l Subtype.val ρ) φ := by
    apply (il_rank_window_sat_l (ZF.modelsKP Z) (image_env_l Subtype.val ρ)
      (.bound 0) (.bound 1) (.bound 2) (.bound 3)).mpr
    change Il_rank_window_d x.val A β F
    refine ⟨tc.2.1,tc.1,oβ,fn',?_⟩
    intro a _ b _ γ _ δ _ ab ag bd
    exact ZF.rk_member_l I Z ((read a γ).mp ag).2 ((read b δ).mp bd).2 ab
  have cert := (il_rank_window_sat_l kp ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3)).mp
    ((smem_delta_image_l I src tr (il_rank_window_delta_l (.bound 0) (.bound 1) (.bound 2) (.bound 3)) ρ).mpr good)
  exact ⟨a,b,f,cert⟩

/-- 局部秩的原句沿实际初等图双向传递，包括坍塌与未判良基的行。 -/
theorem il_local_rank_iff_l {ω c X R a Y S j : M.Domain} (hw : M.IsOmega ω)
    (src : Smdl_d I c X R) (dst : Smdl_d I a Y S) (map : Smap_d I ω c a X Y j)
    (kp : (smdl_structure_l I (R := R) src.2.1).Models KP) :
    Il_local_rank_d (M := smdl_structure_l I (R := R) src.2.1) ↔
      Il_local_rank_d (M := smdl_structure_l I (R := S) dst.2.1) := by
  obtain_dep ⟨x,hx⟩ := src.2.1
  obtain_dep ⟨y,hy,xy⟩ := map.1.1.2.2 x hx
  let ρ : Env (smdl_structure_l I (R := R) src.2.1) 0 := ⟨Fin.elim0,fun _ => ⟨x,hx⟩⟩
  let σ : Env (smdl_structure_l I (R := S) dst.2.1) 0 := ⟨Fin.elim0,fun _ => ⟨y,hy⟩⟩
  have moved := smap_source_l I Z hw src dst map il_local_rank_m il_local_rank_m_freeClosed ρ σ
    (fun i => Fin.elim0 i)
  exact (il_local_rank_sat_l kp ρ).symm.trans (moved.trans
    (il_local_rank_sat_l (map.native_models_l Z hw src dst kp) σ))

end YesMetaZFC.SetTheory.Pmax
