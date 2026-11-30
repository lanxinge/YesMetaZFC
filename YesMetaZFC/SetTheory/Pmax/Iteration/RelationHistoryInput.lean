import YesMetaZFC.SetTheory.Pmax.Iteration.RelationHistoryPrefix
import YesMetaZFC.SetTheory.Pmax.Iteration.RelationUltrapowerSyntax

/-! # 固定输入迭代的实际滤子表与极限覆盖 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local notation "I" => kp_pair_l (ZF.modelsKP Z)

/-- 后继滤子由原表给定。临界序数与理想沿小行的原根箭头读取。 -/
set_predicate Il_input_successors_d / il_input_successors_m (ω α Q G z κ₀ J₀ H) in M using Z, I, Z.1 :=
  ⟪esp_function(H) ∧ ∀ i k, i ∈ α → Formula.satisfies_isSuccessor_iff(i,k) →
    ∃ u, rd_entry0_sat_l(i,u,H) ∧
    ∀ p κ J c X R a B V j,
      It_map_d(G,z,k,p) → rd_entry0_sat_l(κ₀,κ,p) → rd_entry0_sat_l(J₀,J,p) →
      rd_entry0_sat_l(k,c,Q) → Smdl_d(c,X,R) → rd_entry0_sat_l(i,a,Q) → Smdl_d(a,B,V) →
      It_map_d(G,k,i,j) → Il_succ_d(ω,c,X,R,κ,J,u,a,B,V,j)⟫

/-- 极限组件只记录原箭头的满覆盖。腿的函数图及交换律从原图恢复。 -/
set_predicate Il_input_limits_d / il_input_limits_m (α Q G) in M using Z, I, Z.1 :=
  ⟪∀ i a B V, i ∈ α → KP.limit0_sat_l(i) → rd_entry0_sat_l(i,a,Q) → Smdl_d(a,B,V) →
    ∀ y ∈ B, ∃ k ∈ i, ∃ f x, It_map_d(G,k,i,f) ∧ rd_entry0_sat_l(x,y,f)⟫

/-- 同一原图的所有极限腿通过替换收集。在任意已给实际前缀上使用原腿，得到完整极限锥。 -/
theorem il_input_limit_l {ω α T Q G i A B c X R : M.Domain}
    (diag : It_diagram_d I ω α T Q G)
    (linear : ∀ k j, M.mem j α → M.mem k j → Rd_entry_d k j T)
    (limits : Il_input_limits_d Z α Q G)
    (hi : M.mem i α) (li : M.IsLimitOrdinal i) (ic : Rd_entry_d i c Q) (mx : Smdl_d I c X R)
    (models : ∀ k a, Rd_entry_d k a A → Rd_entry_d k a Q)
    (maps : ∀ k j f, It_map_d B k j f → It_map_d G k j f) :
    ∃ P, It_cone_d I ω i A B c X R P ∧
      ∀ k f, Rd_entry_d k f P ↔ M.mem k i ∧ It_map_d G k i f := by
  obtain ⟨U,range⟩ := ZF.exists_range_of_setFunction Z I diag.map_function diag.map_domain
  let ρ : Env M 2 := ⟨Fin.cases G (fun _ => i),fun _ => G⟩
  let φ : BinarySchema 2 := {code := closedₛ it_map_m (.bound 2) (.bound 1) (.bound 3) .newest}
  have read k f : φ.denote ρ k f ↔ It_map_d G k i f := by
    simp only [φ,schema_eval,it_map_sat_l Z.1]
    rfl
  obtain ⟨P,fn,rows⟩ := ZF.exists_setFunctionFromTo_of_denote Z I φ ρ (source := i) (target := U)
    (fun k hk => (diag.map_l Z (linear k i hi hk)).imp fun f h => (read k f).mpr h)
    (fun k _ f g hf hg => diag.map_unique_l Z ((read k f).mp hf) ((read k g).mp hg))
    (fun k f _ h => by
      obtain ⟨p,_,pf⟩ := (read k f).mp h
      exact (range f).mpr ⟨p,pf⟩)
  have leg k f : Rd_entry_d k f P ↔ M.mem k i ∧ It_map_d G k i f :=
    (rows k f).trans (and_congr_right fun _ => read k f)
  refine ⟨P,⟨⟨mx,fn.1,fn.2.1,?_,?_⟩,?_⟩,leg⟩
  · intro k f a Y S kf ka my
    exact diag.elementary k i f a Y S c X R ((leg k f).mp kf).2 (models k a ka) ic my mx
  · intro k j f u v kf ku jv x y z xy yz
    exact diag.comp k j i f v u (maps k j f kf) ((leg j v).mp jv).2 ((leg k u).mp ku).2 x y z xy yz
  · intro y hy
    obtain ⟨k,hk,f,x,kf,xy⟩ := limits i c X R hi li ic mx y hy
    exact ⟨k,f,x,(leg k f).mpr ⟨hk,kf⟩,xy⟩

end YesMetaZFC.SetTheory.Pmax
