import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSkolem
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateCofinalImage
import YesMetaZFC.SetTheory.InnerModel.Rudimentary.Evaluation

/-! # 共尾图值域内的有界 Skolem 见证选择 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {X Y j f g P i x a b r A V h H p u Q s T : M.Domain}
variable {ρ q y n : M.Domain}
variable {v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ : M.Domain}

variable (k : M.Models KP) in
set_predicate Ra_sw_box_d / ra_sw_box_m (A T q x) in M using k,k.1 :=
  ⟪∃ u ∈ T, ∃ a ∈ T, ∃ i ∈ T, ∃ s ∈ T, ∃ p ∈ T,
    ∃ v₀ ∈ T, ∃ v₁ ∈ T, ∃ v₂ ∈ T, ∃ v₃ ∈ T, ∃ v₄ ∈ T, ∃ v₅ ∈ T, ∃ v₆ ∈ T, ∃ v₇ ∈ T,
      kpair0_sat_l(p,i,s) ∧ rd_triple0_sat_l(q,u,a,p) ∧
      Ra_sw_cert_d(A,v₀,v₁,v₂,v₃,v₄,v₅,v₆,v₇,x,u,a,i,s)⟫

theoremₛ ra_sw_box_delta_l {n} (A T q x : Term n) : (ra_sw_box_m A T q x).IsDelta0 := by
  unfold ra_sw_box_m
  repeat apply Formula.IsDelta0.existsMem
  exact .conj (kpair0_delta_l ..) (.conj (rd_triple0_delta_l ..) (ra_sw_cert_delta_l ..))

variable (k : M.Models KP) in
private set_predicate Ra_sw_select_d / ra_sw_select_m (A T f) in M using k,k.1 :=
  ⟪Fn0_d(T,T,f) ∧ ∀ q ∈ T, ∀ x ∈ T, rd_entry0_sat_l(q,x,f) →
    (∃ y ∈ T, Ra_sw_box_d(A,T,q,y)) → Ra_sw_box_d(A,T,q,x)⟫

private theoremₛ ra_sw_select_delta_l {n} (A T f : Term n) : (ra_sw_select_m A T f).IsDelta0 :=
  .conj (fn0_delta_l ..) (.forallMem _ (.forallMem _ (.imp (rd_entry0_delta_l ..)
    (.imp (.existsMem _ (ra_sw_box_delta_l ..)) (ra_sw_box_delta_l ..)))))

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
include Z

/-- 先在源内对指定的有界查询池作选择，再把整个选择图送出。
回到目标时允许查询参数不在原图值域内。 -/
theoremₛ Ra_delta_map_d.sw_select_l (ob : M.IsOrdinal b) (lx : Ja_value_d A b X)
    (map : Ra_delta_map_d k X Y j) (cl : Rd_closed_d H) (im : ∀ x y, Rd_entry_d x y j → M.mem y H)
    (tv : Rd_entry_d T V j) (pq : Rd_entry_d P Q j)
    (uh : M.mem u H) (uv : M.mem u V) (xv : M.mem x V) (call : Ra_sw_box_d k Q V u x) :
    ∃ y, M.mem y H ∧ M.mem y V ∧ Ra_sw_box_d k Q V u y := by
  have tx := map.inject.1.input_mem_of_pairMember tv
  have px := map.inject.1.input_mem_of_pairMember pq
  let φ : Delta0BinarySchema 2 := {
    code := closedₛ set! (q x P T)
      ⟪(∃ y ∈ T, ⌜ra_sw_box_m⌝ₚ(P,T,q,y)) → ⌜ra_sw_box_m⌝ₚ(P,T,q,x)⟫
    delta0 := deltaₛ .imp (.existsMem _ (ra_sw_box_delta_l ..)) (ra_sw_box_delta_l ..) }
  let ρ := envₛ[P,T]
  have sat x q : φ.toBinarySchema.denote ρ x q ↔
      ((∃ y, M.mem y T ∧ Ra_sw_box_d k P T q y) → Ra_sw_box_d k P T q x) := by
    simp only [φ,schema_read,Formula.satisfies_imp_iff,Formula.satisfies_existsMem_iff,ra_sw_box_sat_l k]
    rfl
  haveₛ⟨f,fx,fn,read⟩ := ja_uniform_l Z ob lx tx tx φ ρ (by rowₛ) (by
    intro q qt
    by_cases yes : ∃ y, M.mem y T ∧ Ra_sw_box_d k P T q y
    · haveₛ⟨y,yt,val⟩ := yes
      exact ⟨y,yt,(sat _ _).mpr fun _ => val⟩
    exact ⟨q,qt,(sat _ _).mpr fun h => (yes h).elim⟩)
  have low : Ra_sw_select_d k P T f := ⟨fn,fun q _ r _ qr => (sat _ _).mp (read _ _ qr)⟩
  haveₛ⟨g,_,fg⟩ := map.inject.1.2.2 _ fx
  have high : Ra_sw_select_d k Q V g := by
    transferₛ from low via map.delta using [pq,tv,fg,k,ra_sw_select_delta_l] reading ra_sw_select_sat_l
  haveₛ⟨y,yv,uy⟩ := high.1.2.1 _ uv
  exact ⟨y,cl.value_l k (im _ _ fg) uh (fn0_function_l k high.1).1 uy,yv,
    high.2 _ uv _ yv uy ⟨x,xv,call⟩⟩

end YesMetaZFC.SetTheory.InnerModel
