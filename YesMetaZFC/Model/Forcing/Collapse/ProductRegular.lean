import YesMetaZFC.Model.Forcing.Ground.BaireReturn
import YesMetaZFC.Model.Forcing.Collapse.ProductBaire
open scoped YesMetaZFC.Tactic.Slim

/-! # 相对实数名判定的秩层条件

只要求指定乘积在其规范前缀实数名族上具有稠密判定。
这个条件可沿吸收图双向移动。拓扑泛 Baire 条件自动给出它。
-/
namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project SetTheory.InnerModel SetTheory.Internal SetTheory.Descriptive
universe u v
variable {M : Structure.{u}} (hM : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP hM)

set_predicate Rp_ready_d / rp_ready_m (ω η P R A) in M using hM :=
  ⟪∀ r, rp_name_sat_l(ω,η,P,r) → Ap_ready_d(ω,A,P,R,r)⟫

theoremₛ rp_ready_image_l {N : Structure.{v}} (hN : N.Models ZF)
    (e : M.Domain → N.Domain) (elem : Pe_d e) {ω η P R A} :
    Rp_ready_d hM ω η P R A ↔ Rp_ready_d hN (e ω) (e η) (e P) (e R) (e A) := by
  transferₛ via elem using [hM,hN] reading rp_ready_sat_l

/-- 判定条件只检查真实的返回秩层，保留整列 η 而不改换序列。 -/
structure Rp_regular_d (ω η B A : M.Domain) : Prop where
  baire : Baire_d I ω B
  sub : M.MemberSubset A B
  test : ∀ {b V W θ} (model : Smem_d I b V W), V_d I θ V →
    let N := smdl_structure_l I (R := W) model.1.2.1
    ∀ (native : N.Models ZF) (w d μ P R U : N.Domain), w.val = ω → d.val = η → U.val = A →
      N.IsOmega w → N.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP native)) d w μ →
      Fp_product_d native w d P R → Rp_ready_d native w d P R U

theoremₛ ub_rank_decide_l {ω B σ A} (top : Ds_baire_top_d I ω B σ) (ub : Ub_top_d hM ω B σ A)
    {b V W θ} (model : Smem_d I b V W) (rank : V_d I θ V)
    (native : (smdl_structure_l I (R := W) model.1.2.1).Models ZF)
    {w P R U : (smdl_structure_l I (R := W) model.1.2.1).Domain} (ew : w.val = ω) (eu : U.val = A)
    (clock : (smdl_structure_l I (R := W) model.1.2.1).IsOmega w)
    (O : Cond_order_d (smdl_structure_l I (R := W) model.1.2.1) P R P) :
    Ap_decide_d w U P R := by
  let N := smdl_structure_l I (R := W) model.1.2.1
  have full := smem_full_l I model (v_transitive_l I rank)
  have inj : Function.Injective (Subtype.val : N.Domain → M.Domain) := fun _ _ eq => Subtype.ext eq
  have sub (a : N.Domain) (y) (h : M.MemberSubset y a.val) : ∃ b : N.Domain, b.val = y :=
    ⟨⟨y,v_subset_mem_l I rank a.property h⟩,rfl⟩
  obtain ⟨_,_,top',ub'⟩ := ub_baire_pull_l native hM Subtype.val inj full sub (A := U)
    (B := B) (τ := σ) clock (ew.symm ▸ top) (ew.symm ▸ eu.symm ▸ ub)
  exact ap_decide_l native top' ub' O

theoremₛ ub_regular_l {ω η B σ A} (top : Ds_baire_top_d I ω B σ) (ub : Ub_top_d hM ω B σ A) :
    Rp_regular_d hM ω η B A := by
  refine ⟨ub.baire,ub.sub,?_⟩
  intro b V W θ model rank N native w d μ P R U ew _ eu clock _ prod r _
  exact (ub_rank_decide_l hM top ub model rank native ew eu clock (prod.order_l native)).ready_l

end YesMetaZFC.Model.Forcing.Internal
