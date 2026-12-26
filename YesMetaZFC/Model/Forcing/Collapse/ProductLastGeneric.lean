import YesMetaZFC.Model.Forcing.Collapse.ProductGroundGeneric
import YesMetaZFC.Model.Forcing.Boolean.DenseGround
import YesMetaZFC.Model.Forcing.Boolean.ExtensionRealization
import YesMetaZFC.Model.Forcing.Extension.Choice
open scoped YesMetaZFC.Tactic.Slim

/-! # 任意指定坍缩坐标上的泛型延长

先取该坐标的泛型，再在其扩张内补齐它前面的整个有限块。
两次稠密图回拉给出同一地参数上的后继前缀泛型。
-/
namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)
local_alias "I" => kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))

theoremₛ Prod_d.flip_l {C S B U P R Q T}
    (left : Prod_d hZF C S B U P R) (right : Prod_d hZF B U C S Q T)
    (O : Cond_order_d M Q T Q) : ∃ F, Dmap_d P R P Q T Q F := by
  have hE := hZF.1
  letₛ (point) F := ⟪v ∈ P ↦ w ∈ Q | ∃ c b, KPair_d(v, c, b) ∧ KPair_d(w, b, c)⟫ using I with fn, edges
  case value =>
    intro v hv
    obtain ⟨c,hc,b,hb,pair⟩ := (left.pair v).mp hv
    obtain ⟨w,swap⟩ := (I).total b c
    refine ⟨w,(right.pair w).mpr ⟨b,hb,c,hc,swap⟩,⟨c,b,pair,swap⟩,?_⟩
    rintro z ⟨c',b',pair',swap'⟩
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M pair pair'
    exact (I).unique swap swap'
  have nz {x A : M.Domain} (hx : M.mem x A) : x ≠ A := fun e => KP.mem_irrefl_d (ZF.modelsKP hZF) A (e ▸ hx)
  refine ⟨F,dmap_of_order_l O (fun v hv _ => (fn.2.2 v hv).imp fun _ h => h.2)
    (fun _ _ h => ⟨⟨fn.input_mem_of_pairMember h,nz (fn.input_mem_of_pairMember h)⟩,
      fn.output_mem_of_pairMember h,nz (fn.output_mem_of_pairMember h)⟩) fn.1.2 ?_ ?_⟩
  · intro v v' w w' vw vw'
    obtain ⟨hv,c,b,p,q⟩ := (edges v w).mp vw
    obtain ⟨hv',c',b',p',q'⟩ := (edges v' w').mp vw'
    rw [left.pair_order_l hZF hv hv' p p',
      right.pair_order_l hZF (fn.output_mem_of_pairMember vw) (fn.output_mem_of_pairMember vw') q q']
    exact and_comm
  · intro w hw _
    obtain ⟨b,hb,c,hc,swap⟩ := (right.pair w).mp hw
    obtain ⟨v,pair⟩ := (I).total c b
    exact ⟨v,w,(edges v w).mpr ⟨(left.pair v).mpr ⟨c,hc,b,hb,pair⟩,c,b,pair,swap⟩,O.refl w hw⟩

theoremₛ Dmap_d.pull_over_l {P R Q T F} (map : Dmap_d P R P Q T Q F)
    (O : Cond_order_d M P R P) (L : Cond_order_d M Q T Q)
    {G} (generic : Generic_d M Q T Q G) :
    Generic_d M P R P (Pull_generic_d M F G) ∧
      Miso_over_d (Internal.extension_l M hZF P R P (Pull_generic_d M F G)) (Internal.extension_l M hZF Q T Q G)
        (Gval_d M P R P (Pull_generic_d M F G)) (Gval_d M Q T Q G) := by
  obtainₛ b from generic.inhabited
  have reg := map.regular_l L
  have hit := reg.dense_hit_l hZF L generic hb (fun q hq => map.dense q hq.1 hq.2.1)
  exact ⟨reg_generic_l O L hZF reg generic hit,map.ground_l hZF O L generic⟩

/-- 末坐标先给定，前面的块取可数泛型。保留小扩张的成员满像。 -/
theoremₛ Fp_prefix_d.last_generic_l {ω A i m C S D V κ B U W o}
    (stage : Fp_prefix_d hZF ω A i C S) (next : Fp_prefix_d hZF ω A m D V)
    (hw : M.IsOmega ω) (hi : M.mem i ω) (hm : M.mem m ω) (succ : M.SuccessorOf m i)
    (fa : M.IsSetFunctionFromTo I A ω W) (alphabet : Entry_d M i κ A)
    (space : Fseq_space_d I ω κ B) (L : Cond_order_d M B U B)
    (order : ∀ s t, Entry_d M s t U ↔ M.mem s B ∧ M.mem t B ∧ M.MemberSubset t s)
    (s : Nat → M.Domain) (onto : Function.Surjective s) {G} (g : Generic_d M B U B G)
    (ho : M.mem o B) (top : ∀ p, M.mem p B → Entry_d M p o U) :
    ∃ H, Generic_d M D V D H ∧
      ∃ e : (Internal.extension_l M hZF B U B G).Domain → (Internal.extension_l M hZF D V D H).Domain,
        Function.Injective e ∧ (∀ a y, y ∈ e a ↔ ∃ z, z ∈ a ∧ e z = y) ∧
        ∀ a y, Gval_d M B U B G a y → Gval_d M D V D H a (e y) := by
  have O := stage.order_l hZF
  have O' := next.order_l hZF
  obtainₛ b from g.inhabited
  have accept := g.upward b o hb ho (top b (g.proper b hb).1)
  haveₛ⟨j,checks,full,inj⟩ := check_map_l L hZF g accept
  let E := Internal.extension_l M hZF B U B G
  have hE := preserves_zf_l L hZF g
  haveₛ old := image_cond_order_l via [ZF.modelsKP hZF,hE.1,O]
  obtain ⟨t,ht,_⟩ := stage.top_l hZF hw hi fa
  have pos : E.mem (j t) (j C) := (image_member_l j inj full).mpr ht
  haveₛ⟨enum,covers⟩ := extension_countable_l hZF (B := B) (R := U) (z := B) (G := G) s onto
  obtain ⟨K,gen,_⟩ := internal_generic_l old enum covers pos
    (fun eq => KP.mem_irrefl_d (ZF.modelsKP hE) (j C) (eq ▸ pos))
  obtain ⟨P,R,F,left,OP,_,_,map⟩ := stage.successor_map_l hZF next hw hi hm succ fa.1 alphabet space L order
  obtain ⟨Q,T,right,OQ⟩ := product_order_l hZF L O
  obtain ⟨f,swap⟩ := left.flip_l hZF right OQ
  obtain ⟨gQ,isoQ⟩ := right.extension_l hZF L O OQ top g accept j checks (fun _ _ _ _ => Iff.rfl) old gen
  obtain ⟨gP,isoP⟩ := swap.pull_over_l hZF OP OQ gQ
  obtain ⟨gD,isoD⟩ := map.pull_over_l hZF O' OP gP
  have iso := isoD.trans_l (isoP.trans_l isoQ)
  obtain ⟨e,ei,ef,over,_⟩ := iso.realize_l hE old gen (preserves_zf_l O' hZF gD).1
  refine ⟨_,gD,e,ei,ef,fun a y hy => ?_⟩
  have eq := (gval_check_map_l L hZF g accept j checks a y).mp hy
  exact (over a (e y)).mpr (congrArg e eq)

end YesMetaZFC.Model.Forcing.Internal
