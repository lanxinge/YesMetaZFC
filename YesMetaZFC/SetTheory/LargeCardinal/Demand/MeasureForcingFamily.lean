import YesMetaZFC.SetTheory.LargeCardinal.Demand.MeasureForcingComplement
import YesMetaZFC.SetTheory.LargeCardinal.Demand.MeasureRepresentationAgreement

/-! # 同池树族在实际扩张中的全部投影与互补方程 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal Descriptive Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- 整个原树族共用一次规范提升。地面任意一对互补树仍在原字母表上互补，
    原树族无需加入用于证明保持性的序数互补树。 -/
theorem rq_forcing_family_l {ω P Q F W U A τ κ : M.Domain}
    (hw : M.IsOmega ω) (pair : M.IsCartesianProduct I Q ω P) (words : Fseq_space_d I ω Q F)
    (small : M.CardinalLessOrEqual I U ω) (pool : Rq_complete_pool_d ω P κ U)
    (family : ∀ T, M.mem T W → Tree_d F T ∧ ∀ x,
      Tp_projection_d I ω ω Q F T x → Td_measured_projection_d ω P Q T U x)
    (pow : M.IsPowerSetOf A ω) (size : M.CardinalLessOrEqual I A τ)
    (oκ : M.IsOrdinal κ) (wκ : M.mem ω κ) (τκ : M.mem τ κ)
    {B R P' W' μ b : M.Domain} (O : Cond_order_d M B R B) {G : M.Domain → Prop} (gen : Generic_d M B R B G)
    (e : M.Domain → (extension_l M Z B R B G).Domain) (gb : G b) (ei : Function.Injective e)
    (ef : ∀ x y, (extension_l M Z B R B G).mem y (e x) ↔ ∃ d, M.mem d x ∧ e d = y)
    (ec : ∀ a t, Check_d M b a t → Qval_d M B R B G t (e a))
    (μκ : M.mem μ κ) (prod : M.IsCartesianProduct I P' ω B) (pow' : M.IsPowerSetOf W' P')
    (size' : M.CardinalLessOrEqual I W' μ) :
    let E := extension_l M Z B R B G
    let J := kp_pair_l (ZF.modelsKP (preserves_zf_l O Z gen))
    ∃ U', Rq_complete_pool_d (e ω) (e P) (e κ) U' ∧ E.CardinalLessOrEqual J U' (e ω) ∧
      (∀ T, E.mem T (e W) → Tree_d (e F) T ∧ ∀ x, Fn0_d (e ω) (e ω) x →
        (Tp_projection_d J (e ω) (e ω) (e Q) (e F) T x ↔
          Td_measured_projection_d (e ω) (e P) (e Q) T U' x)) ∧
      (∀ T S, M.mem T W → M.mem S W →
        (∀ x, Fn0_d ω ω x → (Tp_projection_d I ω ω Q F T x ↔ ¬ Tp_projection_d I ω ω Q F S x)) →
        ∀ x, Fn0_d (e ω) (e ω) x →
          (Tp_projection_d J (e ω) (e ω) (e Q) (e F) (e T) x ↔
            ¬ Tp_projection_d J (e ω) (e ω) (e Q) (e F) (e S) x)) := by
  let E := extension_l M Z B R B G
  let ZE := preserves_zf_l O Z gen
  let KE := ZF.modelsKP ZE
  let J := kp_pair_l KE
  obtain_dep ⟨L,i,θ,C,D,Λ,Q',F',seq,index,budget,chart,_,pair',words',complements⟩ :=
    rq_measured_complements_l Z CM hw small pow size oκ τκ wκ pool
  obtain_dep ⟨U',pool',count,all⟩ := rq_forcing_complements_l CM O gen gb ei ef ec hw oκ wκ μκ prod pow' size'
    seq index small pool chart budget pair' words'
  have hw' := image_omega_l (hEN := ZE.1) e ei ef Z (internal_foundation_l O Z gen) hw
    (fun x => KP.difference_exists_d KE x (e ω))
  have truth (T : M.Domain) (tW : M.mem T W) x (hx : Fn0_d ω ω x) :
      Tp_projection_d I ω ω Q F T x ↔ Td_measured_projection_d ω P Q T U x :=
    ⟨(family T tW).2 x,fun h => h.branch_l Z CM hw pair words hx⟩
  have read (T : M.Domain) (tW : M.mem T W) :
      ∃ S, Tree_d F' S ∧
        (∀ x, Fn0_d ω ω x → (Tp_projection_d I ω ω Q' F' S x ↔ ¬ Tp_projection_d I ω ω Q F T x)) ∧
        ∀ x, Fn0_d (e ω) (e ω) x →
          (Tp_projection_d J (e ω) (e ω) (e Q) (e F) (e T) x ↔ Td_measured_projection_d (e ω) (e P) (e Q) (e T) U' x) ∧
          (Tp_projection_d J (e ω) (e ω) (e Q') (e F') (e S) x ↔ ¬ Tp_projection_d J (e ω) (e ω) (e Q) (e F) (e T) x) := by
    obtain_dep ⟨S,tree,nodes,neg⟩ := complements Q T
    exact ⟨S,tree,fun x hx => (neg x hx).trans (not_congr (truth T tW x hx).symm),
      all pair words (family T tW).1 nodes (truth T tW)⟩
  refine ⟨U',pool',count,?_,?_⟩
  · intro T hT
    obtain ⟨T,tW,rfl⟩ := (ef W T).mp hT
    obtain_dep ⟨_,_,_,exact⟩ := read T tW
    exact ⟨image_tree_l e ei ef (family T tW).1,fun x hx => (exact x hx).1⟩
  · intro T S tW sW ground x hx
    obtain_dep ⟨C,tC,negT,t⟩ := read T tW
    obtain_dep ⟨D,tD,negS,s⟩ := read S sW
    have same y (hy : Fn0_d ω ω y) : Tp_projection_d I ω ω Q F S y ↔ Tp_projection_d I ω ω Q' F' C y :=
      Classical.not_not.symm.trans ((not_congr (ground y hy)).symm.trans (negT y hy).symm)
    have inv y (hy : Fn0_d ω ω y) : Tp_projection_d I ω ω Q F T y ↔ ¬ Tp_projection_d I ω ω Q' F' C y :=
      Classical.not_not.symm.trans (not_congr (negT y hy).symm)
    have cover (A B : Prop) (h : B ↔ ¬ A) : A ∨ B :=
      (Classical.em A).elim Or.inl (fun no => .inr (h.mpr no))
    have eq := rq_projection_equal_image_l Z ZE e ei ef hw hw' (ZFC.dc_l I CM hw)
      pair pair' pair' pair words words' words' words (family S sW).1 tD tC (family T tW).1
      same negS inv (fun y hy => cover _ _ (s y hy).2)
      (fun y hy => (cover _ _ (t y hy).2).symm) x
    exact Classical.not_not.symm.trans (not_congr ((t x hx).2.symm.trans eq.symm))

end YesMetaZFC.SetTheory.LargeCardinal
