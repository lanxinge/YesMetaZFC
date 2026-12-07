import YesMetaZFC.SetTheory.LargeCardinal.Demand.MeasureProjection
import YesMetaZFC.SetTheory.LargeCardinal.Demand.MeasureForcingComplement
import YesMetaZFC.SetTheory.LargeCardinal.Demand.MeasureRepresentationAgreement

/-! # 实数量词与独立地面表示在同一个实际小泛型扩张中一致 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal Descriptive Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- 任一可数测度表示都有固定的地面互补树。沿实际规范地面像保持同一对树。 -/
theorem rq_bounded_complement_l {ω P Q F T U W τ κ : M.Domain}
    (hw : M.IsOmega ω) (pair : M.IsCartesianProduct I Q ω P)
    (words : Fseq_space_d I ω Q F) (tree : Tree_d F T) (small : M.CardinalLessOrEqual I U ω)
    (pow : M.IsPowerSetOf W ω) (size : M.CardinalLessOrEqual I W τ)
    (oκ : M.IsOrdinal κ) (wκ : M.mem ω κ) (τκ : M.mem τ κ)
    (pool : Rq_complete_pool_d ω P κ U)
    (truth : ∀ x, Fn0_d ω ω x → (Tp_projection_d I ω ω Q F T x ↔ Td_measured_projection_d ω P Q T U x)) :
    ∃ Λ Q' H S, M.IsCartesianProduct I Q' ω Λ ∧ Fseq_space_d I ω Q' H ∧ Tree_d H S ∧
      (∀ x, Fn0_d ω ω x → (Tp_projection_d I ω ω Q' H S x ↔ ¬ Tp_projection_d I ω ω Q F T x)) ∧
      ∀ {B R V W' μ b} (O : Cond_order_d M B R B) {G} (gen : Generic_d M B R B G),
        let E := extension_l M Z B R B G
        let ZE := preserves_zf_l O Z gen
        let J := kp_pair_l (ZF.modelsKP ZE)
        ∀ (e : M.Domain → E.Domain), G b → Function.Injective e →
          (∀ a x, E.mem x (e a) ↔ ∃ c, M.mem c a ∧ e c = x) →
          (∀ a t, Check_d M b a t → Qval_d M B R B G t (e a)) →
          M.mem μ κ → M.IsCartesianProduct I V ω B → M.IsPowerSetOf W' V → M.CardinalLessOrEqual I W' μ →
          ∃ U', Rq_complete_pool_d (e ω) (e P) (e κ) U' ∧
            ∀ x, Fn0_d (e ω) (e ω) x →
              (Tp_projection_d J (e ω) (e ω) (e Q) (e F) (e T) x ↔
                Td_measured_projection_d (e ω) (e P) (e Q) (e T) U' x) ∧
              (Tp_projection_d J (e ω) (e ω) (e Q') (e H) (e S) x ↔
                ¬ Tp_projection_d J (e ω) (e ω) (e Q) (e F) (e T) x) := by
  obtain_dep ⟨L,i,θ,C,J,Λ,Q',H,seq,index,budget,chart,_,pair',words',complements⟩ :=
    rq_measured_complements_l Z CM hw small pow size oκ τκ wκ pool
  obtain_dep ⟨S,tree',nodes,neg⟩ := complements Q T
  refine_pack ⟨Λ,Q',H,S,pair',words',tree',fun x hx => (neg x hx).trans (not_congr (truth x hx).symm),?_⟩
  intro B R V W' μ b O G gen
  dsimp only
  intro e gb ei ef ec μκ vp wp wsize
  obtain_dep ⟨U',pool',_,all⟩ := rq_forcing_complements_l CM O gen gb ei ef ec hw oκ wκ μκ vp wp wsize seq index small pool
    chart budget pair' words'
  exact ⟨U',pool',all pair words tree nodes truth⟩

/-- 若一个地面测度表示的正投影等于实际实数量词，扩张中它仍等于该量词。
    两份地面秩和共同的名字预算允许见证实数在扩张中新出现。 -/
theorem rq_forcing_exists_l {ω P Q F T U J P₀ Q₀ F₀ T₀ U₀ W τ κ : M.Domain}
    (hw : M.IsOmega ω) (pair : M.IsCartesianProduct I Q ω P) (digits : Npair_d I ω J)
    (words : Fseq_space_d I ω Q F) (tree : Tree_d F T) (small : M.CardinalLessOrEqual I U ω)
    (pool : Rq_complete_pool_d ω P κ U)
    (truth : ∀ x, Fn0_d ω ω x → (Tp_projection_d I ω ω Q F T x ↔ Td_measured_projection_d ω P Q T U x))
    (pair₀ : M.IsCartesianProduct I Q₀ ω P₀) (words₀ : Fseq_space_d I ω Q₀ F₀) (tree₀ : Tree_d F₀ T₀)
    (small₀ : M.CardinalLessOrEqual I U₀ ω) (pool₀ : Rq_complete_pool_d ω P₀ κ U₀)
    (truth₀ : ∀ x, Fn0_d ω ω x → (Tp_projection_d I ω ω Q₀ F₀ T₀ x ↔ Td_measured_projection_d ω P₀ Q₀ T₀ U₀ x))
    (same : ∀ x, Fn0_d ω ω x →
      (Tp_projection_d I ω ω Q₀ F₀ T₀ x ↔ ∃ y r, Fn0_d ω ω y ∧ Rp_d I J x y r ∧
        Tp_projection_d I ω ω Q F T r))
    (pow : M.IsPowerSetOf W ω) (size : M.CardinalLessOrEqual I W τ)
    (oκ : M.IsOrdinal κ) (wκ : M.mem ω κ) (τκ : M.mem τ κ)
    {B R V W' μ b : M.Domain} (O : Cond_order_d M B R B) {G : M.Domain → Prop} (gen : Generic_d M B R B G)
    (e : M.Domain → (extension_l M Z B R B G).Domain) (gb : G b) (ei : Function.Injective e)
    (ef : ∀ a x, (extension_l M Z B R B G).mem x (e a) ↔ ∃ c, M.mem c a ∧ e c = x)
    (ec : ∀ a t, Check_d M b a t → Qval_d M B R B G t (e a))
    (μκ : M.mem μ κ) (vp : M.IsCartesianProduct I V ω B) (wp : M.IsPowerSetOf W' V)
    (wsize : M.CardinalLessOrEqual I W' μ) :
    let ZE := preserves_zf_l O Z gen
    let I' := kp_pair_l (ZF.modelsKP ZE)
    ∀ x, Fn0_d (e ω) (e ω) x →
      (Tp_projection_d I' (e ω) (e ω) (e Q₀) (e F₀) (e T₀) x ↔
        ∃ y r, Fn0_d (e ω) (e ω) y ∧ Rp_d I' (e J) x y r ∧
          Tp_projection_d I' (e ω) (e ω) (e Q) (e F) (e T) r) := by
  let E := extension_l M Z B R B G
  let ZE := preserves_zf_l O Z gen
  let KE := ZF.modelsKP ZE
  obtain_dep ⟨C,D,L,f,H,S,U',letters,words',pull,tree',small',pool',truth'⟩ :=
    rq_real_projection_l Z CM hw pair digits words tree small pool truth
  obtain_dep ⟨Λ₀,V₀,H₀,S₀,p₀,w₀,t₀,neg₀,force₀⟩ :=
    rq_bounded_complement_l CM hw pair₀ words₀ tree₀ small₀ pow size oκ wκ τκ pool₀ truth₀
  obtain_dep ⟨Λ,V₁,H₁,S₁,p₁,w₁,t₁,neg₁,force₁⟩ :=
    rq_bounded_complement_l CM hw letters.new words' tree' small' pow size oκ wκ τκ pool' truth'
  obtain_dep ⟨_,_,exact₀⟩ := force₀ O gen e gb ei ef ec μκ vp wp wsize
  obtain_dep ⟨_,_,exact₁⟩ := force₁ O gen e gb ei ef ec μκ vp wp wsize
  have wE := image_omega_l (hEN := ZE.1) e ei ef Z (internal_foundation_l O Z gen) hw
    (fun x => KP.difference_exists_d KE x (e ω))
  have agree := rq_projection_equal_image_l Z ZE e ei ef hw wE (ZFC.dc_l I CM hw)
    pair₀ p₀ letters.new p₁ words₀ w₀ words' w₁ tree₀ t₀ tree' t₁
    (fun x hx => (same x hx).trans (letters.projection_l Z hw words words' pull hx).symm)
    (fun x hx => neg₀ x hx) (fun x hx => neg₁ x hx)
    (fun x hx => (Classical.em (_ : Prop)).elim Or.inl (fun no => .inr ((exact₀ x hx).2.mpr no)))
    (fun x hx => (Classical.em (_ : Prop)).elim Or.inl (fun no => .inr ((exact₁ x hx).2.mpr no)))
  have lE := letters.image_l Z ZE e ei ef
  have pullE := image_tree_pullback_l Z ZE e ei ef letters.bij.1.1 words pull
  have ws := image_fseq_l Z ZE e ei ef hw wE words
  have ws' := image_fseq_l Z ZE e ei ef hw wE words'
  exact fun x hx => (agree x).trans (lE.projection_l ZE wE ws ws' pullE hx)

end YesMetaZFC.SetTheory.LargeCardinal
