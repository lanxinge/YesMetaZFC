import YesMetaZFC.SetTheory.Pmax.Condition.FamilyOuterHull
import YesMetaZFC.SetTheory.Pmax.Condition.ConditionAbsolute
import YesMetaZFC.SetTheory.Pmax.Condition.WitnessPrepared
import YesMetaZFC.SetTheory.Pmax.Condition.WitnessGround
import YesMetaZFC.Model.Forcing.Ground.Ordinals

/-! # W3：实际外部小泛型扩张中的见证加强 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Ideal Relative Descriptive LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- 在同一个实际扩张取自己的两个 Hartogs 高度，将旧条件送入扩张，
    调用外部见证，再用原树族及其真正的提升池取得加强。 -/
theorem co_witness_outer_l {ω Ω Λ A V W τ Y W' ρ B R b z p x : M.Domain}
    (d : Co_family_budget_d CM ω Ω Λ A) (wf : WellFounded M.mem)
    (hw : M.IsOmega ω) (hΩ : M.IsHartogsNumber I Ω ω) (zero : ∀ y, ¬ M.mem y z)
    (P : Co_pmax_condition_d Z ω Ω z p) (xP : M.mem x P.D) (ψ : Co_matrix_m 2)
    (ad : Acc M.mem d.η) (rank : V_d I d.η V) (bV : M.mem B V) (rV : M.mem R V)
    (oβ : M.IsOrdinal d.β) (pow : M.IsPowerSetOf W ω) (size : M.CardinalLessOrEqual I W τ) (τβ : M.mem τ d.β)
    (prod : M.IsCartesianProduct I Y ω B) (pow' : M.IsPowerSetOf W' Y)
    (size' : M.CardinalLessOrEqual I W' ρ) (ρβ : M.mem ρ d.β)
    (O : Cond_order_d M B R B) {G : M.Domain → Prop} (gen : Generic_d M B R B G)
    (e : M.Domain → (extension_l M Z B R B G).Domain) (gb : G b) (ei : Function.Injective e)
    (ef : ∀ a v, (extension_l M Z B R B G).mem v (e a) ↔ ∃ c, M.mem c a ∧ e c = v)
    (ec : ∀ a t, Check_d M b a t → Qval_d M B R B G t (e a))
    (witness :
      let E := extension_l M Z B R B G
      let J := kp_pair_l (ZF.modelsKP (preserves_zf_l O Z gen))
      ∀ {ν μ A' NS : E.Domain}, E.IsHartogsNumber J ν (e ω) → E.IsHartogsNumber J μ ν →
        (∀ y, E.mem y A' ↔ Tp_projection_d J (e ω) (e ω) (e d.Q) (e d.F) (e d.Tpos) y) →
        Ns_ideal_d ν NS → ∀ u, Hmem_d J μ u →
          ∃ y, Hmem_d J μ y ∧ Co_matrix_truth_d NS A' ψ (Fin.cases u (fun _ => y))) :
    let E := extension_l M Z B R B G
    let CE := preserves_zfc_l O CM gen
    let ZE := preserves_zf_l O Z gen
    let J := kp_pair_l (ZF.modelsKP ZE)
    ∃ (Ω' A' : E.Domain) (P' : Co_pmax_condition_d ZE (e ω) Ω' (e z) (e p)),
      E.IsHartogsNumber J Ω' (e ω) ∧ P'.D = e P.D ∧ P'.c = e P.c ∧
      P'.k.val = e P.k.val ∧ P'.J.val = e P.J.val ∧ P'.a.val = e P.a.val ∧
      (∀ y, E.mem y A' ↔ Tp_projection_d J (e ω) (e ω) (e d.Q) (e d.F) (e d.Tpos) y) ∧
      (∀ n (φ : Kh_form_m n) (v : Fin n → M.Domain), (∀ i, Hmem_d I Ω (v i)) →
        (Kh_truth_d A (Hmem_d I Ω) φ v ↔ Kh_truth_d A' (Hmem_d J Ω') φ (e ∘ v))) ∧
      ∃ (q s a : E.Domain) (v : Fin 29 → E.Domain) (Q : Co_prepared_q_d CE (e ω) Ω' A' (e z) P'.D (e p) s a v),
        ∃ code : Rt_tuple_d (fun i : Fin 3 => [Q.D,Q.J.val,Q.a.val].get i) q,
          v 8 = e z ∧ v 9 = e P.k.val ∧ v 10 = e P.J.val ∧ v 25 = e P.c ∧ v 26 = e P.a.val ∧
          Kh_counted_in_d Q.D (e ω) (e p) ∧
          Co_strength_at_d ZE P' (Q.condition_l CE code) (v 23) ∧
          Co_witness_in_d (ZF.modelsKP ZE) ψ Q.D Q.k.val (v 23) Q.J.val Q.A₀ (e x) := by
  let E := extension_l M Z B R B G
  let CE := preserves_zfc_l O CM gen
  let ZE := preserves_zf_l O Z gen
  let J := kp_pair_l (ZF.modelsKP ZE)
  obtain_dep ⟨ν,A',d',hν,_,_,proj,_,truth⟩ :=
    co_family_budget_image_l CM d hw hΩ ad rank bV rV oβ pow size τβ prod pow' size' ρβ O gen e gb ei ef ec
  have hw' := d'.baire.1
  have wf' := extension_wellFounded_l O Z gen (gen.proper b gb).1 e ec ef ei wf
  obtain_dep ⟨g,id⟩ := ZF.exists_identityBijection Z I ω
  obtain_dep ⟨g',id'⟩ := ZF.exists_identityBijection ZE J (e ω)
  have wΩ := (hΩ.2 ω (hw.isOrdinal K)).mpr ⟨g,id.1⟩
  have wν := (hν.2 (e ω) (hw'.isOrdinal (ZF.modelsKP ZE))).mpr ⟨g',id'.1⟩
  have hc : Kh_counted_d ω = Hmem_d I Ω := funext fun a => propext (kc_cover_hmem_l Z (x := a) hΩ wΩ)
  have hc' : Kh_counted_d (e ω) = Hmem_d J ν := funext fun a => propext (kc_cover_hmem_l ZE (x := a) hν wν)
  obtain_dep ⟨P',same,cp,_,kp',jp,ap⟩ := co_condition_hc_image_l e ei ef CM CE wf wf' hw hw' hΩ hν zero P
    (fun v h => hc.symm ▸ hc'.symm ▸ truth 7 co_iterable_hc_m v (hc ▸ h))
  have xP' : E.mem (e x) P'.D := same.symm ▸ (image_member_l e ei ef).mpr xP
  have z' y : ¬ E.mem y (e z) := fun h => (ef z y).mp h |>.elim fun a ha => zero a ha.1
  obtain ⟨μ,hμ⟩ := ZF.exists_hartogsNumber ZE J ν
  obtain_dep ⟨q,s,a,v,Q,code,hz,hk,hJ,hc,ha,small,lt,proof⟩ :=
    co_witness_prepared_l CE d' hw' wf' hν hμ z' P' xP' ψ (fun _ ns => witness hν hμ proj ns)
  exact_pack ⟨ν,A',P',hν,same,cp,kp',jp,ap,proj,truth,q,s,a,v,Q,code,
    hz,hk.trans kp',hJ.trans jp,hc.trans cp,ha.trans ap,small,lt,proof⟩

/-- 同一个外部小泛型给出地面有限存在句。这里只反射原档案、参数迹检验和有界见证。 -/
theorem co_witness_outer_reflect_l {ω Ω Λ A V W τ Y W' ρ B R b z p x S L C : M.Domain}
    (d : Co_family_budget_d CM ω Ω Λ A) (wf : WellFounded M.mem)
    (hw : M.IsOmega ω) (hΩ : M.IsHartogsNumber I Ω ω) (zero : ∀ y, ¬ M.mem y z)
    (P : Co_pmax_condition_d Z ω Ω z p) (xP : M.mem x P.D) (ψ : Co_matrix_m 2)
    (pair : M.IsCartesianProduct I S ω ω) (letters : M.IsCartesianProduct I L ω S) (codes : Scode_d I ω C)
    (ad : Acc M.mem d.η) (rank : V_d I d.η V) (bV : M.mem B V) (rV : M.mem R V)
    (oβ : M.IsOrdinal d.β) (pow : M.IsPowerSetOf W ω) (size : M.CardinalLessOrEqual I W τ) (τβ : M.mem τ d.β)
    (prod : M.IsCartesianProduct I Y ω B) (pow' : M.IsPowerSetOf W' Y)
    (size' : M.CardinalLessOrEqual I W' ρ) (ρβ : M.mem ρ d.β)
    (O : Cond_order_d M B R B) {G : M.Domain → Prop} (gen : Generic_d M B R B G)
    (e : M.Domain → (extension_l M Z B R B G).Domain) (gb : G b) (ei : Function.Injective e)
    (ef : ∀ a v, (extension_l M Z B R B G).mem v (e a) ↔ ∃ c, M.mem c a ∧ e c = v)
    (ec : ∀ a t, Check_d M b a t → Qval_d M B R B G t (e a))
    (witness :
      let E := extension_l M Z B R B G
      let J := kp_pair_l (ZF.modelsKP (preserves_zf_l O Z gen))
      ∀ {ν μ A' NS : E.Domain}, E.IsHartogsNumber J ν (e ω) → E.IsHartogsNumber J μ ν →
        (∀ y, E.mem y A' ↔ Tp_projection_d J (e ω) (e ω) (e d.Q) (e d.F) (e d.Tpos) y) →
        Ns_ideal_d ν NS → ∀ u, Hmem_d J μ u →
          ∃ y, Hmem_d J μ y ∧ Co_matrix_truth_d NS A' ψ (Fin.cases u (fun _ => y))) :
    Kh_truth_d A (Hmem_d I Ω) (co_witness_reflect_m ψ)
      (co_rw_source_l ω z p x P.c P.k.val P.J.val P.a.val S L C) := by
  let E := extension_l M Z B R B G
  let CE := preserves_zfc_l O CM gen
  let ZE := preserves_zf_l O Z gen
  let K₀ := ZF.modelsKP ZE
  let J := kp_pair_l K₀
  obtain_dep ⟨ν,A',P',hν,same,cp,kp',jp,ap,_,truth,q,s,a,v,Q,code,hz,hk,hJ,hc,ha,_,_,proof⟩ :=
    co_witness_outer_l CM d wf hw hΩ zero P xP ψ ad rank bV rV oβ pow size τβ prod pow' size' ρβ
      O gen e gb ei ef ec witness
  have wf' := extension_wellFounded_l O Z gen (gen.proper b gb).1 e ec ef ei wf
  have hw' := image_omega_l (hEN := ZE.1) e ei ef Z (internal_foundation_l O Z gen) hw
    (fun x => KP.difference_exists_d K₀ x (e ω))
  have zero' y : ¬ E.mem y (e z) := fun h => (ef z y).mp h |>.elim fun a ha => zero a ha.1
  have xP' : E.mem (e x) P'.D := same.symm ▸ (image_member_l e ei ef).mpr xP
  have move {a b c : M.Domain} (p : M.IsCartesianProduct I a b c) : E.IsCartesianProduct J (e a) (e b) (e c) :=
    image_product_l (hEN := ZE.1) (hPN := KP.exists_pair K₀) e ei ef p
  have put := Q.reflect_sentence_l CE wf' hw' hν zero' P' xP' code
    (move pair) (move letters) (Internal.image_scode_l e ei ef Z ZE hw hw' codes)
    hz (hk.trans kp'.symm) (hJ.trans jp.symm) (hc.trans cp.symm) (ha.trans ap.symm) ψ proof
  let u := co_rw_source_l ω z p x P.c P.k.val P.J.val P.a.val S L C
  have own := co_rw_source_hc_l CM hw hΩ zero P xP pair letters codes
  have pe : co_rw_source_l (e ω) (e z) (e p) (e x) P'.c P'.k.val P'.J.val P'.a.val (e S) (e L) (e C) = e ∘ u := by
    rw [cp,kp',jp,ap]
    funext i
    exact List.getElem_map e (l := [ω,z,p,x,P.c,P.k.val,P.J.val,P.a.val,S,L,C]) (h := i.isLt)
  exact (truth 11 (co_witness_reflect_m ψ) u own).mpr (pe ▸ put)

/-- 实际小泛型中的见证给出地面严格加强。有限反射后再次准备，
    在同一个地面条件中取得指定取值、实际见证及全部参数正确性。 -/
theorem co_witness_outer_ground_l {ω Ω Λ A V W τ Y W' ρ B R b z p x : M.Domain}
    (d : Co_family_budget_d CM ω Ω Λ A) (wf : WellFounded M.mem)
    (hw : M.IsOmega ω) (hΩ : M.IsHartogsNumber I Ω ω) (zero : ∀ y, ¬ M.mem y z)
    (P : Co_pmax_condition_d Z ω Ω z p) (xP : M.mem x P.D) (ψ : Co_matrix_m 2)
    (ad : Acc M.mem d.η) (rank : V_d I d.η V) (bV : M.mem B V) (rV : M.mem R V)
    (oβ : M.IsOrdinal d.β) (pow : M.IsPowerSetOf W ω) (size : M.CardinalLessOrEqual I W τ) (τβ : M.mem τ d.β)
    (prod : M.IsCartesianProduct I Y ω B) (pow' : M.IsPowerSetOf W' Y)
    (size' : M.CardinalLessOrEqual I W' ρ) (ρβ : M.mem ρ d.β)
    (O : Cond_order_d M B R B) {G : M.Domain → Prop} (gen : Generic_d M B R B G)
    (e : M.Domain → (extension_l M Z B R B G).Domain) (gb : G b) (ei : Function.Injective e)
    (ef : ∀ a v, (extension_l M Z B R B G).mem v (e a) ↔ ∃ c, M.mem c a ∧ e c = v)
    (ec : ∀ a t, Check_d M b a t → Qval_d M B R B G t (e a))
    (witness :
      let E := extension_l M Z B R B G
      let J := kp_pair_l (ZF.modelsKP (preserves_zf_l O Z gen))
      ∀ {ν μ A' NS : E.Domain}, E.IsHartogsNumber J ν (e ω) → E.IsHartogsNumber J μ ν →
        (∀ y, E.mem y A' ↔ Tp_projection_d J (e ω) (e ω) (e d.Q) (e d.F) (e d.Tpos) y) →
        Ns_ideal_d ν NS → ∀ u, Hmem_d J μ u →
          ∃ y, Hmem_d J μ y ∧ Co_matrix_truth_d NS A' ψ (Fin.cases u (fun _ => y))) :
    ∃ (q s a : M.Domain) (v : Fin 29 → M.Domain) (X p₀ : M.Domain)
      (Q : Co_prepared_q_d CM ω Ω A z X p₀ s a v),
      ∃ (code : Rt_tuple_d (fun i : Fin 3 => [Q.D,Q.J.val,Q.a.val].get i) q) (j : M.Domain),
        Kh_counted_in_d Q.D ω p ∧ Co_strength_at_d Z P (Q.condition_l CM code) j ∧
        Co_witness_in_d K ψ Q.D Q.k.val j Q.J.val Q.A₀ x := by
  obtain_dep ⟨S,pair⟩ := KP.kprod_exists_l K ω ω
  obtain_dep ⟨L,letters⟩ := KP.kprod_exists_l K ω S
  obtain_dep ⟨C,codes⟩ := scode_exists_l I Z hw
  let u := co_rw_source_l ω z p x P.c P.k.val P.J.val P.a.val S L C
  have own := co_rw_source_hc_l CM hw hΩ zero P xP pair letters codes
  have put := co_witness_outer_reflect_l CM d wf hw hΩ zero P xP ψ pair letters codes
    ad rank bV rV oβ pow size τβ prod pow' size' ρβ O gen e gb ei ef ec witness
  obtain_dep ⟨w,h⟩ := (co_witness_reflect_iff_l CM wf hw hΩ ψ u rfl zero own pair letters codes).mp put
  exact co_witness_ground_prepare_l CM d wf hw hΩ zero P xP pair letters codes ψ h

end YesMetaZFC.SetTheory.Pmax
