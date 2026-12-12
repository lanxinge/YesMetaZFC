import YesMetaZFC.SetTheory.CumulativeFunction
import YesMetaZFC.SetTheory.Card.CountableUnion
import YesMetaZFC.SetTheory.Card.FiniteImage

/-! # 遗传有限层的实际可数编号 -/
namespace YesMetaZFC.SetTheory
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}}

namespace ZF

/-- 一次插入把幂集分成原幂集及其加点像，故内部有限集的幂集仍有限。 -/
theorem finite_power_l (z : M.Models ZF) {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
    {ω X P : M.Domain} (hw : M.IsOmega ω) (fin : Finite_d I ω X)
    (power : M.IsPowerSetOf P X) : Finite_d I ω P := by
  let kp := ZF.modelsKP z
  let ρ : Env M 1 := ⟨fun _ => ω,fun _ => ω⟩
  let φ : UnarySchema 1 := {code := closedₛ .forallE (.imp
    (.forallE (.iff (.mem .newest (.bound 1)) (Formula.subset .newest (.bound 2))))
    (finite_m 𝒞 (.bound 2) .newest))}
  have sat x : φ.denote ρ x ↔ ∀ p, M.IsPowerSetOf p x → Finite_d I ω p := by
    simp only [φ,schema_eval,Formula.satisfies_forall_iff,Formula.satisfies_imp_iff,
      Formula.satisfies_iff_iff,Formula.satisfies_mem_iff,Formula.satisfies_subset_iff,finite_sat_l I z.1]
    rfl
  apply (sat X).mp (finite_ind_l I z hw φ ρ ?_ ?_ X fin) P power
  · intro e empty
    apply (sat e).mpr
    intro p pe
    apply finite_insert_l I z hw (finite_empty_l I z hw empty)
    intro a
    exact (pe a).trans ⟨fun h => Or.inr (z.1.eq_of_same_members a e (fun t =>
      iff_of_false (fun ht => empty t (h t ht)) (empty t))),
      fun h t ht => h.elim (fun s => (empty a s).elim) (fun eq => eq ▸ ht)⟩
  · intro x a y _ ih ins
    apply (sat y).mpr
    intro p py
    obtain ⟨q,qx⟩ := exists_powerSet z x
    let ξ : Env M 1 := ⟨fun _ => a,fun _ => a⟩
    let ψ : BinarySchema 1 := {code := closedₛ .forallE (.iff (.mem .newest (.bound 1))
      (.disj (.mem .newest (.bound 2)) (Formula.extensionalEq .newest (.bound 3))))}
    have spec b c : ψ.denote ξ b c ↔ ∀ v, M.mem v c ↔ M.mem v b ∨ v = a := by
      simp only [ψ,schema_eval,Formula.satisfies_forall_iff,Formula.satisfies_iff_iff,
        Formula.satisfies_mem_iff,Formula.satisfies_disj_iff,Formula.satisfies_extensionalEq_iff_eq z.1]
      rfl
    have total b (_ : M.mem b q) : ∃ c, ψ.denote ξ b c :=
      (KP.exists_insert kp b a).imp (fun c => (spec b c).mpr)
    have unique b (_ : M.mem b q) c d (hc : ψ.denote ξ b c) (hd : ψ.denote ξ b d) : c = d :=
      z.1.eq_of_same_members c d fun v => ((spec b c).mp hc v).trans (((spec b d).mp hd v).symm)
    obtain ⟨w,image⟩ := exists_functionalImageOn z ψ ξ q total unique
    have fw := finite_defined_image_l I z hw ((sat x).mp ih q qx) ψ ξ total unique image
    apply finite_union_l I z hw ((sat x).mp ih q qx) fw
    intro t
    refine (py t).trans ⟨?_,?_⟩
    · intro sub
      classical
      by_cases at₀ : M.mem a t
      · obtain ⟨b,erase⟩ := erase_set_l z a t
        refine .inr ((image t).mpr ⟨b,(qx b).mpr (fun v hv => ?_), (spec b t).mpr (fun v => ?_)⟩)
        · obtain ⟨vt,ne⟩ := (erase v).mp hv
          exact ((ins v).mp (sub v vt)).elim id (fun e => (ne e).elim)
        · exact ⟨fun vt => (Classical.em (v = a)).elim Or.inr (fun ne => .inl ((erase v).mpr ⟨vt,ne⟩)),
            fun h => h.elim (fun hv => ((erase v).mp hv).1) (fun e => e.symm ▸ at₀)⟩
      · exact .inl ((qx t).mpr (fun v vt => ((ins v).mp (sub v vt)).elim id (fun e => (at₀ (e ▸ vt)).elim)))
    · rintro (tq | tw) v vt
      · exact (ins v).mpr (.inl ((qx t).mp tq v vt))
      · obtain_dep ⟨b,bq,h⟩ := (image t).mp tw
        exact (ins v).mpr (((spec b t).mp h v).mp vt |>.imp_left ((qx b).mp bq v))

/-- 极限秩层对两个已入层对象的无序对封闭。 -/
theorem v_doubleton_mem_l (z : M.Models ZF) {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
    {δ V a b p : M.Domain} (lim : M.IsLimitOrdinal δ) (rank : V_d I δ V)
    (aV : M.mem a V) (bV : M.mem b V) (pair : ∀ x, M.mem x p ↔ x = a ∨ x = b) : M.mem p V := by
  obtain_dep ⟨U,uV,au,bu⟩ := v_joint_bound_l I rank aV bV
  obtain ⟨P,pow⟩ := exists_powerSet z U
  exact v_subset_mem_l I rank (v_power_mem_l I rank lim uV pow) fun x hx =>
    ((pair x).mp hx).elim (fun eq => eq.symm ▸ (pow a).mpr au) (fun eq => eq.symm ▸ (pow b).mpr bu)

theorem v_kpair_mem_l (z : M.Models ZF) {δ V a b p : M.Domain}
    (lim : M.IsLimitOrdinal δ) (rank : V_d (kp_pair_l (ZF.modelsKP z)) δ V)
    (aV : M.mem a V) (bV : M.mem b V) (pair : KPair_d M p a b) : M.mem p V := by
  let I := kp_pair_l (ZF.modelsKP z)
  obtain_dep ⟨s,t,sa,tab,pst⟩ := pair
  have sV := v_doubleton_mem_l z I lim rank aV aV (fun x => (sa x).trans ⟨Or.inl,fun h => h.elim id id⟩)
  have tV := v_doubleton_mem_l z I lim rank aV bV tab
  exact v_doubleton_mem_l z I lim rank sV tV pst

/-- ω 以下的累积层均为内部有限集。 -/
theorem v_finite_stage_l (z : M.Models ZF) {ω n W : M.Domain} (hw : M.IsOmega ω) (nw : M.mem n ω)
    (rank : V_d (kp_pair_l (ZF.modelsKP z)) n W) : Finite_d (kp_pair_l (ZF.modelsKP z)) ω W := by
  let I := kp_pair_l (ZF.modelsKP z)
  let ρ : Env M 1 := ⟨fun _ => ω,fun _ => ω⟩
  let φ : UnarySchema 1 := {code := closedₛ .forallE (.imp (v_m kpair_convention_l (.bound 1) .newest)
    (finite_m kpair_convention_l (.bound 2) .newest))}
  have sat i : φ.denote ρ i ↔ ∀ W, V_d I i W → Finite_d I ω W := by
    simp only [φ,schema_eval,Formula.satisfies_forall_iff,Formula.satisfies_imp_iff,
      v_sat_l I z.1,finite_sat_l I z.1]
    rfl
  have fin : ∀ i, M.mem i ω → φ.denote ρ i := by
    apply hw.induction _ (ZF.separation_exists_d z φ ρ ω)
    · intro e empty
      exact (sat e).mpr fun W rank => ZF.finite_empty_l I z hw fun x hx =>
        ((ZF.v_unfold_l I z rank x).mp hx).elim fun n ⟨_,nw,_,_⟩ => empty n nw
    · intro n nw ih s hs
      obtain ⟨W,rW⟩ := ZF.v_exists_l I z ((hw.isOrdinal (ZF.modelsKP z)).mem nw)
      exact (sat s).mpr fun U rU => ZF.finite_power_l z I hw ((sat n).mp ih W rW)
        (ZF.v_successor_l I z rW rU hs)
  exact (sat n).mp (fin n nw) W rank

theorem v_omega_member_finite_l (z : M.Models ZF) {ω V x : M.Domain} (hw : M.IsOmega ω)
    (rank : V_d (kp_pair_l (ZF.modelsKP z)) ω V) (hx : M.mem x V) : Finite_d (kp_pair_l (ZF.modelsKP z)) ω x := by
  let I := kp_pair_l (ZF.modelsKP z)
  obtain_dep ⟨n,W,nw,rW,sub⟩ := (ZF.v_unfold_l I z rank x).mp hx
  balance [ZF.finite_subset_l, v_finite_stage_l]

end ZF

namespace ZFC

/-- 原累积历史的每个有限层都内部有限，实际层族的并就是 Vω。 -/
theorem v_omega_countable_l (CM : M.Models ZFC) {ω V : M.Domain} (hw : M.IsOmega ω)
    (rank : V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) ω V) :
    M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) V ω := by
  let z := ZFC.models_zf_l CM
  let I := kp_pair_l (ZF.modelsKP z)
  obtain_dep ⟨F,rec,step⟩ := rank
  obtain ⟨A,range⟩ := ZF.exists_range_of_setFunction z I rec.1.2.1 rec.1.2.2
  have fn : M.IsSetFunctionFromTo I F ω A := ⟨rec.1.2.1,rec.1.2.2,fun i hi => by
    obtain ⟨W,edge⟩ := (rec.1.2.2 i).mp hi
    exact ⟨W,(range W).mpr ⟨i,edge⟩,edge⟩⟩
  have count := ZF.ordinal_image_bound_l I z (hw.isOrdinal (ZF.modelsKP z))
    (ZF.exists_inclusionInjection z I (source := ω) (fun _ h => h)) fn (fun W hW => by
      obtain ⟨i,edge⟩ := (range W).mp hW
      exact ⟨i,fn.input_mem_of_pairMember edge,edge⟩)
  have next n (nw : M.mem n ω) : ∃ s, M.mem s ω ∧ M.mem n s := by
    obtain_dep ⟨s,hs,sw⟩ := hw.1.2 n nw
    exact ⟨s,sw,hs.predecessor_mem⟩
  have union : M.IsUnionOf V A := by
    intro x
    refine (ZF.v_limit_mem_l I z ⟨F,rec,step⟩ next x).trans ⟨?_,?_⟩
    · rintro ⟨i,W,iw,rW,xW⟩
      obtain ⟨U,edge⟩ := (rec.1.2.2 i).mp iw
      have eq := ZF.v_unique_l I z (rec.recursionValue_of_pairMember iw edge) rW
      exact ⟨W,(range W).mpr ⟨i,eq ▸ edge⟩,xW⟩
    · rintro ⟨W,WA,xW⟩
      obtain ⟨i,edge⟩ := (range W).mp WA
      have iw := fn.input_mem_of_pairMember edge
      exact ⟨i,W,iw,rec.recursionValue_of_pairMember iw edge,xW⟩
  exact countable_union_l I CM hw count union fun W WA => by
    obtain ⟨i,edge⟩ := (range W).mp WA
    have iw := fn.input_mem_of_pairMember edge
    exact ZF.finite_countable_l I z hw (ZF.v_finite_stage_l z hw iw (rec.recursionValue_of_pairMember iw edge))

end ZFC
end YesMetaZFC.SetTheory
