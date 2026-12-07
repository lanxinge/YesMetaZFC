import YesMetaZFC.SetTheory.Stationary.CountableProjection
import YesMetaZFC.SetTheory.Stationary.FullTowerRank
import YesMetaZFC.SetTheory.Notation.Predicate

/-! # 真实可数点平稳塔的条件与序

与全塔使用同一个交迹序，但每个条件的所有点必须在地模型内部可数。
条件集合、加强关系与非空条件均由地面集合运算实际产生。
-/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Ct_cond_d / ct_cond_m (ω V a) in M using I :=
  ⟪Ft_cond_d(ω, V, a) ∧ ∀ z ∈ a, st_card_le(z, ω)⟫

noncomputable def Ct_carrier_d (ω V Q : M.Domain) : Prop := ∀ a, M.mem a Q ↔ Ct_cond_d I ω V a

theorem Ct_carrier_d.refines_l {ω V Q : M.Domain} (h : Ct_carrier_d I ω V Q) : Ft_refines_d I ω V Q :=
  ⟨fun q hq => ((h q).mp hq).1,fun q T hq sub hT =>
    (h T).mpr ⟨hT,fun t ht => ((h q).mp hq).2 t (sub t ht)⟩⟩

theorem ct_carrier_exists_l (hZF : M.Models ZF) (ω V : M.Domain) : ∃ Q, Ct_carrier_d I ω V Q := by
  let ρ : Env M 2 := ⟨Fin.cases V (fun _ => ω),fun _ => ω⟩
  let φ : UnarySchema 2 := {code := closedₛ ct_cond_m (𝒞 := 𝒞) (.bound 2) (.bound 1) .newest}
  obtain ⟨Q,read⟩ := ZF.separation_exists_d hZF φ ρ V
  refine ⟨Q,fun a => (read a).trans ?_⟩
  have sat : φ.denote ρ a ↔ Ct_cond_d I ω V a := readₛ ct_cond_sat_l I hZF.1 ..
  exact (and_congr_right fun _ => sat).trans ⟨And.right,fun h => ⟨h.1.1,h⟩⟩

omit I in
theorem ct_order_l (hZF : M.Models ZF) {ω V Q R : M.Domain}
    (carrier : Ct_carrier_d (kp_pair_l (ZF.modelsKP hZF)) ω V Q)
    (read : ∀ a b, Entry_d M a b R ↔ M.mem a Q ∧ M.mem b Q ∧ Ft_le_d (M := M) a b) :
    Cond_order_d M Q R Q := {
  refl := fun a ha => by
    obtain_dep ⟨_,X,_,union,_⟩ := ((carrier a).mp ha).1
    exact (read a a).mpr ⟨ha,ha,ft_le_refl_l union⟩
  trans := fun a b c ha _ hc ab bc => (read a c).mpr
    ⟨ha,hc,ft_le_trans_l hZF.1 ((read a b).mp ab).2.2 ((read b c).mp bc).2.2⟩
  zero := fun a _ h => (KP.mem_irrefl_d (ZF.modelsKP hZF) Q ((read a Q).mp h).2.1).elim }

omit I in
theorem ct_order_exists_l (hZF : M.Models ZF) {ω V Q : M.Domain}
    (carrier : Ct_carrier_d (kp_pair_l (ZF.modelsKP hZF)) ω V Q) : ∃ R,
    (∀ a b, Entry_d M a b R ↔ M.mem a Q ∧ M.mem b Q ∧ Ft_le_d (M := M) a b) ∧
    Cond_order_d M Q R Q ∧ M.IsSetRelation (kp_pair_l (ZF.modelsKP hZF)) R := by
  let φ : BinarySchema 0 := {code := closedₛ ft_le_m (.bound 1) .newest}
  let ρ : Env M 0 := ⟨Fin.elim0,fun _ => Q⟩
  have decode (a b : M.Domain) : φ.denote ρ a b ↔ Ft_le_d (M := M) a b :=
    ft_le_sat_l ((ρ.push a).push b) (.bound 1) .newest
  obtain_dep ⟨R,rel,read⟩ := ZF.exists_setRelationOn_of_denote hZF (kp_pair_l (ZF.modelsKP hZF)) φ ρ Q
  have eqn a b : Entry_d M a b R ↔ M.mem a Q ∧ M.mem b Q ∧ Ft_le_d (M := M) a b :=
    (read a b).trans (and_congr_right fun _ => and_congr_right fun _ => decode a b)
  exact ⟨R,eqn,ct_order_l hZF carrier eqn,rel.1⟩

/-- 可数点条件确实是同秩全塔条件，但没有反向把两座塔识别。 -/
theorem Ct_carrier_d.full_subset_l {ω V W Q P : M.Domain} (small : Ct_carrier_d I ω V Q)
    (large : Ft_carrier_d I ω W P) (sub : M.MemberSubset V W) : M.MemberSubset Q P := by
  intro a ha
  have h := ((small a).mp ha).1
  exact (large a).mpr ⟨sub a h.1,h.2⟩

/-- 任意低秩支撑的全部可数子集构成真实可数塔条件。 -/
theorem ct_countable_power_l (hZFC : M.Models ZFC) {ω δ V X : M.Domain}
    (hω : M.IsOmega ω) (limit : M.IsLimitOrdinal δ) (rank : V_d I δ V) (hx : M.mem X V) :
    ∃ a, Ct_cond_d I ω V a ∧ ∀ z, M.mem z a ↔ M.MemberSubset z X ∧ M.CardinalLessOrEqual I z ω := by
  have hZF := ZFC.models_zf_l hZFC
  obtain_dep ⟨S,a,read,stationary⟩ := cs_all_exists_l I hZFC hω X
  obtain ⟨Q,power⟩ := ZF.exists_powerSet hZF X
  have ha := v_subset_mem_l I rank (v_power_mem_l I rank limit hx power)
    (fun z hz => (power z).mpr ((read z).mp hz).1)
  exact ⟨a,⟨⟨ha,X,S,stationary.1.union_l I hZF hω,stationary.1⟩,stationary.2⟩,read⟩

omit I in
theorem ct_rank_exists_l (hZFC : M.Models ZFC) {ω δ V : M.Domain}
    (hω : M.IsOmega ω) (limit : M.IsLimitOrdinal δ)
    (rank : V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) δ V) : ∃ Q R,
    Ct_carrier_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ω V Q ∧
    (∀ a b, Entry_d M a b R ↔ M.mem a Q ∧ M.mem b Q ∧ Ft_le_d (M := M) a b) ∧
    Cond_order_d M Q R Q ∧ ∃ a, M.mem a Q := by
  have hZF := ZFC.models_zf_l hZFC
  let I := kp_pair_l (ZF.modelsKP hZF)
  obtain ⟨Q,carrier⟩ := ct_carrier_exists_l I hZF ω V
  obtain_dep ⟨R,read,order,_⟩ := ct_order_exists_l hZF carrier
  obtain ⟨α,hα⟩ := limit.2.1
  obtain_dep ⟨a,cond,_⟩ := ct_countable_power_l I hZFC hω limit rank (ZF.v_ordinal_mem_l I hZF rank hα)
  exact_pack ⟨Q,R,carrier,read,order,a,(carrier a).mpr cond⟩

/-- 空支撑上的唯一点给出可数塔的最大条件。 -/
theorem ct_top_l (hZFC : M.Models ZFC) {ω δ V Q R : M.Domain}
    (hw : M.IsOmega ω) (limit : M.IsLimitOrdinal δ)
    (rank : V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) δ V)
    (carrier : Ct_carrier_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ω V Q)
    (order : ∀ a b, Entry_d M a b R ↔ M.mem a Q ∧ M.mem b Q ∧ Ft_le_d (M := M) a b) :
    ∃ b, M.mem b Q ∧ (∀ q, M.mem q Q → Entry_d M q b R) := by
  let Z := ZFC.models_zf_l hZFC
  let k := ZF.modelsKP Z
  let J := kp_pair_l k
  obtain_dep ⟨o,hO,_⟩ := hw.1.1
  obtain ⟨α,hα⟩ := limit.2.1
  have osv : M.mem o V := v_subset_mem_l J rank (ZF.v_ordinal_mem_l J Z rank hα) (fun x hx => (hO x hx).elim)
  obtain_dep ⟨b,cond,law⟩ := ct_countable_power_l J hZFC hw limit rank osv
  have hb := (carrier b).mpr cond
  have bo : M.IsUnionOf o b := by
    intro x
    exact ⟨fun h => (hO x h).elim,fun ⟨z,hz,hx⟩ => ((law z).mp hz).1 x hx⟩
  have ob : M.mem o b := (law o).mpr ⟨fun _ h => h,
    ZF.exists_inclusionInjection Z J (fun x hx => (hO x hx).elim)⟩
  exact ⟨b,hb,fun q hq => by
    obtain_dep ⟨⟨_,Y,_,union,_⟩,_⟩ := (carrier q).mp hq
    exact (order q b).mpr ⟨hq,hb,Y,o,union,bo,fun x hx => (hO x hx).elim,
      fun z _ => ⟨o,ob,fun x => ⟨fun hx => (hO x hx).elim,And.right⟩⟩⟩⟩

end YesMetaZFC.SetTheory.Stationary
