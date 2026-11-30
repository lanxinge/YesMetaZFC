import YesMetaZFC.SetTheory.Stationary.CountableTower
import YesMetaZFC.SetTheory.Stationary.FullTrace
import YesMetaZFC.SetTheory.Card.CountablePair

/-! # 可数塔的共同加强与全塔相容性回收

全塔共同加强的点本身可以很大，但其在两个可数条件支撑之并上的迹，
恰为两个可数迹之并。下投影保持平稳，因而这个实际低秩迹仍是可数塔条件。
-/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

/-- 条件的真实并支撑仍属于同一累积层。 -/
theorem ft_support_rank_l (hZF : M.Models ZF) {δ V a X : M.Domain}
    (rank : V_d I δ V) (ha : M.mem a V) (union : M.IsUnionOf X a) : M.mem X V := by
  obtain ⟨α,W,hα,rankW,sub⟩ := (ZF.v_unfold_l I hZF rank a).mp ha
  apply v_subset_mem_l I rank (ZF.v_mem_l I hZF rankW rank hα)
  intro x hx
  obtain ⟨z,hz,xz⟩ := (union x).mp hx
  exact (v_transitive_l I rankW) z (sub z hz) x xz

def Ct_meet_d (ω X Y Z a b c : M.Domain) : Prop := ∀ t, M.mem t c ↔
  M.MemberSubset t Z ∧ M.CardinalLessOrEqual I t ω ∧
    (∃ u, M.mem u a ∧ Sp_inter_d X t u) ∧ ∃ v, M.mem v b ∧ Sp_inter_d Y t v

theorem ct_meet_exists_l (hZF : M.Models ZF) (ω X Y Z a b : M.Domain) :
    ∃ c, Ct_meet_d I ω X Y Z a b c := by
  obtain ⟨Q,power⟩ := ZF.exists_powerSet hZF Z
  let ρ : Env M 5 := ⟨Fin.cases ω (Fin.cases X (Fin.cases Y (Fin.cases a (fun _ => b)))),fun _ => Z⟩
  let φ : UnarySchema 5 := {code := closedₛ (.conj (Formula.cardinalLessOrEqual 𝒞 .newest (.bound 1))
    (.conj (.existsE (.conj (.mem .newest (.bound 5)) (sp_inter_m (.bound 3) (.bound 1) .newest)))
      (.existsE (.conj (.mem .newest (.bound 6)) (sp_inter_m (.bound 4) (.bound 1) .newest)))))}
  have sat t : φ.denote ρ t ↔ M.CardinalLessOrEqual I t ω ∧
      (∃ u, M.mem u a ∧ Sp_inter_d X t u) ∧ ∃ v, M.mem v b ∧ Sp_inter_d Y t v := by
    simp only [φ,schema_eval,Formula.satisfies_conj_iff,Formula.satisfies_cardinalLessOrEqual_iff I hZF.1,
      Formula.satisfies_exists_iff,Formula.satisfies_mem_iff,sp_inter_sat_l]; rfl
  obtain ⟨c,read⟩ := ZF.separation_exists_d hZF φ ρ Q
  exact ⟨c,fun t => (read t).trans (and_congr (power t) (sat t))⟩

/-- 两个原条件的可数迹之并恰为共同支撑迹，故可数性可从低条件回收。 -/
theorem ct_trace_countable_l (hZF : M.Models ZF) {ω X Y Z z t u v : M.Domain}
    (hω : M.IsOmega ω) (join : M.IsUnionOfTwo Z X Y)
    (ct : Sp_inter_d Z z t) (cu : Sp_inter_d X z u) (cv : Sp_inter_d Y z v)
    (hu : M.CardinalLessOrEqual I u ω) (hv : M.CardinalLessOrEqual I v ω) :
    M.CardinalLessOrEqual I t ω := by
  apply ZF.countable_union_two_l I hZF hω hu hv
  intro x
  rw [ct x,join x,cu x,cv x]
  exact and_or_left

/-- 任意全塔共同加强都能上推为同低秩内的实际可数共同加强。 -/
theorem ct_common_refine_l (hZF : M.Models ZF) {ω δ V W a b d : M.Domain}
    (hω : M.IsOmega ω) (limit : M.IsLimitOrdinal δ) (rank : V_d I δ V)
    (ha : Ct_cond_d I ω V a) (hb : Ct_cond_d I ω V b)
    (hd : Ft_cond_d I ω W d) (da : Ft_le_d (M := M) d a) (db : Ft_le_d (M := M) d b) :
    ∃ c, Ct_cond_d I ω V c ∧ Ft_le_d (M := M) d c ∧ Ft_le_d (M := M) c a ∧ Ft_le_d (M := M) c b := by
  obtain ⟨_,X,S,ua,sa⟩ := ha.1
  obtain ⟨_,Y,T,ub,sb⟩ := hb.1
  obtain ⟨_,D,L,ud,sd⟩ := hd
  obtain ⟨Z,join⟩ := KP.exists_unionOfTwo (ZF.modelsKP hZF) X Y
  have xz : M.MemberSubset X Z := fun x hx => (join x).mpr (Or.inl hx)
  have yz : M.MemberSubset Y Z := fun x hx => (join x).mpr (Or.inr hx)
  have readA := ft_le_read_l hZF.1 ud ua da
  have readB := ft_le_read_l hZF.1 ud ub db
  have zd : M.MemberSubset Z D := fun x hx => ((join x).mp hx).elim (readA.1 x) (readB.1 x)
  obtain ⟨c,meet⟩ := ct_meet_exists_l I hZF ω X Y Z a b
  obtain ⟨B,trace⟩ := sp_trace_exists_l I hZF Z d
  obtain ⟨K,space⟩ := ZF.fseq_space_exists_l I hZF hω Z
  have stationaryB := fs_trace_stationary_l I hZF hω sd zd space trace
  have pulls z (hz : M.mem z d) t (cap : Sp_inter_d Z z t) : M.mem t c := by
    obtain ⟨u,hu,cu⟩ := readA.2 z hz
    obtain ⟨v,hv,cv⟩ := readB.2 z hz
    exact (meet t).mpr ⟨fun x hx => ((cap x).mp hx).2,
      ct_trace_countable_l I hZF hω join cap cu cv (ha.2 u hu) (hb.2 v hv),
      ⟨u,hu,cap.restrict_l xz cu⟩,v,hv,cap.restrict_l yz cv⟩
  have stationary : Fs_stationary_d I ω Z K c := stationaryB.mono_l I
    (fun t ht => ((trace t).mp ht).elim fun z h => pulls z h.1 t h.2)
    (fun t ht => ((meet t).mp ht).1)
  have uc := stationary.union_l I hZF hω
  have hX := ft_support_rank_l I hZF rank ha.1.1 ua
  have hY := ft_support_rank_l I hZF rank hb.1.1 ub
  obtain ⟨U,hU,xU,yU⟩ := v_joint_bound_l I rank hX hY
  have hZ := v_subset_mem_l I rank hU (fun x hx => ((join x).mp hx).elim (xU x) (yU x))
  obtain ⟨Q,power⟩ := ZF.exists_powerSet hZF Z
  have hc := v_subset_mem_l I rank (v_power_mem_l I rank limit hZ power)
    (fun t ht => (power t).mpr ((meet t).mp ht).1)
  refine ⟨c,⟨⟨hc,Z,K,uc,stationary⟩,fun t ht => ((meet t).mp ht).2.1⟩,
    ⟨D,Z,ud,uc,zd,?_⟩,⟨Z,X,uc,ua,xz,?_⟩,⟨Z,Y,uc,ub,yz,?_⟩⟩
  · intro z hz
    obtain ⟨t,cap⟩ := sp_inter_exists_l (ZF.modelsKP hZF) Z z
    exact ⟨t,pulls z hz t cap,cap⟩
  · intro t ht
    exact ((meet t).mp ht).2.2.1
  · intro t ht
    exact ((meet t).mp ht).2.2.2

end YesMetaZFC.SetTheory.Stationary
