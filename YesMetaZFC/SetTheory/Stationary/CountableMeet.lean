import YesMetaZFC.SetTheory.Stationary.FullSyntax
import YesMetaZFC.SetTheory.Stationary.SupportProjection
import YesMetaZFC.SetTheory.CountableChain
import YesMetaZFC.SetTheory.Stationary.CountableTower
import YesMetaZFC.SetTheory.Card.CountablePair

section _merged_0_FullTrace
/-! # 平稳条件的实际下投影

把较小支撑上的闭包函数补为较大支撑上的全域函数，真实闭点的交迹遂
保持平稳。所有投影值由地面函数图的实际值域收集，不选择宿主交集函数。
-/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

noncomputable def Sp_trace_d (X A B : M.Domain) : Prop := ∀ t, M.mem t B ↔
  ∃ z, M.mem z A ∧ Sp_inter_d X z t

include I in
theorem sp_trace_exists_l (hZF : M.Models ZF) (X A : M.Domain) : ∃ B, Sp_trace_d (M := M) X A B := by
  obtain_dep ⟨Q,power⟩ := ZF.exists_powerSet hZF X
  obtain_dep ⟨f,proj⟩ := sp_projection_exists_l I hZF power A
  obtain_dep ⟨B,range⟩ := ZF.exists_range_of_setFunction hZF I proj.function.1 proj.function.2.1
  exact ⟨B,fun t => (range t).trans ⟨fun ⟨z,h⟩ => ⟨z,(proj.graph z t).mp h⟩,
    fun ⟨z,h⟩ => ⟨z,(proj.graph z t).mpr h⟩⟩⟩

/-- 全域补值只为测试闭点，实际在小支撑上的全部函数值保持原图。 -/
theorem fs_function_extend_l (hZF : M.Models ZF) {ω X Y S T F : M.Domain}
    (hω : M.IsOmega ω) (space : Fseq_space_d I ω X S) (sub : M.MemberSubset X Y)
    (fn : M.IsSetFunctionFromTo I F S X) : ∃ H, M.IsSetFunctionFromTo I H T Y ∧
      ∀ s x, M.mem s T → M.PairMember I s x F → M.PairMember I s x H := by
  classical
  obtain_dep ⟨o,empty,ho⟩ := hω.1.1
  have ff : M.IsSetFunctionFromTo I o o X :=
    ⟨(Structure.IsSequenceOfLength.empty I empty).2.1,
      (Structure.IsSequenceOfLength.empty I empty).2.2,fun i hi => (empty i hi).elim⟩
  obtain_dep ⟨u,hu,_⟩ := fn.2.2 o ((space o).mpr ⟨o,ho,ff⟩)
  let ρ : Env M 3 := ⟨Fin.cases S (Fin.cases F (fun _ => u)),fun _ => u⟩
  let φ : BinarySchema 3 := {code := closedₛ (.disj
    (Formula.orderedPairMem 𝒞 (.bound 1) .newest (.bound 3))
    (.conj (.neg (.mem (.bound 1) (.bound 2))) (Formula.extensionalEq .newest (.bound 4))))}
  have sat s x : φ.denote ρ s x ↔ M.PairMember I s x F ∨ (¬ M.mem s S ∧ x = u) := by
    simp only [φ,schema_eval,Formula.satisfies_disj_iff,Formula.satisfies_orderedPairMem_iff I,
      Formula.satisfies_conj_iff,Formula.satisfies_neg_iff,Formula.satisfies_mem_iff,
      Formula.satisfies_extensionalEq_iff_eq hZF.1]; rfl
  obtain_dep ⟨H,hH,read⟩ := ZF.exists_setFunctionFromTo_of_denote hZF I φ ρ (source := T) (target := Y)
    (fun s _ => by
      by_cases hs : M.mem s S
      · obtain_dep ⟨x,_,sx⟩ := fn.2.2 s hs
        exact ⟨x,(sat s x).mpr (Or.inl sx)⟩
      · exact ⟨u,(sat s u).mpr (Or.inr ⟨hs,rfl⟩)⟩)
    (fun s _ x y hx hy => by
      rcases (sat s x).mp hx with sx | ⟨nx,ex⟩ <;> rcases (sat s y).mp hy with sy | ⟨ny,ey⟩
      · exact fn.1.2 s x y sx sy
      · exact (ny (fn.input_mem_of_pairMember sx)).elim
      · exact (nx (fn.input_mem_of_pairMember sy)).elim
      · exact ex.trans ey.symm)
    (fun s x _ hx => ((sat s x).mp hx).elim
      (fun edge => sub x (fn.output_mem_of_pairMember edge)) (fun h => h.2.symm ▸ sub u hu))
  exact ⟨H,hH,fun s x hs hx => (read s x).mpr ⟨hs,(sat s x).mpr (Or.inl hx)⟩⟩

theorem fs_trace_stationary_l (hZF : M.Models ZF) {ω X Y S T A B : M.Domain}
    (hω : M.IsOmega ω) (hA : Fs_stationary_d I ω Y T A) (sub : M.MemberSubset X Y)
    (space : Fseq_space_d I ω X S) (trace : Sp_trace_d (M := M) X A B) :
    Fs_stationary_d I ω X S B := by
  obtain_dep ⟨z,hz⟩ := hA.2.2.1
  obtain_dep ⟨t,cap⟩ := sp_inter_exists_l (ZF.modelsKP hZF) X z
  refine ⟨space,fun t ht => ?_,⟨t,(trace t).mpr ⟨z,hz,cap⟩⟩,fun F hF => ?_⟩
  · obtain_dep ⟨z,_,cap⟩ := (trace t).mp ht
    exact fun x hx => ((cap x).mp hx).2
  · obtain_dep ⟨H,hH,extend⟩ := fs_function_extend_l I hZF hω space sub (T := T) hF
    obtain_dep ⟨z,hz,closed⟩ := hA.2.2.2 H hH
    obtain_dep ⟨t,cap⟩ := sp_inter_exists_l (ZF.modelsKP hZF) X z
    refine ⟨t,(trace t).mpr ⟨z,hz,cap⟩,fun n s x hn fs sx => ?_⟩
    have fz := fs.mono_target_l I (fun y hy => ((cap y).mp hy).1)
    have fy := fz.mono_target_l I (hA.2.1 z hz)
    exact (cap x).mpr ⟨closed n s x hn fz (extend s x ((hA.1 s).mpr ⟨n,hn,fy⟩) sx),
      hF.output_mem_of_pairMember sx⟩

end YesMetaZFC.SetTheory.Stationary
end _merged_0_FullTrace

section _merged_1_CountableMeet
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
  obtain_dep ⟨α,W,hα,rankW,sub⟩ := (ZF.v_unfold_l I hZF rank a).mp ha
  apply v_subset_mem_l I rank (ZF.v_mem_l I hZF rankW rank hα)
  intro x hx
  obtain_dep ⟨z,hz,xz⟩ := (union x).mp hx
  exact (v_transitive_l I rankW) z (sub z hz) x xz

noncomputable def Ct_meet_d (ω X Y Z a b c : M.Domain) : Prop := ∀ t, M.mem t c ↔
  M.MemberSubset t Z ∧ M.CardinalLessOrEqual I t ω ∧
    (∃ u, M.mem u a ∧ Sp_inter_d X t u) ∧ ∃ v, M.mem v b ∧ Sp_inter_d Y t v

theorem ct_meet_exists_l (hZF : M.Models ZF) (ω X Y Z a b : M.Domain) :
    ∃ c, Ct_meet_d I ω X Y Z a b c := by
  obtain_dep ⟨Q,power⟩ := ZF.exists_powerSet hZF Z
  let ρ : Env M 5 := ⟨Fin.cases ω (Fin.cases X (Fin.cases Y (Fin.cases a (fun _ => b)))),fun _ => Z⟩
  let φ : UnarySchema 5 := {code := closedₛ (.conj (Formula.cardinalLessOrEqual 𝒞 .newest (.bound 1))
    (.conj (.existsE (.conj (.mem .newest (.bound 5)) (sp_inter_m (.bound 3) (.bound 1) .newest)))
      (.existsE (.conj (.mem .newest (.bound 6)) (sp_inter_m (.bound 4) (.bound 1) .newest)))))}
  have sat t : φ.denote ρ t ↔ M.CardinalLessOrEqual I t ω ∧
      (∃ u, M.mem u a ∧ Sp_inter_d X t u) ∧ ∃ v, M.mem v b ∧ Sp_inter_d Y t v := by
    simp only [φ,schema_eval,Formula.satisfies_conj_iff,Formula.satisfies_cardinalLessOrEqual_iff I hZF.1,
      Formula.satisfies_exists_iff,Formula.satisfies_mem_iff,sp_inter_sat_l]; rfl
  obtain_dep ⟨c,read⟩ := ZF.separation_exists_d hZF φ ρ Q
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
  obtain_dep ⟨_,X,S,ua,sa⟩ := ha.1
  obtain_dep ⟨_,Y,T,ub,sb⟩ := hb.1
  obtain_dep ⟨_,D,L,ud,sd⟩ := hd
  obtain_dep ⟨Z,join⟩ := KP.exists_unionOfTwo (ZF.modelsKP hZF) X Y
  have xz : M.MemberSubset X Z := fun x hx => (join x).mpr (Or.inl hx)
  have yz : M.MemberSubset Y Z := fun x hx => (join x).mpr (Or.inr hx)
  have readA := ft_le_read_l hZF.1 ud ua da
  have readB := ft_le_read_l hZF.1 ud ub db
  have zd : M.MemberSubset Z D := fun x hx => ((join x).mp hx).elim (readA.1 x) (readB.1 x)
  obtain_dep ⟨c,meet⟩ := ct_meet_exists_l I hZF ω X Y Z a b
  obtain_dep ⟨B,trace⟩ := sp_trace_exists_l I hZF Z d
  obtain_dep ⟨K,space⟩ := ZF.fseq_space_exists_l I hZF hω Z
  have stationaryB := fs_trace_stationary_l I hZF hω sd zd space trace
  have pulls z (hz : M.mem z d) t (cap : Sp_inter_d Z z t) : M.mem t c := by
    obtain_dep ⟨u,hu,cu⟩ := readA.2 z hz
    obtain_dep ⟨v,hv,cv⟩ := readB.2 z hz
    exact (meet t).mpr ⟨fun x hx => ((cap x).mp hx).2,
      ct_trace_countable_l I hZF hω join cap cu cv (ha.2 u hu) (hb.2 v hv),
      ⟨u,hu,cap.restrict_l xz cu⟩,v,hv,cap.restrict_l yz cv⟩
  have stationary : Fs_stationary_d I ω Z K c := stationaryB.mono_l I
    (fun t ht => ((trace t).mp ht).elim fun z h => pulls z h.1 t h.2)
    (fun t ht => ((meet t).mp ht).1)
  have uc := stationary.union_l I hZF hω
  have hX := ft_support_rank_l I hZF rank ha.1.1 ua
  have hY := ft_support_rank_l I hZF rank hb.1.1 ub
  obtain_dep ⟨U,hU,xU,yU⟩ := v_joint_bound_l I rank hX hY
  have hZ := v_subset_mem_l I rank hU (fun x hx => ((join x).mp hx).elim (xU x) (yU x))
  obtain_dep ⟨Q,power⟩ := ZF.exists_powerSet hZF Z
  have hc := v_subset_mem_l I rank (v_power_mem_l I rank limit hZ power)
    (fun t ht => (power t).mpr ((meet t).mp ht).1)
  refine ⟨c,⟨⟨hc,Z,K,uc,stationary⟩,fun t ht => ((meet t).mp ht).2.1⟩,
    ⟨D,Z,ud,uc,zd,?_⟩,⟨Z,X,uc,ua,xz,?_⟩,⟨Z,Y,uc,ub,yz,?_⟩⟩
  · intro z hz
    obtain_dep ⟨t,cap⟩ := sp_inter_exists_l (ZF.modelsKP hZF) Z z
    exact ⟨t,pulls z hz t cap,cap⟩
  · intro t ht
    exact ((meet t).mp ht).2.2.1
  · intro t ht
    exact ((meet t).mp ht).2.2.2

end YesMetaZFC.SetTheory.Stationary
end _merged_1_CountableMeet
