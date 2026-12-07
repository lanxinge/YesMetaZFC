import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.FiniteRamsey
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.NormalUltrapowerSeed

/-! # 正规有限幂的末坐标分解 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

set_predicate Nm_append_d / nm_append_m (n s a t) in M using I, Z.1 :=
  ⟪esp_function(t) ∧ ∀ i x, esp_entry(i,x,t) ↔ esp_entry(i,x,s) ∨ (esp_eq(i,n) ∧ esp_eq(x,a))⟫

set_predicate Nm_fiber_d / nm_fiber_m (κ n s R D) in M using Z, Z.1 :=
  ⟪∀ a, a ∈ D ↔ a ∈ κ ∧ ∃ t, Nm_append_d(n,s,a,t) ∧ t ∈ R⟫

set_predicate Nm_section_d / nm_section_m (κ n R U s) in M using Z, Z.1 :=
  ⟪∃ D ∈ U, Nm_fiber_d(κ,n,s,R,D)⟫

noncomputable def Nm_large_d (n R U : M.Domain) : Prop := ∃ H, M.mem H U ∧ Mh_positive_d I n H R

theorem nm_fiber_exists_l {κ n s R : M.Domain} : ∃ D, Nm_fiber_d Z κ n s R D := by
  let ρ : Env M 3 := ⟨fun i => [n,s,R].get i,fun _ => κ⟩
  let φ : UnarySchema 3 := {code := closedₛ .existsE (.conj
    (nm_append_m (.bound 2) (.bound 3) (.bound 1) .newest) (.mem .newest (.bound 4)))}
  obtain_dep ⟨D,sep⟩ := ZF.separation_exists_d Z φ ρ κ
  refine ⟨D,fun a => (sep a).trans (and_congr_right fun _ => ?_)⟩
  simp only [φ,schema_eval,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
    Formula.satisfies_mem_iff,nm_append_sat_l Z]
  rfl

theorem nm_section_exists_l {κ n R U S : M.Domain} :
    ∃ B, ∀ s, M.mem s B ↔ M.mem s S ∧ Nm_section_d Z κ n R U s := by
  let ρ : Env M 4 := ⟨fun i => [κ,n,R,U].get i,fun _ => κ⟩
  let φ : UnarySchema 4 := {code := closedₛ nm_section_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) .newest}
  obtain_dep ⟨B,sep⟩ := ZF.separation_exists_d Z φ ρ S
  exact ⟨B,fun s => (sep s).trans (and_congr_right fun _ => readₛ nm_section_sat_l Z ..)⟩

theorem Nm_append_d.unique_l {n s a t u : M.Domain} (h : Nm_append_d Z n s a t)
    (g : Nm_append_d Z n s a u) : t = u :=
  h.1.1.eq_of_pairMember_iff Z.1 g.1.1 (fun i x => (h.2 i x).trans (g.2 i x).symm)

/-- 后继坐标图截去末坐标后，在同一旧坐标上逐项复合。 -/
theorem nm_append_prefix_l {n m X a s t u : M.Domain} (hm : M.SuccessorOf m n)
    (id : ∀ i j, Rd_entry_d i j u ↔ M.mem i n ∧ i = j)
    (fs : Fn0_d n X s) (append : Nm_append_d Z n s a t) : Cp0_d n m X u t s := by
  refine ⟨fs,fun i hi => ?_⟩
  obtain_dep ⟨x,hx,ix⟩ := fs.2.1 i hi
  exact_pack ⟨i,(hm i).mpr (Or.inl hi),x,hx,(id i i).mpr ⟨hi,rfl⟩,(append.2 i x).mpr (Or.inl ix),ix⟩

/-- 追加一个坐标，得到实际后继长度函数图。 -/
theorem nm_append_full_l {n m H s a : M.Domain} (hn : M.IsOrdinal n) (hm : M.SuccessorOf m n)
    (hs : Fn0_d n H s) (ha : M.mem a H) : ∃ t, Nm_append_d Z n s a t ∧ Fn0_d m H t := by
  let kp := ZF.modelsKP Z
  have fn := fn0_function_l kp hs
  obtain_dep ⟨t,seq,graph⟩ := Structure.IsSequenceOfLength.exists_append kp I ⟨hn,fn.1,fn.2.1⟩
    (KP.successor_isOrdinal kp hn hm) hm
  have ft : M.IsSetFunctionFromTo I t m H := ⟨seq.2.1,seq.2.2,fun i hi => by
    obtain_dep ⟨x,ix⟩ := (seq.2.2 i).mp hi
    refine ⟨x,?_,ix⟩
    rcases (graph i x).mp ix with h | ⟨_,rfl⟩
    · exact fn.output_mem_of_pairMember h
    · exact ha⟩
  exact ⟨t,⟨seq.2.1,graph⟩,fn0_of_function_l kp ft⟩

/-- 末坐标超过旧值时，追加后的列仍递增。 -/
theorem nm_append_l {n m H s a : M.Domain} (hn : M.IsOrdinal n) (hm : M.SuccessorOf m n)
    (hs : Fn0_d n H s) (hi : M.IsIncreasingOrdinalSequence I s n)
    (ha : M.mem a H) (oa : M.IsOrdinal a) (last : ∀ i x, Rd_entry_d i x s → M.mem x a) :
    ∃ t, Nm_append_d Z n s a t ∧ Fn0_d m H t ∧ M.IsIncreasingOrdinalSequence I t m := by
  let kp := ZF.modelsKP Z
  have fn := fn0_function_l kp hs
  obtain_dep ⟨t,app,fs⟩ := nm_append_full_l Z hn hm hs ha
  have ft := fn0_function_l kp fs
  have graph := app.2
  refine ⟨t,app,fs,⟨⟨⟨KP.successor_isOrdinal kp hn hm,ft.1,ft.2.1⟩,?_⟩,?_⟩⟩
  · intro i _ x ix
    rcases (graph i x).mp ix with h | ⟨_,rfl⟩
    · exact hi.1.2 i (fn.input_mem_of_pairMember h) x h
    · exact oa
  · intro i _ j _ ij x y ix jy
    rcases (graph j y).mp jy with jy | ⟨ej,ey⟩
    · have jn := fn.input_mem_of_pairMember jy
      rcases (graph i x).mp ix with ix | ⟨ei,_⟩
      · exact hi.2 i (fn.input_mem_of_pairMember ix) j jn ij x y ix jy
      · exact (KP.mem_irrefl_d kp n (hn.transitive j jn n (ei ▸ ij))).elim
    · rcases (graph i x).mp ix with ix | ⟨ei,_⟩
      · exact ey.symm ▸ last i x ix
      · exact (KP.mem_irrefl_d kp n (by simpa only [ei,ej] using ij)).elim

theorem nm_append_split_l {n m H t : M.Domain} (hm : M.SuccessorOf m n) (ht : Fn0_d m H t) :
    ∃ s a, Fn0_d n H s ∧ M.mem a H ∧ Nm_append_d Z n s a t := by
  let kp := ZF.modelsKP Z
  have fn := fn0_function_l kp ht
  have sub : M.MemberSubset n m := fun i hi => (hm i).mpr (Or.inl hi)
  obtain_dep ⟨a,ha,na⟩ := fn.2.2 n hm.predecessor_mem
  obtain_dep ⟨s,cut⟩ := ZF.exists_restriction Z I t n
  refine_pack ⟨s,a,fn0_of_function_l kp (cut.isSetFunctionFromTo fn sub),ha,fn.1,?_⟩
  intro i x
  constructor
  · intro ix
    rcases (hm i).mp (fn.input_mem_of_pairMember ix) with hi | eq
    · exact Or.inl ((cut.2 i x).mpr ⟨hi,ix⟩)
    · have e := Z.1.eq_of_same_members i n eq
      subst i
      exact Or.inr ⟨rfl,fn.1.2 n x a ix na⟩
  · rintro (ix | ⟨rfl,rfl⟩)
    · exact ((cut.2 i x).mp ix).2
    · exact na

/-- 递增后继列取原前缀，末值严格超过前缀的全部值。 -/
theorem nm_append_read_l {n m H t : M.Domain} (hn : M.IsOrdinal n) (hm : M.SuccessorOf m n)
    (ht : Fn0_d m H t) (inc : M.IsIncreasingOrdinalSequence I t m) :
    ∃ s a, Fn0_d n H s ∧ M.IsIncreasingOrdinalSequence I s n ∧ M.mem a H ∧
      (∀ i x, Rd_entry_d i x s → M.mem x a) ∧ Nm_append_d Z n s a t := by
  let kp := ZF.modelsKP Z
  obtain_dep ⟨s,a,hs,ha,app⟩ := nm_append_split_l Z hm ht
  have fs := fn0_function_l kp hs
  have sub : M.MemberSubset n m := fun i hi => (hm i).mpr (Or.inl hi)
  have lift {i x} (ix : Rd_entry_d i x s) := (app.2 i x).mpr (Or.inl ix)
  refine_pack ⟨s,a,hs,⟨⟨⟨hn,fs.1,fs.2.1⟩,fun i hi x ix => inc.1.2 i (sub i hi) x (lift ix)⟩,
    fun i hi j hj ij x y ix jy => inc.2 i (sub i hi) j (sub j hj) ij x y (lift ix) (lift jy)⟩,
    ha,fun i x ix => inc.2 i (sub i (fs.input_mem_of_pairMember ix)) n hm.predecessor_mem
      (fs.input_mem_of_pairMember ix) x a (lift ix) ((app.2 n a).mpr (Or.inr ⟨rfl,rfl⟩)),app⟩

/-- 测度一集内任意内部有限长度的递增列，均可再选择一个更大的测度一集。
空列直接使用原大集，非空列只需排除最后一项以下的初段。 -/
theorem nm_above_l {ω κ U n H s : M.Domain} (hw : M.IsOmega ω) (hκ : M.IsOrdinal κ)
    (measure : Nm_measure_d κ U) (hn : M.mem n ω) (hH : M.mem H U)
    (fn : Fn0_d n H s) (inc : M.IsIncreasingOrdinalSequence I s n) :
    ∃ A, M.mem A U ∧ M.MemberSubset A H ∧ ∀ a, M.mem a A → ∀ i x, Rd_entry_d i x s → M.mem x a := by
  rcases omega_cases_l (ZF.modelsKP Z) hw hn with empty | ⟨m,hm,succ⟩
  · exact ⟨H,hH,fun _ h => h,fun _ _ i _ ix => (empty i (fn.bound_l ix).1).elim⟩
  · obtain_dep ⟨b,hb,mb⟩ := fn.2.1 m succ.predecessor_mem
    obtain_dep ⟨D,hD,tail⟩ := nu_tail_l Z hκ measure.ultra measure.nonprincipal measure.complete
      (measure.ultra.1.1 H hH b hb)
    obtain_dep ⟨A,hA,ah,ad⟩ := measure.ultra.1.2.2.2 H D hH hD
    refine ⟨A,hA,ah,fun a ha i x ix => ?_⟩
    have hba := ((tail a).mp (ad a ha)).2
    rcases (succ i).mp (fn.bound_l ix).1 with im | eq
    · have xb := inc.2 i (fn.bound_l ix).1 m succ.predecessor_mem im x b ix mb
      exact (hκ.mem ((tail a).mp (ad a ha)).1).transitive b hba x xb
    · have e := Z.1.eq_of_same_members i m eq
      subst i
      have e := (fn0_function_l (ZF.modelsKP Z) fn).1.2 m x b ix mb
      exact e.symm ▸ hba

/-- 任一测度一集都含每个内部有限元数的递增列。 -/
theorem nm_large_tuple_l {ω κ U n H : M.Domain} (hw : M.IsOmega ω) (hκ : M.IsOrdinal κ)
    (wκ : M.mem ω κ) (measure : Nm_measure_d κ U) (hn : M.mem n ω) (hH : M.mem H U) :
    ∃ s, Fn0_d n H s ∧ M.IsIncreasingOrdinalSequence I s n := by
  let kp := ZF.modelsKP Z
  obtain_dep ⟨e,bij,inc⟩ := nm_large_enumeration_l I Z hκ measure.ultra measure.nonprincipal measure.complete hH
  have sub := hκ.transitive n (hκ.transitive ω wκ n hn)
  obtain_dep ⟨s,cut⟩ := ZF.exists_restriction Z I e n
  have fs := cut.isSetFunctionFromTo bij.1.1 sub
  exact ⟨s,fn0_of_function_l kp fs,
    ⟨⟨⟨hw.members_areOrdinals kp n hn,fs.1,fs.2.1⟩,fun i hi x ix => inc.1.2 i (sub i hi) x ((cut.2 i x).mp ix).2⟩,
      fun i hi j hj ij x y ix jy => inc.2 i (sub i hi) j (sub j hj) ij x y
        ((cut.2 i x).mp ix).2 ((cut.2 j y).mp jy).2⟩⟩

/-- 对正规有限幂的最后一个坐标作超滤量化，恰得旧坐标上的齐性量词。
逆向用同一真测度的齐化，排除后继关系为负色。 -/
theorem nm_fubini_l {ω κ U n m S R B : M.Domain} (hw : M.IsOmega ω)
    (hκ : M.IsOrdinal κ) (wκ : M.mem ω κ) (measure : Nm_measure_d κ U)
    (hn : M.mem n ω) (hm : M.SuccessorOf m n) (space : Fseq_space_d I ω κ S)
    (sections : ∀ s, M.mem s B ↔ M.mem s S ∧ Nm_section_d Z κ n R U s) :
    Nm_large_d Z m R U ↔ Nm_large_d Z n B U := by
  let kp := ZF.modelsKP Z
  have on := hw.members_areOrdinals kp n hn
  have mn : M.mem m ω := by
    obtain_dep ⟨j,sj,hj⟩ := hw.1.2 n hn
    exact sj.eq Z.1 hm ▸ hj
  have upper {H s : M.Domain} (hH : M.mem H U) (hs : Fn0_d n H s)
      (hi : M.IsIncreasingOrdinalSequence I s n) := nm_above_l Z hw hκ measure hn hH hs hi
  have sMem {H s : M.Domain} (hH : M.mem H U) (hs : Fn0_d n H s) : M.mem s S :=
    (space s).mpr ⟨n,hn,fn0_function_l kp (hs.mono_target_l (measure.ultra.1.1 H hH))⟩
  constructor
  · rintro ⟨H,hH,pos⟩
    refine ⟨H,hH,fun s hs hi => (sections s).mpr ⟨sMem hH hs,?_⟩⟩
    obtain_dep ⟨A,hA,ah,ab⟩ := upper hH hs hi
    obtain_dep ⟨D,fiber⟩ := nm_fiber_exists_l Z (κ := κ) (n := n) (s := s) (R := R)
    refine ⟨D,measure.ultra.1.2.2.1 A D hA ?_ (fun x hx => ((fiber x).mp hx).1),fiber⟩
    intro a ha
    have aκ := measure.ultra.1.1 H hH a (ah a ha)
    obtain_dep ⟨t,app,ft,it⟩ := nm_append_l Z on hm hs hi (ah a ha) (hκ.mem aκ) (ab a ha)
    exact (fiber a).mpr ⟨aκ,t,app,pos t ft it⟩
  · rintro ⟨H,hH,pos⟩
    obtain_dep ⟨J,hJ,hom⟩ := mh_finite_l Z hw hκ measure.ultra measure.normal mn R
    rcases hom with yes | no
    · exact ⟨J,hJ,yes⟩
    · obtain_dep ⟨A,hA,ah,aj⟩ := measure.ultra.1.2.2.2 H J hH hJ
      obtain_dep ⟨s,hs,incS⟩ := nm_large_tuple_l Z hw hκ wκ measure hn hA
      obtain_dep ⟨D,hD,fiber⟩ := ((sections s).mp (pos s (hs.mono_target_l ah) incS)).2
      obtain_dep ⟨K,hK,ka,kb⟩ := upper hA hs incS
      obtain_dep ⟨C,hC,cd,ck⟩ := measure.ultra.1.2.2.2 D K hD hK
      obtain_dep ⟨a,ha⟩ := measure.ultra.2.1 C hC
      obtain_dep ⟨aκ,t,app,tr⟩ := (fiber a).mp (cd a ha)
      obtain_dep ⟨u,app',fu,iu⟩ := nm_append_l Z on hm hs incS (ka a (ck a ha)) (hκ.mem aκ) (kb a (ck a ha))
      exact (no u (fu.mono_target_l aj) iu (app.unique_l Z app' ▸ tr)).elim

end YesMetaZFC.SetTheory.LargeCardinal
