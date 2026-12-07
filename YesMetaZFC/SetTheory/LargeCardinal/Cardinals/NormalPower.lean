import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.NormalFubini
import YesMetaZFC.SetTheory.Filter.Projection

/-! # 正规测度的实际有限幂超滤 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

set_predicate Nm_pow_value_d / nm_pow_value_m (n U A) in M using I, Z.1 :=
  ⟪∃ H ∈ U, Mh_positive_d(n,H,A)⟫

set_predicate Nm_power_d / nm_power_m (n D U W) in M using Z :=
  ⟪∀ A, A ∈ W ↔ A ⊆ D ∧ Nm_pow_value_d(n,U,A)⟫

theorem nm_power_exists_l {n D U : M.Domain} : ∃ W, Nm_power_d Z n D U W := by
  let ρ : Env M 2 := ⟨Fin.cases n (fun _ => U),fun _ => D⟩
  let φ : UnarySchema 2 := {code := closedₛ nm_pow_value_m (.bound 1) (.bound 2) .newest}
  obtain_dep ⟨P,pow⟩ := ZF.exists_powerSet Z D
  obtain_dep ⟨W,sep⟩ := ZF.separation_exists_d Z φ ρ P
  exact ⟨W,fun A => (sep A).trans (and_congr (pow A) (readₛ nm_pow_value_sat_l Z ..))⟩

theorem Nm_power_d.unique_l {n D U W V : M.Domain} (h : Nm_power_d Z n D U W) (g : Nm_power_d Z n D U V) : W = V :=
  Z.1.eq_of_same_members W V (fun A => (h A).trans (g A).symm)

/-- 齐性成员定义给出同一正规有限幂的实际极大滤子。 -/
theorem nm_power_ultra_l {ω κ U n D W : M.Domain} (hw : M.IsOmega ω) (hκ : M.IsOrdinal κ)
    (wκ : M.mem ω κ) (measure : Nm_measure_d κ U) (hn : M.mem n ω)
    (full : ∀ s, M.mem s D ↔ Fn0_d n κ s) (pow : Nm_power_d Z n D U W) : FilterZF.Maximal_d D W := by
  let kp := ZF.modelsKP Z
  have filter : FilterZF.IsFilter_d D W := by
    refine ⟨fun A ha => ((pow A).mp ha).1,(pow D).mpr ⟨fun _ h => h,κ,measure.ultra.1.2.1,fun s hs _ => (full s).mpr hs⟩,?_,?_⟩
    · intro A B hA ab bd
      obtain_dep ⟨_,H,hH,pos⟩ := (pow A).mp hA
      exact (pow B).mpr ⟨bd,H,hH,fun s hs hi => ab s (pos s hs hi)⟩
    · intro A B hA hB
      obtain_dep ⟨ad,H,hH,p⟩ := (pow A).mp hA
      obtain_dep ⟨_,J,hJ,q⟩ := (pow B).mp hB
      obtain_dep ⟨K,hK,kh,kj⟩ := measure.ultra.1.2.2.2 H J hH hJ
      obtain_dep ⟨C,hC⟩ := KP.intersection_exists_d kp A B
      exact ⟨C,(pow C).mpr ⟨fun s hs => ad s ((hC s).mp hs).1,K,hK,fun s hs hi =>
        (hC s).mpr ⟨p s (hs.mono_target_l kh) hi,q s (hs.mono_target_l kj) hi⟩⟩,
        fun s hs => ((hC s).mp hs).1,fun s hs => ((hC s).mp hs).2⟩
  refine FilterZF.maximal_of_decides_d kp filter ?_ ?_
  · intro B hB
    obtain_dep ⟨_,H,hH,hp⟩ := (pow B).mp hB
    obtain_dep ⟨s,fs,si⟩ := nm_large_tuple_l Z hw hκ wκ measure hn hH
    exact ⟨s,hp s fs si⟩
  · intro A B ad ab
    obtain ⟨H,hH,pos | neg⟩ := mh_finite_l Z hw hκ measure.ultra measure.normal hn A
    · exact Or.inl ((pow A).mpr ⟨ad,H,hH,pos⟩)
    · exact Or.inr ((pow B).mpr ⟨fun s hs => ((ab s).mp hs).1,H,hH,fun s hs hi => (ab s).mpr
        ⟨(full s).mpr (hs.mono_target_l (measure.ultra.1.1 H hH)),neg s hs hi⟩⟩)

/-- 可数个有限幂大集的齐性见证可同时取在原测度的一次可数交内。 -/
theorem nm_power_cc_l (hZFC : M.Models ZFC) {ω κ U n D W : M.Domain}
    (hw : M.IsOmega ω) (hκ : M.IsOrdinal κ) (wκ : M.mem ω κ) (measure : Nm_measure_d κ U)
    (hn : M.mem n ω) (full : ∀ s, M.mem s D ↔ Fn0_d n κ s) (pow : Nm_power_d Z n D U W) :
    FilterZF.Cc_d ω D W := by
  let kp := ZF.modelsKP Z
  intro f ff
  let ρ : Env M 3 := ⟨fun i => [f,n,W].get i,fun _ => f⟩
  let φ : BinarySchema 3 := {code := closedₛ Formula.existsMem (.bound 4) (.conj
    (rd_entry0_m (.bound 2) .newest (.bound 3)) (mh_positive_m (𝒞 := kpair_convention_l) (.bound 4) (.bound 1) .newest))}
  have sat i H : φ.denote ρ i H ↔ ∃ A, M.mem A W ∧ Rd_entry_d i A f ∧ Mh_positive_d I n H A := by
    simp only [φ,schema_eval,Formula.satisfies_existsMem_iff,Formula.satisfies_conj_iff,rd_entry0_sat_l Z.1,
      mh_positive_sat_l I Z.1]
    rfl
  obtain_dep ⟨g,fg,choice⟩ := ZFC.uniformize_formula_l I hZFC φ ρ (X := ω) (Y := U) (by
    intro i hi
    obtain_dep ⟨A,hA,ia⟩ := ff.2.1 i hi
    obtain_dep ⟨_,H,hH,pos⟩ := (pow A).mp hA
    exact ⟨H,hH,(sat i H).mpr ⟨A,hA,ia,pos⟩⟩)
  obtain_dep ⟨H,hH,meet⟩ := measure.complete ω wκ g (fn0_of_function_l kp fg)
  obtain_dep ⟨s,fs,si⟩ := nm_large_tuple_l Z hw hκ wκ measure hn hH
  refine ⟨s,(full s).mpr (fs.mono_target_l (measure.ultra.1.1 H hH)),fun i A hi ia => ?_⟩
  obtain_dep ⟨K,hK,ik⟩ := fg.2.2 i hi
  obtain_dep ⟨B,hB,ib,pos⟩ := (sat i K).mp (choice i K ik)
  have eq := ff.2.2 i hi A (ff.bound_l ia).2 B hB ia ib
  exact eq.symm ▸ pos s (fs.mono_target_l (fun x hx => ((meet x).mp hx).2 i hi K hK ik)) si

/-- 按任意内部递增坐标图投影，有限幂超滤精确保留旧坐标上的测度。
返回原函数空间间的实际投影，可直接供约化幂的初等提升使用。 -/
theorem nm_power_project_l {ω κ U m n q D E P Q V W : M.Domain} (hw : M.IsOmega ω)
    (hκ : M.IsOrdinal κ) (wκ : M.mem ω κ) (measure : Nm_measure_d κ U)
    (hm : M.mem m ω) (hn : M.mem n ω)
    (fq : Fn0_d m n q) (iq : M.IsIncreasingOrdinalSequence I q m)
    (hd : ∀ s, M.mem s D ↔ Fn0_d m κ s) (he : ∀ s, M.mem s E ↔ Fn0_d n κ s)
    (hp : M.IsPowerSetOf P D) (hq : M.IsPowerSetOf Q E)
    (v : Nm_power_d Z m D U V) (w : Nm_power_d Z n E U W) :
    ∃ t, Fn0_d E D t ∧ (∀ s r, Rd_entry_d s r t ↔ M.mem s E ∧ Cp0_d m n κ q s r) ∧
      FilterZF.Push_d D E P Q V W t := by
  let kp := ZF.modelsKP Z
  obtain_dep ⟨t,ft,read⟩ := cp0_projection_l kp fq he hd
  have goes {H s r : M.Domain} (hH : M.mem H U) (hs : Fn0_d n H s)
      (si : M.IsIncreasingOrdinalSequence I s n) (sr : Rd_entry_d s r t) :
      Fn0_d m H r ∧ M.IsIncreasingOrdinalSequence I r m := by
    have comp := ((read s r).mp sr).2
    have hf := fn0_function_l kp hs
    have rf := fn0_function_l kp comp.1
    have out i a (ia : Rd_entry_d i a r) : ∃ j, Rd_entry_d i j q ∧ Rd_entry_d j a s :=
      (comp.entry_l fq (hs.mono_target_l (measure.ultra.1.1 H hH))).mp ia
    have fr : M.IsSetFunctionFromTo I r m H := ⟨rf.1,rf.2.1,fun i hi => by
      obtain_dep ⟨x,_,ix⟩ := rf.2.2 i hi
      obtain_dep ⟨j,_,jx⟩ := out i x ix
      exact ⟨x,hf.output_mem_of_pairMember jx,ix⟩⟩
    refine ⟨fn0_of_function_l kp fr,⟨⟨⟨iq.1.1.1,fr.1,fr.2.1⟩,fun i hi a ia =>
      hκ.mem (measure.ultra.1.1 H hH a (fr.output_mem_of_pairMember ia))⟩,?_⟩⟩
    intro i hi j hj ij a b ia jb
    obtain_dep ⟨c,ic,ca⟩ := out i a ia
    obtain_dep ⟨d,jd,db⟩ := out j b jb
    exact si.2 c (hf.input_mem_of_pairMember ca) d (hf.input_mem_of_pairMember db)
      (iq.2 i hi j hj ij c d ic jd) a b ca db
  refine ⟨t,ft,read,ft,?_⟩
  intro A hA
  let ρ : Env M 2 := ⟨Fin.cases A (fun _ => t),fun _ => A⟩
  let φ : UnarySchema 2 := {code := closedₛ Formula.existsMem (.bound 1) (rd_entry0_m (.bound 1) .newest (.bound 3))}
  obtain_dep ⟨B,sep⟩ := ZF.separation_exists_d Z φ ρ E
  have pull : FilterZF.Pull_d E t A B := by
    intro z
    refine (sep z).trans (and_congr_right fun _ => ?_)
    simp only [φ,schema_eval,Formula.satisfies_existsMem_iff,rd_entry0_sat_l Z.1]
    rfl
  have bh := fun z hz => ((pull z).mp hz).1
  refine ⟨B,(hq B).mpr bh,pull,?_⟩
  constructor
  · intro wb
    obtain_dep ⟨_,H,hH,pos⟩ := (w B).mp wb
    obtain_dep ⟨J,hJ,hom⟩ := mh_finite_l Z hw hκ measure.ultra measure.normal hm A
    rcases hom with yes | no
    · exact (v A).mpr ⟨(hp A).mp hA,J,hJ,yes⟩
    · obtain_dep ⟨K,hK,kh,kj⟩ := measure.ultra.1.2.2.2 H J hH hJ
      obtain_dep ⟨s,hs,si⟩ := nm_large_tuple_l Z hw hκ wκ measure hn hK
      obtain_dep ⟨_,r,ra,sr⟩ := (pull s).mp (pos s (hs.mono_target_l kh) si)
      obtain_dep ⟨fr,ri⟩ := goes hK hs si sr
      exact (no r (fr.mono_target_l kj) ri ra).elim
  · intro va
    obtain_dep ⟨_,H,hH,pos⟩ := (v A).mp va
    refine (w B).mpr ⟨bh,H,hH,fun s hs hi => ?_⟩
    have sE := (he s).mpr (hs.mono_target_l (measure.ultra.1.1 H hH))
    obtain_dep ⟨r,_,sr⟩ := ft.2.1 s sE
    obtain_dep ⟨fr,ri⟩ := goes hH hs hi sr
    exact (pull s).mpr ⟨sE,r,pos r fr ri,sr⟩

/-- 单坐标上的实际超滤由原测度沿单元组双射送出。 -/
theorem nm_power_one_l {κ U o n D P Q W : M.Domain} (hκ : M.IsOrdinal κ)
    (empty : ∀ i, ¬ M.mem i o) (one : M.SuccessorOf n o) (u : FilterZF.Maximal_d (ℳ := M) κ U)
    (hd : ∀ s, M.mem s D ↔ Fn0_d n κ s) (hp : M.IsPowerSetOf P κ) (hq : M.IsPowerSetOf Q D)
    (pow : Nm_power_d Z n D U W) :
    ∃ t, M.IsSetBijectionFromTo I t D κ ∧ (∀ s a, Rd_entry_d s a t ↔ M.mem s D ∧ Rd_entry_d o a s) ∧
      FilterZF.Push_d κ D P Q U W t := by
  let kp := ZF.modelsKP Z
  have single i (hi : M.mem i n) : i = o := by
    rcases (one i).mp hi with h | h
    · exact (empty i h).elim
    · exact Z.1.eq_of_same_members i o h
  have tuple {H a} (hH : M.MemberSubset H κ) (ha : M.mem a H) :
      ∃ s, M.mem s D ∧ Fn0_d n H s ∧ M.IsIncreasingOrdinalSequence I s n ∧ Rd_entry_d o a s := by
    obtain_dep ⟨s,fs,read⟩ := ZF.exists_constantFunction Z I (source := n) ha
    refine ⟨s,(hd s).mpr (fn0_of_function_l kp (fs.mono_target_l I hH)),fn0_of_function_l kp fs,
      ⟨⟨⟨KP.successor_isOrdinal kp (Structure.IsOrdinal.of_no_members empty) one,fs.1,fs.2.1⟩,?_⟩,?_⟩,
      (read o a).mpr ⟨one.predecessor_mem,rfl⟩⟩
    · intro i hi x ix
      exact ((read i x).mp ix).2.symm ▸ hκ.mem (hH a ha)
    · intro i hi j hj ij
      exact (empty o (by simpa only [single i hi,single j hj] using ij)).elim
  let ρ : Env M 1 := ⟨fun _ => o,fun _ => o⟩
  let φ : BinarySchema 1 := {code := closedₛ rd_entry0_m (.bound 2) .newest (.bound 1)}
  have sat s a : φ.denote ρ s a ↔ Rd_entry_d o a s := readₛ rd_entry0_sat_l Z.1 ..
  obtain_dep ⟨t,ft,graph⟩ := ZF.exists_setFunctionFromTo_of_denote Z I φ ρ (source := D) (target := κ)
    (fun s hs => ((fn0_function_l kp ((hd s).mp hs)).2.2 o one.predecessor_mem).imp fun a h => (sat s a).mpr h.2)
    (fun s hs a b ha hb => (fn0_function_l kp ((hd s).mp hs)).1.2 o a b ((sat s a).mp ha) ((sat s b).mp hb))
    (fun s a hs ha => (fn0_function_l kp ((hd s).mp hs)).output_mem_of_pairMember ((sat s a).mp ha))
  have table s a := (graph s a).trans (and_congr_right fun _ => sat s a)
  refine ⟨t,⟨⟨ft,?_⟩,?_⟩,table,fn0_of_function_l kp ft,?_⟩
  · intro s r a sa ra
    obtain_dep ⟨hs,so⟩ := (table s a).mp sa
    obtain_dep ⟨hr,ro⟩ := (table r a).mp ra
    have fs := fn0_function_l kp ((hd s).mp hs)
    have fr := fn0_function_l kp ((hd r).mp hr)
    apply fs.1.1.eq_of_pairMember_iff Z.1 fr.1.1
    intro i x
    exact ⟨fun ix => by
      have h := single i (fs.input_mem_of_pairMember ix)
      subst i
      exact (fs.1.2 o x a ix so).symm ▸ ro,
      fun ix => by
        have h := single i (fr.input_mem_of_pairMember ix)
        subst i
        exact (fr.1.2 o x a ix ro).symm ▸ so⟩
  · intro a ha
    obtain_dep ⟨s,hs,_,_,sa⟩ := tuple (fun _ h => h) ha
    exact ⟨s,hs,(table s a).mpr ⟨hs,sa⟩⟩
  · intro A hA
    let η : Env M 2 := ⟨Fin.cases A (fun _ => t),fun _ => A⟩
    let ψ : UnarySchema 2 := {code := closedₛ Formula.existsMem (.bound 1) (rd_entry0_m (.bound 1) .newest (.bound 3))}
    obtain_dep ⟨B,sep⟩ := ZF.separation_exists_d Z ψ η D
    have pull : FilterZF.Pull_d D t A B := by
      intro s
      refine (sep s).trans (and_congr_right fun _ => ?_)
      simp only [ψ,schema_eval,Formula.satisfies_existsMem_iff,rd_entry0_sat_l Z.1]
      rfl
    have bd s hs := ((pull s).mp hs).1
    refine ⟨B,(hq B).mpr bd,pull,?_⟩
    constructor
    · intro wb
      obtain_dep ⟨_,H,hH,pos⟩ := (pow B).mp wb
      refine u.1.2.2.1 H A hH (fun a ha => ?_) ((hp A).mp hA)
      obtain_dep ⟨s,hs,fs,si,sa⟩ := tuple (u.1.1 H hH) ha
      obtain_dep ⟨_,b,hb,sb⟩ := (pull s).mp (pos s fs si)
      exact ft.1.2 s b a sb ((table s a).mpr ⟨hs,sa⟩) ▸ hb
    · intro ua
      refine (pow B).mpr ⟨bd,A,ua,fun s fs _ => ?_⟩
      obtain_dep ⟨a,ha,sa⟩ := fs.2.1 o one.predecessor_mem
      have hs := (hd s).mpr (fs.mono_target_l (u.1.1 A ua))
      exact (pull s).mpr ⟨hs,a,ha,(table s a).mpr ⟨hs,sa⟩⟩

end YesMetaZFC.SetTheory.LargeCardinal
