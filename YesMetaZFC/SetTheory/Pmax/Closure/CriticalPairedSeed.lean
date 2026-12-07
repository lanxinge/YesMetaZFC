import YesMetaZFC.SetTheory.Pmax.Closure.CriticalPairedTerminal
import YesMetaZFC.SetTheory.Pmax.Condition.CollapseSeed

/-! # 同一受保护片段里的末历史与规范函数证书 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Ideal LargeCardinal
universe u
variable {M : Structure.{u}}

variable (K : M.Models KP) in
/-- 规范函数比较的序型同构图全部由一个集合界定。 -/
set_predicate Cl_paired_data0_d / cl_paired_data0_m (Ω γ π D U V W) in M using K, K.1 :=
  ⟪KP.ord0_sat_l(γ) ∧ Fn0_d(Ω,γ,π) ∧
    (∀ b ∈ γ, ∃ a ∈ Ω, rd_entry0_sat_l(a,b,π)) ∧
    (∀ a ∈ Ω, ∀ b ∈ Ω, ∀ t ∈ γ, rd_entry0_sat_l(a,t,π) ∧ rd_entry0_sat_l(b,t,π) →
      Formula.satisfies_extensionalEq_iff_eq(a,b)) ∧
    Oc_club_d(Ω,D) ∧
    ∀ i ∈ D, ∃ t ∈ W, ∃ S ∈ W, ∃ R ∈ W, ∃ F ∈ W,
      Cl_slice0_d(i,γ,π,S,R,t,F) ∧ (i ∈ U ↔ t ∈ V)⟫

theorem cl_paired_data0_delta_l {n} (Ω γ π D U V W : Term n) :
    (cl_paired_data0_m Ω γ π D U V W).IsDelta0 :=
  .conj (KP.ord0_delta_l _) <| .conj (fn0_delta_l ..) <|
    .conj (.forallMem _ (.existsMem _ (rd_entry0_delta_l ..))) <|
    .conj (.forallMem _ (.forallMem _ (.forallMem _
      (.imp (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..)) (.atom ..))))) <|
    .conj (oc_club_delta_l ..) <|
    .forallMem _ (.existsMem _ (.existsMem _ (.existsMem _ (.existsMem _
      (.conj (cl_slice0_delta_l ..) (.iff (.mem ..) (.mem ..)))))))

theorem Cl_paired_data0_d.read_l (K : M.Models KP) {Ω γ π D U V W : M.Domain}
    (h : Cl_paired_data0_d Ω γ π D U V W) :
    M.IsOrdinal γ ∧ M.IsSetBijectionFromTo (kp_pair_l K) π Ω γ ∧ Oc_club_d Ω D ∧
    Cl_canonical_match_d D γ π U V := by
  obtain_dep ⟨ord,fn,onto,inj,club,compare⟩ := h
  have f := fn0_function_l K fn
  refine ⟨ord,⟨⟨f,?_⟩,onto⟩,club,?_⟩
  · exact fun a b t at₀ bt => inj a (f.input_mem_of_pairMember at₀) b (f.input_mem_of_pairMember bt)
      t (f.output_mem_of_pairMember at₀) ⟨at₀,bt⟩
  · intro i hi
    obtain_dep ⟨t,_,S,_,R,_,F,_,slice,bit⟩ := compare i hi
    exact ⟨t,⟨S,R,F,slice⟩,bit⟩

variable (K : M.Models KP) in
/-- 两张末像沿原档案的同一箭头读取。 -/
set_predicate Cl_paired_cert0_d / cl_paired_cert0_m (Ω j A B γ π D U V W) in M using K, K.1 :=
  ⟪rd_entry0_sat_l(A,U,j) ∧ rd_entry0_sat_l(B,V,j) ∧ Cl_paired_data0_d(Ω,γ,π,D,U,V,W)⟫

theorem cl_paired_cert0_delta_l {n} (Ω j A B γ π D U V W : Term n) :
    (cl_paired_cert0_m Ω j A B γ π D U V W).IsDelta0 :=
  .conj (rd_entry0_delta_l ..) (.conj (rd_entry0_delta_l ..) (cl_paired_data0_delta_l ..))

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "kp" => ZF.modelsKP Z
local_alias "I" => kp_pair_l kp

variable (K : M.Models KP) in
private set_predicate Cl_paired_row_d / cl_paired_row_m (i a γ π U V) in M using K, K.1 :=
  ⟪∃ s : 4, rt_tuple_sat_l(s,a) ∧ Cl_slice0_d(i,γ,π,s[1] ,s[2] ,s[0] ,s[3] ) ∧ (i ∈ U ↔ s[0] ∈ V)⟫

/-- 每个截面的实际序型、载体及两张关系图都受同一个 Ω 大小界控制。 -/
private theorem cl_slice_hchi_l {ω Ω χ K i γ π p S R t F : M.Domain}
    (hw : M.IsOmega ω) (reg : M.IsRegularCardinal I χ) (wχ : M.mem ω χ) (Ωχ : M.mem Ω χ)
    (layer : H_d I χ K) (oγ : M.IsOrdinal γ) (inv : M.IsSetBijectionFromTo I p γ Ω)
    (γK : M.mem γ K) (slice : Cl_slice0_d i γ π S R t F) :
    M.mem t K ∧ M.mem S K ∧ M.mem R K ∧ M.mem F K := by
  have sK := ZF.h_subsets_l I Z reg.isLimitOrdinal layer γK S slice.1
  obtain_dep ⟨r,ri⟩ := ZF.exists_inverseBijection Z I (slice.2.2.2.bijection_l kp)
  obtain_dep ⟨g,gi⟩ := ZF.exists_inclusionInjection Z I slice.1
  obtain_dep ⟨f,fi⟩ := ZF.exists_compositionInjection Z I ri.1 gi
  have small := ZF.exists_compositionInjection Z I fi inv.1
  have tK := (layer t).mpr (ZF.hmem_of_subset_l I Z reg.isLimitOrdinal
    (cl_slice_ordinal_l kp oγ slice).transitive (fun _ h => h) Ωχ small)
  have rK := ZFC.h_relation_l CM hw reg wχ layer sK sK (R := R) fun p hp => by
    obtain_dep ⟨a,b,ha,hb,_,pair⟩ := (slice.2.2.1 p).mp hp
    exact ⟨a,ha,b,hb,pair⟩
  have fK := ZFC.h_relation_l CM hw reg wχ layer sK tK (R := F) slice.2.2.2.function.1
  exact ⟨tK,sK,rK,fK⟩

/-- 只收集俱乐部每一点的一份实际证书，得到可随壳一起坍塌的有界见证。 -/
theorem cl_paired_cert_hchi_l {ω Ω χ K j A B γ π D U V : M.Domain}
    (hw : M.IsOmega ω) (reg : M.IsRegularCardinal I χ) (wχ : M.mem ω χ) (Ωχ : M.mem Ω χ)
    (layer : H_d I χ K) (ord : M.IsOrdinal γ) (bij : M.IsSetBijectionFromTo I π Ω γ)
    (club : Oc_club_d Ω D) (aj : Rd_entry_d A U j) (bj : Rd_entry_d B V j)
    (compare : Cl_canonical_match_d D γ π U V) :
    ∃ W, M.mem γ K ∧ M.mem π K ∧ M.mem D K ∧ M.mem W K ∧ Cl_paired_cert0_d Ω j A B γ π D U V W := by
  obtain_dep ⟨p,inv⟩ := ZF.exists_inverseBijection Z I bij
  have γK := (layer γ).mpr (ZF.hmem_of_subset_l I Z reg.isLimitOrdinal ord.transitive (fun _ h => h) Ωχ ⟨p,inv.1⟩)
  have ΩK := ZF.h_ordinal_l I Z reg.isLimitOrdinal layer Ωχ
  have dK := ZF.h_subsets_l I Z reg.isLimitOrdinal layer ΩK D club.1.1
  have πK := ZFC.h_function_l CM hw reg wχ layer ΩK
    (bij.1.1.mono_target_l I (ZF.h_transitive_l I Z layer γ γK))
  let q : Env M 4 := ⟨fun i => [γ,π,U,V].get i,fun _ => D⟩
  let φ : BinarySchema 4 := { code := closedₛ cl_paired_row_m (.bound 1) .newest (.bound 2) (.bound 3) (.bound 4) (.bound 5) }
  have read i a : φ.denote q i a ↔ ∃ s : Fin 4 → M.Domain, Rt_tuple_d s a ∧
      Cl_slice0_d i γ π (s 1) (s 2) (s 0) (s 3) ∧ (M.mem i U ↔ M.mem (s 0) V) := by
    exact readₛ cl_paired_row_sat_l kp ((q.push i).push a) ..
  obtain_dep ⟨T,f,fn,mark⟩ := ZFC.collect_choice_l I CM φ q D (fun i iD => by
    obtain_dep ⟨t,⟨S,R,F,slice⟩,bit⟩ := compare i iD
    let s : Fin 4 → M.Domain := fun h => [t,S,R,F].get h
    obtain_dep ⟨a,code⟩ := rt_tuple_exists_l kp s
    exact ⟨a,(read i a).mpr ⟨s,code,slice,bit⟩⟩)
  have inside {i a} (ia : Rd_entry_d i a f) : M.mem a K := by
    obtain_dep ⟨s,code,slice,_⟩ := (read i a).mp (mark i a ia)
    obtain_dep ⟨tK,sK,rK,fK⟩ := cl_slice_hchi_l CM hw reg wχ Ωχ layer ord inv γK slice
    exact co_hchi_tuple_l CM hw reg wχ layer code
      (Fin.cases tK (Fin.cases sK (Fin.cases rK (Fin.cases fK fun u => Fin.elim0 u))))
  have fK := ZFC.h_function_l CM hw reg wχ layer dK
    ⟨fn.1,fn.2.1,fun i hi => (fn.2.2 i hi).imp fun a ha => ⟨inside ha.2,ha.2⟩⟩
  obtain_dep ⟨W,ν,tc,νχ,small⟩ := (layer f).mp fK
  have wK := (layer W).mpr (ZF.hmem_of_subset_l I Z reg.isLimitOrdinal tc.1 (fun _ h => h) νχ small)
  refine_pack ⟨W,γK,πK,dK,wK,aj,bj,ord,fn0_of_function_l kp bij.1.1,bij.2,
    (fun a _ b _ t _ h => bij.1.2 a b t h.1 h.2),club,?_⟩
  intro i iD
  obtain_dep ⟨a,_,ia⟩ := fn.2.2 i iD
  obtain_dep ⟨s,code,slice,bit⟩ := (read i a).mp (mark i a ia)
  have slots := Rt_tuple_d.members_l (k := 3) code tc.1 (rd_entry_transitive_l tc.1 tc.2.1 ia).2
  exact_pack ⟨s 0,slots 0,s 1,slots 1,s 2,slots 2,s 3,slots 3,slice,bit⟩

/-- 配对历史与比较证书共用原 C1 记录中的实际末箭头。 -/
theorem cl_paired_seed_l {ω Ω z c X R κ J P a m NS A B B₁ χ C Pow : M.Domain}
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (hΩ : M.IsHartogsNumber I Ω ω)
    (zero : ∀ x, ¬ M.mem x z) (meas : Measurable_d I m) (ns : Ns_ideal_d Ω NS)
    (root : Co_row_d Z ω c X R κ J P) (size : M.CardinalLessOrEqual I X ω)
    (iter : Co_iterable_d Z ω Ω z c κ J) (aX : M.mem a X) (AX : M.mem A X)
    (sa : M.MemberSubset A κ) (BX : M.mem B X) (B₁X : M.mem B₁ X)
    (bp : Id_pos_d κ J B) (b₁p : Id_pos_d κ J B₁) (bdis : ∀ x, M.mem x B → ¬ M.mem x B₁)
    (reg : M.IsRegularCardinal I χ) (Ωχ : M.mem Ω χ) (layer : H_d I χ C)
    (pow : M.IsPowerSetOf Pow Ω) (powC : M.mem Pow C) :
    ∃ (s : Co_c1_seed_d CM ω Ω z c X κ J a NS C) (p : M.Domain) (v : Fin 6 → M.Domain),
      M.mem p C ∧ Rt_tuple_d v p ∧ Cl_paired_cert0_d Ω (s.v 23) A B (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) := by
  obtain_dep ⟨γ,π,D,D',E₀,f,η,T,Q,G,H,E,S,d,Y,R',j,J',U,V,ord,bij,_,club,_,_,hη,hist,
    Ωd,tr,endModel,zj,kΩ,JJ,aj,bj,sU,sV,trace,_,compare⟩ :=
    cl_paired_terminal_l CM wf hw hΩ zero meas ns root size iter AX sa BX B₁X bp b₁p bdis
  obtain_dep ⟨s,ej,_,_⟩ := co_condition_history_seed_l CM hw hΩ ns zero root size aX hη hist Ωd tr endModel zj kΩ JJ trace
    reg Ωχ layer pow powC
  have wχ := reg.isCardinal.1.transitive Ω Ωχ ω (cl_omega_below_hartogs_l kp hw hΩ)
  obtain_dep ⟨W,γC,πC,dC,wC,cert⟩ := cl_paired_cert_hchi_l CM hw reg wχ Ωχ layer ord bij club aj bj compare
  have ΩC := ZF.h_ordinal_l I Z reg.isLimitOrdinal layer Ωχ
  have uC := ZF.h_subsets_l I Z reg.isLimitOrdinal layer ΩC U sU
  have vC := ZF.h_subsets_l I Z reg.isLimitOrdinal layer ΩC V sV
  let v : Fin 6 → M.Domain := fun i => [γ,π,D',U,V,W].get i
  obtain_dep ⟨p,code⟩ := rt_tuple_exists_l kp v
  have all : ∀ i, M.mem (v i) C := Fin.cases γC (Fin.cases πC (Fin.cases dC
    (Fin.cases uC (Fin.cases vC (Fin.cases wC fun i => Fin.elim0 i)))))
  exact_pack ⟨s,p,v,co_hchi_tuple_l CM hw reg wχ layer code all,code,ej.symm ▸ cert⟩

/-- 回嵌同时识别派生的末箭头及固定根参数，整份比较逐项反射。 -/
theorem cl_paired_cert_pull_l {ω C X c R d S f p q Ω κ j k A B : M.Domain} {v : Fin 6 → M.Domain}
    (hw : M.IsOmega ω) (trX : M.TransitiveSet X) (trC : M.TransitiveSet C)
    (src : Smem_d I c X R) (dst : Smem_d I d C S) (map : Smap_d I ω c d X C f)
    (qp : Rd_entry_d q p f) (kΩ : Rd_entry_d κ Ω f) (kj : Rd_entry_d k j f)
    (aa : Rd_entry_d A A f) (bb : Rd_entry_d B B f) (code : Rt_tuple_d v p)
    (cert : Cl_paired_cert0_d Ω j A B (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)) :
    ∃ w : Fin 6 → M.Domain, Rt_tuple_d w q ∧ (∀ i, Rd_entry_d (w i) (v i) f) ∧
      Cl_paired_cert0_d κ k A B (w 0) (w 1) (w 2) (w 3) (w 4) (w 5) := by
  obtain_dep ⟨w,decoded,images⟩ := map.tuple_preimage_l Z hw trX trC src dst qp code
  let ρ : Env M 10 := ⟨Fin.cases κ (Fin.cases k (Fin.cases A (Fin.cases B w))),fun _ => κ⟩
  let η : Env M 10 := ⟨Fin.cases Ω (Fin.cases j (Fin.cases A (Fin.cases B v))),fun _ => Ω⟩
  let φ : Formula 1 10 := cl_paired_cert0_m (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)
    (.bound 5) (.bound 6) (.bound 7) (.bound 8) (.bound 9)
  have read₀ := cl_paired_cert0_sat_l kp ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)
    (.bound 5) (.bound 6) (.bound 7) (.bound 8) (.bound 9)
  have read₁ := cl_paired_cert0_sat_l kp η (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)
    (.bound 5) (.bound 6) (.bound 7) (.bound 8) (.bound 9)
  have closed : φ.FreeClosed := cl_paired_cert0_m_freeClosed _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have pull := smap_delta_l I Z hw trX trC src dst map φ closed
    (cl_paired_cert0_delta_l ..) ρ η (Fin.cases kΩ (Fin.cases kj (Fin.cases aa (Fin.cases bb images))))
  exact ⟨w,decoded,images,read₀.mp (pull.mpr (read₁.mpr cert))⟩

end YesMetaZFC.SetTheory.Pmax
