import YesMetaZFC.SetTheory.Pmax.Parameter.HCNativeCollapse
import YesMetaZFC.SetTheory.Pmax.Parameter.HCRealObject

/-! # 实际可数覆盖在准备后模型内的有根编码 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Descriptive Relative
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "kp" => ZF.modelsKP Z
local_alias "I" => kp_pair_l kp

private set_predicate Kc_number_pair_d / kc_number_pair_m (ω o t T h p) in M :=
  ⟪∃ i ∈ ω, ∃ a ∈ T, kpair0_sat_l(p,i,a) ∧ ∃ j ∈ ω,
    rd_entry0_sat_l(a,j,h) ∧ Kc_swap_d(o,t,j,i)⟫

/-- 根编号交换在 ω×T 中有界执行，实际编号域随后从 ω 分离。 -/
private theorem kc_number_native_l {X c R ω o T h x : M.Domain}
    (src : Smem_d I c X R) (tr : M.TransitiveSet X)
    (sep : Sep_schema_d (smdl_structure_l I (R := R) src.1.2.1)) (alg : Sc_algebra_d X)
    (wX : M.mem ω X) (tX : M.mem T X) (hX : M.mem h X) (ow : M.mem o ω)
    (cover : Kc_cover_d ω T h x) :
    ∃ D F, M.mem D X ∧ M.mem F X ∧ M.MemberSubset D ω ∧ M.IsSetBijectionFromTo I F D T ∧
      Rd_entry_d o x F := by
  obtain_dep ⟨t,D,F,tw,sub,bij,root,graph⟩ := kc_root_index_l Z ow cover
  obtain_dep ⟨W,wW,prod⟩ := alg.product ω T wX tX
  let N := smdl_structure_l I (R := R) src.1.2.1
  let ρ : Env N 5 := ⟨fun i => [⟨ω,wX⟩,⟨o,tr ω wX o ow⟩,⟨t,tr ω wX t tw⟩,⟨T,tX⟩,⟨h,hX⟩].get i,
    fun _ => ⟨T,tX⟩⟩
  let φ : UnarySchema 5 := {
    code := closedₛ[kc_number_pair_m_freeClosed _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl] kc_number_pair_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) .newest }
  have δ : YesMetaZFC.SetTheory.Definitional.Project.Formula.IsDelta0 φ.code.erase := by
    simp only [schema_read, φ]
    exact .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..)
      (.existsMem _ (.conj (rd_entry0_delta_l ..) (kc_swap_delta_l ..)))))
  obtain_dep ⟨G,gX,hG⟩ := kq_separate_delta_l Z src tr sep φ δ ρ ⟨W,wW⟩
  let η : Env M 5 := image_env_l (Subtype.val : N.Domain → M.Domain) ρ
  have read p : φ.denote η p ↔ Kc_number_pair_d ω o t T h p :=
    readₛ kc_number_pair_sat_l Z.1 (η.push p) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) .newest
  have eq : G = F := Z.1.eq_of_same_members _ _ fun p => by
    constructor
    · intro hp
      obtain_dep ⟨i,_,a,aT,code,j,jw,aj,sw⟩ := (read p).mp ((hG p).mp hp).2
      obtain_dep ⟨q,hq,qF⟩ := (graph i a).mpr ⟨aT,j,jw,aj,sw⟩
      exact ((I).unique hq code) ▸ qF
    · intro hp
      obtain_dep ⟨i,a,code⟩ := bij.1.1.1.1 p hp
      have ia : Rd_entry_d i a F := ⟨p,code,hp⟩
      obtain_dep ⟨aT,j,jw,aj,sw⟩ := (graph i a).mp ia
      have iw := sub i (bij.1.1.input_mem_of_pairMember ia)
      exact (hG p).mpr ⟨(prod p).mpr ⟨i,iw,a,aT,code⟩,
        (read p).mpr ⟨i,iw,a,aT,code,j,jw,aj,sw⟩⟩
  have fX : M.mem F X := eq ▸ gX
  let ψ : UnarySchema 2 := {code := closedₛ Formula.existsMem (.bound 1) (rd_entry0_m (.bound 1) .newest (.bound 3))}
  let σ : Env N 2 := ⟨Fin.cases ⟨T,tX⟩ (fun _ => ⟨F,fX⟩),fun _ => ⟨T,tX⟩⟩
  obtain_dep ⟨E,eX,hE⟩ := kq_separate_delta_l Z src tr sep ψ (by
    simp only [schema_read, ψ]
    exact .existsMem _ (rd_entry0_delta_l ..)) σ ⟨ω,wX⟩
  let ξ : Env M 2 := image_env_l (Subtype.val : N.Domain → M.Domain) σ
  have r i : ψ.denote ξ i ↔ ∃ a, M.mem a T ∧ Rd_entry_d i a F := by
    simp only [ψ,schema_eval,Formula.satisfies_existsMem_iff,rd_entry0_sat_l Z.1]
    rfl
  have ed : E = D := Z.1.eq_of_same_members _ _ fun i => by
    refine (hE i).trans ((and_congr_right fun _ => r i).trans ⟨?_,?_⟩)
    · rintro ⟨_,a,_,ia⟩
      exact bij.1.1.input_mem_of_pairMember ia
    · intro iD
      exact ⟨sub i iD,bij.1.1.2.2 i iD⟩
  exact_pack ⟨D,F,ed ▸ eX,fX,sub,bij,root⟩

private set_predicate Kc_body_bit_d / kc_body_bit_m (D T F i j) in M :=
  ⟪(i ∈ D ∧ Formula.satisfies_extensionalEq_iff_eq(i,j)) ∨ ∃ a ∈ T, ∃ c ∈ T,
    rd_entry0_sat_l(i,a,F) ∧ rd_entry0_sat_l(j,c,F) ∧ a ∈ c⟫

private set_predicate Kc_body_active_d / kc_body_active_m (ω D T F f g k) in M :=
  ⟪∃ i ∈ ω, ∃ j ∈ ω, rd_entry0_sat_l(k,i,f) ∧ rd_entry0_sat_l(k,j,g) ∧ Kc_body_bit_d(D,T,F,i,j)⟫

private theorem kc_body_active_delta_l {n} (ω D T F f g k : Term n) :
    (kc_body_active_m ω D T F f g k).IsDelta0 :=
  .existsMem _ (.existsMem _ (.conj (rd_entry0_delta_l ..) (.conj (rd_entry0_delta_l ..)
    (.disj (.conj (.mem ..) (.atom ..)) (.existsMem _ (.existsMem _
      (.conj (rd_entry0_delta_l ..) (.conj (rd_entry0_delta_l ..) (.mem ..)))))))))

private set_predicate Kc_body_pair_d / kc_body_pair_m (ω o D T F f g p) in M :=
  ⟪∃ k ∈ ω, ∃ e ∈ ω, kpair0_sat_l(p,k,e) ∧
    ((KP.succ0_sat_l(e,k) ∧ Kc_body_active_d(ω,D,T,F,f,g,k)) ∨
      (Formula.satisfies_extensionalEq_iff_eq(e,o) ∧ ¬ Kc_body_active_d(ω,D,T,F,f,g,k)))⟫

/-- 给定模型内的可数传递覆盖，模型直接分离出同一规范二值实数及其有根坍塌证书。 -/
theorem kc_encode_native_l {X c R ω o L f g T h x : M.Domain}
    (src : Smem_d I c X R) (tr : M.TransitiveSet X)
    (sep : Sep_schema_d (smdl_structure_l I (R := R) src.1.2.1)) (alg : Sc_algebra_d X)
    (hw : M.IsOmega ω) (hz : ∀ a, ¬ M.mem a o) (ow : M.mem o ω)
    (wX : M.mem ω X) (lX : M.mem L X) (fX : M.mem f X) (gX : M.mem g X)
    (tX : M.mem T X) (hX : M.mem h X) (prod : M.IsCartesianProduct I L ω ω)
    (index : Kc_index_d I ω f g) (cover : Kc_cover_d ω T h x) :
    ∃ b, M.mem b X ∧ Fn0_d ω ω b ∧ ∃ D F, M.mem D X ∧ M.mem F X ∧ Kc_iso_d ω o f g b D T F x := by
  classical
  obtain_dep ⟨D,F,dX,hF,sub,bij,root⟩ := kc_number_native_l Z src tr sep alg wX tX hX ow cover
  let N := smdl_structure_l I (R := R) src.1.2.1
  let ρ : Env N 7 := ⟨fun i => [⟨ω,wX⟩,⟨o,tr ω wX o ow⟩,⟨D,dX⟩,⟨T,tX⟩,⟨F,hF⟩,⟨f,fX⟩,⟨g,gX⟩].get i,
    fun _ => ⟨ω,wX⟩⟩
  let φ : UnarySchema 7 := {
    code := closedₛ[kc_body_pair_m_freeClosed _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl] kc_body_pair_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7) .newest }
  have δ : YesMetaZFC.SetTheory.Definitional.Project.Formula.IsDelta0 φ.code.erase := by
    simp only [schema_read, φ]
    exact .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..)
      (.disj (.conj (KP.succ0_delta_l ..) (kc_body_active_delta_l ..))
        (.conj (.atom ..) (.neg (kc_body_active_delta_l ..))))))
  obtain_dep ⟨b,bX,spec⟩ := kq_separate_delta_l Z src tr sep φ δ ρ ⟨L,lX⟩
  let η : Env M 7 := image_env_l (Subtype.val : N.Domain → M.Domain) ρ
  have read p : φ.denote η p ↔ Kc_body_pair_d ω o D T F f g p :=
    readₛ kc_body_pair_sat_l Z.1 (η.push p) (.bound 1) (.bound 2) (.bound 3) (.bound 4)
      (.bound 5) (.bound 6) (.bound 7) .newest
  let Active := Kc_body_active_d ω D T F f g
  let Value k e := (M.SuccessorOf e k ∧ Active k) ∨ (e = o ∧ ¬ Active k)
  have edges k e : Rd_entry_d k e b ↔ M.mem k ω ∧ M.mem e ω ∧ Value k e := by
    constructor
    · rintro ⟨p,pke,pb⟩
      obtain_dep ⟨k',kw,e',ew,code,test⟩ := (read p).mp ((spec p).mp pb).2
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M pke code
      exact ⟨kw,ew,test⟩
    · rintro ⟨kw,ew,test⟩
      obtain_dep ⟨p,pke⟩ := (I).total k e
      exact ⟨p,pke,(spec p).mpr ⟨(prod p).mpr ⟨k,kw,e,ew,pke⟩,(read p).mpr ⟨k,kw,e,ew,pke,test⟩⟩⟩
  have bfun : Fn0_d ω ω b := by
    refine ⟨fun p pb => ?_,fun k kw => ?_,fun k _ e _ u _ he hu => ?_⟩
    · obtain_dep ⟨k,kw,e,ew,code,_⟩ := (read p).mp ((spec p).mp pb).2
      exact ⟨k,kw,e,ew,code⟩
    · by_cases test : Active k
      · obtain_dep ⟨e,se,ew⟩ := hw.1.2 k kw
        exact ⟨e,ew,(edges k e).mpr ⟨kw,ew,.inl ⟨se,test⟩⟩⟩
      · exact ⟨o,ow,(edges k o).mpr ⟨kw,ow,.inr ⟨rfl,test⟩⟩⟩
    · rcases ((edges k e).mp he).2.2 with ⟨se,yes⟩ | ⟨rfl,no⟩ <;>
        rcases ((edges k u).mp hu).2.2 with ⟨su,yes'⟩ | ⟨rfl,no'⟩
      · exact se.eq Z.1 su
      · exact (no' yes).elim
      · exact (no yes').elim
      · rfl
  have bits (i : M.Domain) (iw : M.mem i ω) (j : M.Domain) (jw : M.mem j ω) :
      Kc_bit_d f g b i j ↔ Kc_body_bit_d D T F i j := by
    rw [kc_bit_rows_l]
    constructor
    · rintro ⟨k,ki,kj,e,step,ke⟩
      have active : Active k := by
        rcases ((edges k e).mp ke).2.2 with ⟨_,yes⟩ | ⟨eq,_⟩
        · exact yes
        · exact (hz k (eq ▸ step.predecessor_mem)).elim
      obtain_dep ⟨a,_,c,_,ka,kc,data⟩ := active
      exact (index.fst.2.2 k (index.fst.bound_l ki).1 a (index.fst.bound_l ka).2 i iw ka ki) ▸
        (index.snd.2.2 k (index.snd.bound_l kj).1 c (index.snd.bound_l kc).2 j jw kc kj) ▸ data
    · intro yes
      have ord := hw.isOrdinal kp
      obtain_dep ⟨k,pair⟩ := oc_pair_exists_l I Z (ord.mem iw) (ord.mem jw)
      obtain_dep ⟨ki,kj⟩ := (index.read k i j).mpr ⟨iw,jw,pair⟩
      have kw := (index.fst.bound_l ki).1
      obtain_dep ⟨e,step,ew⟩ := hw.1.2 k kw
      exact_pack ⟨k,ki,kj,e,step,(edges k e).mpr ⟨kw,ew,.inl ⟨step,i,iw,j,jw,ki,kj,yes⟩⟩⟩
  have diag i (iw : M.mem i ω) : M.mem i D ↔ Kc_bit_d f g b i i := by
    refine (Iff.intro (fun hi => .inl ⟨hi,rfl⟩) ?_).trans (bits i iw i iw).symm
    exact fun h => h.elim And.left fun ⟨_,_,_,_,ia,_,_⟩ => bij.1.1.input_mem_of_pairMember ia
  refine_pack ⟨b,bX,bfun,D,F,dX,hF,sub,diag,bij.1.1.input_mem_of_pairMember root,cover.1,
    fn0_of_function_l kp bij.1.1,bij.2,fun i _ j _ a _ => bij.1.2 i j a,root,?_⟩
  intro i iD j jD a aT c cT ia jc
  have iw := sub i iD
  have jw := sub j jD
  refine ⟨fun h => ?_,fun ac => ?_⟩
  · rcases (bits i iw j jw).mp h.2.2.2 with ⟨_,eq⟩ | ⟨u,_,v,_,iu,jv,uv⟩
    · exact (h.2.2.1 eq).elim
    · exact (bij.1.1.1.2 i u a iu ia) ▸ (bij.1.1.1.2 j v c jv jc) ▸ uv
  · refine ⟨(diag i iw).mp iD,(diag j jw).mp jD,fun eq => ?_,
      (bits i iw j jw).mpr (.inr ⟨a,aT,c,cT,ia,jc,ac⟩)⟩
    exact KP.mem_irrefl_d kp c ((bij.1.1.1.2 j a c (eq ▸ ia) jc) ▸ ac)

end YesMetaZFC.SetTheory.Pmax
