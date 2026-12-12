import YesMetaZFC.SetTheory.Ord.Code.Indexed
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateNaturalCode
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSeparation
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaComposition
import YesMetaZFC.Model.SetTheory.Internal.FiniteRecordRelative
import YesMetaZFC.SetTheory.Card.FiniteAdmissible
import YesMetaZFC.SetTheory.Card.FiniteChoice
import YesMetaZFC.SetTheory.Card.FiniteImage

/-! # 低层中的有编号序数参数

索引与序数的配对值仍在原高度以下，完整证书由低层中的有限记录给出。 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

theorem ja_index0_exists_l (Z : M.Models ZF) {ω A α B ρ i a : M.Domain} (hw : M.IsOmega ω)
    (oa : M.IsOrdinal α) (hB : Ja_value_d A α B) (lim : M.IsLimitOrdinal ρ)
    (nat : M.MemberSubset ω B) (sub : M.MemberSubset ρ B) (iw : M.mem i ω) (ar : M.mem a ρ) :
    ∃ b U, M.mem b ρ ∧ M.mem U B ∧ M.TransitiveSet U ∧ Oc_index0_d U i a b := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  let K := ZF.models_kpi_l Z
  let ow := hw.isOrdinal k
  let cl := (ja_value_closed_l K oa hB).1
  obtain_dep ⟨c,n,l,F,tail⟩ := oc_tail_exists_l Z hw lim ar
  obtain_dep ⟨nw,base,add⟩ := tail.value_l Z hw
  have cr : M.mem c ρ := by
    obtain_dep ⟨z,_,_,zc⟩ := tail.2.2.2.2.2.1
    exact (tail.2.2.2.1.bound_l zc).2
  obtain_dep ⟨t,tw,top⟩ := kp_list_omega_bound_l k hw [i,n]
  have it := top i (by simp) iw
  have nt := top n (by simp) nw
  obtain_dep ⟨X,prod⟩ := ZF.exists_cartesianProduct Z I t t
  obtain_dep ⟨η,P,sq⟩ := oc_square_exists_l Z (ow.mem tw) prod
  obtain_dep ⟨xB,ηB,pB⟩ := rd_nat_square_mem_l Z hw (ja_value_trans_l K hB) cl nat tw sq
  obtain_dep ⟨m,pair⟩ := oc_pair_exists_l I Z (ow.mem iw) (ow.mem nw)
  have mw := oc_pair_natural_l I Z hw iw nw pair
  obtain_dep ⟨b,ab,_⟩ := ZF.ordinalAddition_existsUnique Z I c (ow.mem mw)
  have br := ZF.oa_finite_bound_l Z I hw lim cr mw ab
  obtain_dep ⟨s,G,last⟩ := oc_tail_cert_l Z hw lim br base mw ab
  obtain_dep ⟨l',nl,lw⟩ := hw.1.2 n nw
  obtain_dep ⟨s',ms,sw⟩ := hw.1.2 m mw
  have le := Structure.SuccessorOf.eq Z.1 nl tail.2.2.1
  have se := Structure.SuccessorOf.eq Z.1 ms last.2.2.1
  subst l' s'
  have fB := rd_finite_seq_mem_l Z hw cl (nat n nw) lw (fn0_function_l k (tail.2.2.2.1.mono_target_l sub))
  have gB := rd_finite_seq_mem_l Z hw cl (nat m mw) sw (fn0_function_l k (last.2.2.2.1.mono_target_l sub))
  let row : Fin 11 → {y // M.mem y B} := fun j =>
    [⟨c,sub c cr⟩,⟨n,nat n nw⟩,⟨m,nat m mw⟩,⟨l,nat l lw⟩,⟨s,nat s sw⟩,⟨F,fB⟩,⟨G,gB⟩,⟨t,nat t tw⟩,⟨X,xB⟩,⟨η,ηB⟩,⟨P,pB⟩].get j
  obtain_dep ⟨r,tuple⟩ := rt_tuple_exists_l k (fun j => (row j).val)
  have rB := rd_tuple_mem_l k cl tuple (fun j => (row j).property)
  obtain_dep ⟨U,uB,tu,rU⟩ := ja_transitive_enclosure_l Z hB rB
  have mem := Rt_tuple_d.members_l tuple tu rU
  obtain_dep ⟨ω',hw',nn⟩ := KPi.exists_omega_l K
  exact ⟨b,U,br,uB,tu,c,mem 0,n,mem 1,m,mem 2,l,mem 3,s,mem 4,F,mem 5,G,mem 6,t,mem 7,X,mem 8,η,mem 9,P,mem 10,
    tail.retarget_l (fun _ _ h => (rd_entry_transitive_l tu (mem 5) h).2),
    last.retarget_l (fun _ _ h => (rd_entry_transitive_l tu (mem 6) h).2),
    (nn t).mp ((hw'.eq_l Z.1 hw).symm ▸ tw),it,nt,sq,(sq.entry_l Z it nt).mpr pair⟩

variable (k : M.Models KP) in
/-- 每个码记录一个索引和一个序数，因此保留次序以及重复参数。 -/
set_predicate Ra_is_d / ra_is_m (U n F P) in M using k, k.1 :=
  ⟪KP.n0_sat_l(n) ∧ Fn0_d(n,U,F) ∧
    (∀ i ∈ n, ∀ a ∈ U, rd_entry0_sat_l(i,a,F) → ∃ y ∈ P, Oc_index0_d(U,i,a,y)) ∧
    ∀ y ∈ P, ∃ i ∈ n, ∃ a ∈ U, rd_entry0_sat_l(i,a,F) ∧ Oc_index0_d(U,i,a,y)⟫

theorem ra_is_delta_l {d} (U n F P : Term d) : (ra_is_m U n F P).IsDelta0 :=
  .conj (KP.n0_delta_l _) (.conj (fn0_delta_l ..) (.conj
    (.forallMem _ (.forallMem _ (.imp (rd_entry0_delta_l ..) (.existsMem _ (oc_index0_delta_l ..)))))
    (.forallMem _ (.existsMem _ (.existsMem _ (.conj (rd_entry0_delta_l ..) (oc_index0_delta_l ..)))))))

theorem Ra_is_d.unique_l (Z : M.Models ZF) {ω U V n m F G P : M.Domain} (hw : M.IsOmega ω)
    (h : Ra_is_d U n F P) (g : Ra_is_d V m G P) : n = m ∧ F = G := by
  let k := ZF.modelsKP Z
  have sub {U V n m F G} (h : Ra_is_d U n F P) (g : Ra_is_d V m G P) {i a} (ia : Rd_entry_d i a F) :
      Rd_entry_d i a G := by
    obtain_dep ⟨y,yP,hy⟩ := h.2.2.1 i (h.2.1.bound_l ia).1 a (h.2.1.bound_l ia).2 ia
    obtain_dep ⟨j,_,b,_,jb,hb⟩ := g.2.2.2 y yP
    obtain ⟨rfl,rfl⟩ := (hy.value_l Z hw).injective_l Z hw (hb.value_l Z hw)
    exact jb
  have eq := (fn0_function_l k h.2.1).1.1.eq_of_pairMember_iff Z.1 (fn0_function_l k g.2.1).1.1
    (fun _ _ => ⟨sub h g,sub g h⟩)
  subst G
  exact ⟨h.2.1.domain_eq_l Z.1 g.2.1,rfl⟩

/-- 有界嵌入同时搬运序数列与其编码证书。 -/
theorem Ra_is_d.image_l (k : M.Models KP) {c R X A d S Y B j U n F P U' n' F' P' : M.Domain}
    (sx : Spred_d (kp_pair_l k) c X A R) (sy : Spred_d (kp_pair_l k) d Y B S)
    (f : Spred_s0map_d (kp_pair_l k) c R d S j sx.1 sy.1) (tx : M.TransitiveSet X) (ty : M.TransitiveSet Y)
    (uu : Rd_entry_d U U' j) (nn : Rd_entry_d n n' j) (ff : Rd_entry_d F F' j) (pp : Rd_entry_d P P' j) :
    Ra_is_d U n F P ↔ Ra_is_d U' n' F' P' := by
  let ρ (U n F P : M.Domain) : Env M 4 := ⟨fun l => [U,n,F,P].get l,fun _ => U⟩
  let φ := ra_is_m (.bound 0 : Term 4) (.bound 1) (.bound 2) (.bound 3)
  have read U n F P : Formula.satisfies (ρ U n F P) φ ↔ Ra_is_d U n F P := ra_is_sat_l k ..
  have pc : φ.FreeClosed := by balance [ra_is_m_freeClosed, Eq.refl]
  have image : ∀ l, Rd_entry_d ((ρ U n F P).bound l) ((ρ U' n' F' P').bound l) j :=
    Fin.cases uu (Fin.cases nn (Fin.cases ff (Fin.cases pp (fun l => l.elim0))))
  exact (read U n F P).symm.trans ((f.base_l _ k sx sy tx ty (ra_is_delta_l ..) pc _ _ image).trans (read U' n' F' P'))

/-- 在同一限序数内读回编码列的所有值。 -/
theorem Ra_is_d.sequence_l (Z : M.Models ZF) {ω U n F P ρ : M.Domain} (hw : M.IsOmega ω)
    (lim : M.IsLimitOrdinal ρ) (small : M.MemberSubset P ρ) (h : Ra_is_d U n F P) :
    M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) F n ρ := by
  refine fn0_function_l (ZF.modelsKP Z) (h.2.1.retarget_l (fun i a ia => ?_))
  obtain ⟨hi,ha⟩ := h.2.1.bound_l ia
  obtain_dep ⟨b,bP,code⟩ := h.2.2.1 i hi a ha ia
  exact (code.value_l Z hw).bound_l Z hw lim (small b bP)

/-- 已进入 Σ₁ 图像的序数列支持，其唯一解码列也进入同一个图像。 -/
theorem Ra_is_d.pullback_l (Z : M.Models ZF) {ω c R X A d S Y B j n n' P P' U' F' : M.Domain}
    (hw : M.IsOmega ω) (sx : Spred_d (kp_pair_l (ZF.modelsKP Z)) c X A R) (sy : Spred_d (kp_pair_l (ZF.modelsKP Z)) d Y B S)
    (f : Spred_s1map_d (kp_pair_l (ZF.modelsKP Z)) c R d S j sx.1 sy.1) (tx : M.TransitiveSet X) (ty : M.TransitiveSet Y)
    (nn : Rd_entry_d n n' j) (pp : Rd_entry_d P P' j) (uY : M.mem U' Y) (fY : M.mem F' Y) (code : Ra_is_d U' n' F' P') :
    ∃ U F, M.mem U X ∧ Rd_entry_d F F' j ∧ Ra_is_d U n F P := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  let mat := ra_is_m (.bound 1 : Term 4) (.bound 2) .newest (.bound 3)
  let φ : Formula 1 2 := .existsE (.existsE (pr_base_m mat))
  have dm : mat.IsDelta0 := ra_is_delta_l ..
  have cp : φ.FreeClosed := pr_base_closed_l _ (ra_is_m_freeClosed _ _ _ _ rfl rfl rfl rfl)
  have read {c D A R} (s : Spred_d I c D A R) (tr : M.TransitiveSet D)
      (η : Env (smdl_structure_l I (R := R) s.1.2.1) 2) : Formula.satisfies η φ ↔
        ∃ U F : {x // M.mem x D}, Ra_is_d U.val (η.bound 0).val F.val (η.bound 1).val := by
    simp only [φ,Formula.satisfies_exists_iff, pr_base_sat_l I k s tr _ _ dm,mat,ra_is_sat_l k,pr_eval_l]
    rfl
  let ρ : Env (smdl_structure_l I (R := R) sx.1.2.1) 2 :=
    ⟨Fin.cases ⟨n,f.inject.1.input_mem_of_pairMember nn⟩ (fun _ => ⟨P,f.inject.1.input_mem_of_pairMember pp⟩),
      fun _ => ⟨n,f.inject.1.input_mem_of_pairMember nn⟩⟩
  let η : Env (smdl_structure_l I (R := S) sy.1.2.1) 2 :=
    ⟨Fin.cases ⟨n',f.inject.1.output_mem_of_pairMember nn⟩ (fun _ => ⟨P',f.inject.1.output_mem_of_pairMember pp⟩),
      fun _ => ⟨n',f.inject.1.output_mem_of_pairMember nn⟩⟩
  have eq := f.source φ cp (.existsE (.existsE (.bounded (.pure dm)))) ρ η (Fin.cases nn (fun _ => pp))
  obtain_dep ⟨U,F,h⟩ := (read sx tx ρ).mp (eq.mpr ((read sy ty η).mpr ⟨⟨U',uY⟩,⟨F',fY⟩,code⟩))
  obtain_dep ⟨V,_,uv⟩ := f.inject.1.2.2 U.val U.property
  obtain_dep ⟨G,_,fg⟩ := f.inject.1.2.2 F.val F.property
  have value := (Ra_is_d.image_l k sx sy (f.s0_l I) tx ty uv nn fg pp).mp h
  exact ⟨U.val,F.val,U.property,((value.unique_l Z hw code).2 ▸ fg),h⟩

variable (k : M.Models KP) in
private set_predicate Ra_is_row_d / ra_is_row_m (ρ F i w) in M using k, k.1 :=
  ⟪∃ a b V, rd_entry0_sat_l(i,a,F) ∧ b ∈ ρ ∧ kpair0_sat_l(w,V,b) ∧ Oc_index0_d(V,i,a,b)⟫

/-- 在低层中编码任意内部有限的低序数列，并在同一低层给出全部核验数据。 -/
theorem ja_is_exists_l (Z : M.Models ZF) {ω A α B ρ n F : M.Domain} (hw : M.IsOmega ω)
    (oa : M.IsOrdinal α) (hB : Ja_value_d A α B) (lim : M.IsLimitOrdinal ρ)
    (nat : M.MemberSubset ω B) (sub : M.MemberSubset ρ B) (nw : M.mem n ω)
    (fn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) F n ρ) :
    ∃ U P, M.mem U B ∧ M.mem P B ∧ Finite_d (kp_pair_l (ZF.modelsKP Z)) ω P ∧ M.MemberSubset P ρ ∧
      Ra_is_d U n F P := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  let K := ZF.models_kpi_l Z
  let cl := (ja_value_closed_l K oa hB).1
  let η : Env M 2 := ⟨fun i => [F,ρ].get i,fun _ => ρ⟩
  let φ : BinarySchema 2 := {code := closedₛ ra_is_row_m (.bound 3) (.bound 2) (.bound 1) .newest}
  have sat i w : φ.denote η i w ↔ Ra_is_row_d ρ F i w := readₛ ra_is_row_sat_l k ..
  obtain_dep ⟨R,fr,rows⟩ := ZF.finite_uniformize_l I Z hw nw φ η (Y := B) (by
    intro i hi
    obtain_dep ⟨a,ar,ia⟩ := fn.2.2 i hi
    obtain_dep ⟨b,V,br,vB,_,cert⟩ := ja_index0_exists_l Z hw oa hB lim nat sub ((hw.isOrdinal k).transitive n nw i hi) ar
    obtain_dep ⟨w,pair⟩ := I.total V b
    exact ⟨w,cl .opair V b V vB (sub b br) vB w (rd_opair_value_l Z.1 pair),
      (sat i w).mpr ⟨a,b,V,ia,br,pair,cert⟩⟩)
  let f := fn0_of_function_l k fn
  have fB := rd_finite_seq_mem_l Z hw cl (nat n nw) nw (fn0_function_l k (f.mono_target_l sub))
  have rB := rd_finite_seq_mem_l Z hw cl (nat n nw) nw fr
  obtain_dep ⟨G,fg⟩ := I.total F R
  have gB := cl .opair F R F fB rB fB G (rd_opair_value_l Z.1 fg)
  obtain_dep ⟨U,uB,tu,gU⟩ := ja_transitive_enclosure_l Z hB gB
  obtain ⟨fU,rU⟩ := fg.mem_l M tu gU
  have aU {i a} (ia : Rd_entry_d i a F) := (rd_entry_transitive_l tu fU ia).2
  have row {i w} (iw : Rd_entry_d i w R) : ∃ a b V, Rd_entry_d i a F ∧ M.mem b ρ ∧
      KPair_d M w V b ∧ Oc_index0_d U i a b := by
    obtain_dep ⟨a,b,V,ia,br,pair,cert⟩ := (sat i w).mp (rows i w iw)
    have vU := (pair.mem_l M tu (rd_entry_transitive_l tu rU iw).2).1
    exact ⟨a,b,V,ia,br,pair,cert.mono_l (tu V vU)⟩
  obtain_dep ⟨D,dB,ran⟩ := cl.exists_l k .range rB rB rB
  obtain_dep ⟨P,pB,proj⟩ := cl.exists_l k .range dB dB dB
  have code b : M.mem b P ↔ ∃ i w V, Rd_entry_d i w R ∧ KPair_d M w V b := by
    refine ⟨fun h => ?_,fun ⟨i,w,V,iw,pair⟩ => (proj b).mpr ⟨V,w,pair,(ran w).mpr ⟨i,iw⟩⟩⟩
    obtain_dep ⟨V,w,pair,wD⟩ := (proj b).mp h
    obtain_dep ⟨i,iw⟩ := (ran w).mp wD
    exact ⟨i,w,V,iw,pair⟩
  have small b (bP : M.mem b P) : M.mem b ρ := by
    obtain_dep ⟨i,w,V,iw,pair⟩ := (code b).mp bP
    obtain_dep ⟨a,c,W,_,cr,pair',_⟩ := row iw
    exact (kpair_injective_l M pair' pair).2 ▸ cr
  let ξ : Env M 1 := ⟨fun _ => R,fun _ => R⟩
  let ψ : BinarySchema 1 := {code := closedₛ .existsE (.existsE (.conj
    (rd_entry0_m (.bound 3) (.bound 1) (.bound 4)) (kpair0_m (.bound 1) .newest (.bound 2))))}
  have read i b : ψ.denote ξ i b ↔ ∃ w V, Rd_entry_d i w R ∧ KPair_d M w V b := by
    simp only [ψ,schema_read,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,rd_entry0_sat_l Z.1,kpair0_sat_l Z.1]
    rfl
  have fin : Finite_d I ω P := ZF.finite_defined_image_l I Z hw
    ⟨n,nw,ZF.exists_inclusionInjection Z I (fun _ h => h)⟩ ψ ξ
    (fun i hi => by
      obtain_dep ⟨w,_,iw⟩ := fr.2.2 i hi
      obtain_dep ⟨_,b,V,_,_,pair,_⟩ := row iw
      exact ⟨b,(read i b).mpr ⟨w,V,iw,pair⟩⟩)
    (fun i _ b c hb hc => by
      obtain_dep ⟨w,V,iw,pair⟩ := (read i b).mp hb
      obtain_dep ⟨w',W,iw',pair'⟩ := (read i c).mp hc
      have eq := fr.1.2 i w w' iw iw'
      subst w'
      exact (kpair_injective_l M pair pair').2)
    (fun b => (code b).trans ⟨fun ⟨i,w,V,iw,pair⟩ => ⟨i,fr.input_mem_of_pairMember iw,(read i b).mpr ⟨w,V,iw,pair⟩⟩,
      fun ⟨i,_,h⟩ => ⟨i,(read i b).mp h⟩⟩)
  obtain_dep ⟨ω',hw',nn⟩ := KPi.exists_omega_l K
  refine ⟨U,P,uB,pB,fin,small,(nn n).mp ((hw'.eq_l Z.1 hw).symm ▸ nw),f.retarget_l (fun _ _ => aU),?_,?_⟩
  · intro i hi a _ ia
    obtain_dep ⟨w,_,iw⟩ := fr.2.2 i hi
    obtain_dep ⟨a',b,V,ia',_,pair,cert⟩ := row iw
    exact ⟨b,(code b).mpr ⟨i,w,V,iw,pair⟩,fn.1.2 i a' a ia' ia ▸ cert⟩
  · intro b bP
    obtain_dep ⟨i,w,V,iw,pair⟩ := (code b).mp bP
    obtain_dep ⟨a,c,W,ia,_,pair',cert⟩ := row iw
    exact ⟨i,fr.input_mem_of_pairMember iw,a,aU ia,ia,(kpair_injective_l M pair' pair).2 ▸ cert⟩

end YesMetaZFC.SetTheory.InnerModel
