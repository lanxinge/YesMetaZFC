import YesMetaZFC.SetTheory.LargeCardinal.Demand.MeasureForcingFinite

section _merged_0_MeasureForcingIndex
/-! # 提升池用新测度重编商表，旧词号沿实际双射保留 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal Descriptive Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {N : Structure.{v}} (Z : M.Models ZF) (ZN : N.Models ZF)
variable (e : M.Domain → N.Domain) (ei : Function.Injective e)
variable (ef : ∀ a x, N.mem x (e a) ↔ ∃ d, M.mem d a ∧ e d = x)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "J" => kp_pair_l (ZF.modelsKP ZN)

private set_predicate Rq_reindexed_chart_d / rq_reindexed_chart_m (K F π V d) in N :=
  ⟪∃ U a b X A δ q A' r, rd_entry0_sat_l(U,V,π) ∧ rd_entry0_sat_l(U,a,K) ∧
    rd_entry0_sat_l(U,b,F) ∧ Rd_quad_d(a,X,A,δ,q) ∧ Rd_quad_d(b,V,A',δ,r) ∧ Rd_quad_d(d,X,A',δ,r)⟫

structure Rq_pool_alignment_d (κ θ U_t L : M.Domain) (V_t K π : N.Domain) : Prop where
  map : N.IsSetBijectionFromTo J π (e U_t) V_t
  read : ∀ U c X A δ q V, Rd_entry_d U c L → Rd_quad_d c X A δ q → Rd_entry_d (e U) V π →
    ∃ d A' r, Rd_entry_d V d K ∧ Rd_quad_d d (e X) A' (e δ) r ∧
      FilterZF.Maximal_d (ℳ := N) (e X) V ∧ Ed_complete_d (e κ) (e X) V ∧
      (∀ B, N.mem B V ↔ N.MemberSubset B (e X) ∧ ∃ C, M.mem C U ∧ N.MemberSubset (e C) B) ∧
      Rq_ordinal_quotient_d ZN (e X) (e θ) V A' (e δ) r ∧
      ∀ f a, Rd_entry_d f a q → Rd_entry_d (e f) (e a) r

include Z ZN ei ef in
/-- 同一张实际提升表按新测度编号，可直接用于扩张中的候选树证明。 -/
theorem rq_reindex_charts_l (CN : N.Models ZFC)
    {ω P κ θ U_t C L : M.Domain} {A F V_t π : N.Domain}
    (hw : M.IsOmega ω) (hw' : N.IsOmega (e ω))
    (old : Rq_pool_quotients_d Z ω P θ U_t C L)
    (lifted : Rq_lifted_pool_d ZN (e κ) (e θ) (e U_t) (e L) A F)
    (bij : N.IsSetBijectionFromTo J π (e U_t) V_t)
    (graph : ∀ U V, Rd_entry_d U V π ↔ ∃ c A δ q, Rd_entry_d U c F ∧ Rd_quad_d c V A δ q) :
    ∃ D K, Rq_pool_quotients_d ZN (e ω) (e P) (e θ) V_t D K ∧
      Rq_pool_alignment_d ZN e κ θ U_t L V_t K π := by
  let kp := ZF.modelsKP Z
  let kn := ZF.modelsKP ZN
  have edge := image_entry_iff_l e ei ef (KP.exists_pair kp) ZN.1
  have ol := image_function_l (hEN := ZN.1) (hPN := KP.exists_pair kn)
    e ei ef (fn0_function_l kp old.function)
  have lf := fn0_function_l kn lifted.function
  have quad {c X A δ q} (code : Rd_quad_d c X A δ q) : Rd_quad_d (e c) (e X) (e A) (e δ) (e q) := by
    obtain_dep ⟨p,hp,s,hs,hc⟩ := code
    exact ⟨e p,image_kpair_l e ef hp,e s,image_kpair_l e ef hs,image_kpair_l e ef hc⟩
  let ρ : Env N 3 := ⟨fun i => [π,F,e L].get i,fun _ => π⟩
  let φ : BinarySchema 3 := {code := closedₛ (rq_reindexed_chart_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest)}
  have sat V d : φ.denote ρ V d ↔ Rq_reindexed_chart_d (e L) F π V d := readₛ rq_reindexed_chart_sat_l ZN.1 ..
  obtain_dep ⟨D,K,kf,law⟩ := ZFC.collect_choice_l J CN φ ρ V_t (fun V v_t => by
    obtain_dep ⟨U,_,uv⟩ := bij.2 V v_t
    obtain_dep ⟨c,A',δ',r,uc,new⟩ := (graph U V).mp uv
    obtain_dep ⟨d,X,B,δ,q,V',B',r',ud,code,h,_,_,_,_,_⟩ := lifted.row U c uc
    obtain_dep ⟨eq,eb,eδ,er⟩ := h.unique_l new
    subst V' B' δ' r'
    obtain_dep ⟨a,ac⟩ := rd_quad_exists_l kn X A' δ r
    exact ⟨a,(sat V a).mpr ⟨U,d,c,X,B,δ,q,A',r,uv,ud,uc,code,new,ac⟩⟩)
  have read {U c X A δ q : M.Domain} {V d : N.Domain}
      (uc : Rd_entry_d U c L) (code : Rd_quad_d c X A δ q) (uv : Rd_entry_d (e U) V π)
      (vd : Rd_entry_d V d K) :
      ∃ A' r, Rd_quad_d d (e X) A' (e δ) r ∧
        FilterZF.Maximal_d (ℳ := N) (e X) V ∧ Ed_complete_d (e κ) (e X) V ∧
        (∀ B, N.mem B V ↔ N.MemberSubset B (e X) ∧ ∃ C, M.mem C U ∧ N.MemberSubset (e C) B) ∧
        Rq_ordinal_quotient_d ZN (e X) (e θ) V A' (e δ) r ∧
        ∀ f a, Rd_entry_d f a q → Rd_entry_d (e f) (e a) r := by
    obtain_dep ⟨u,a,b,Y,A₀,β,p,A',r,uv',ua,ub,oldcode,newcode,code'⟩ := (sat V d).mp (law V d vd)
    have eq := bij.1.2 u (e U) V uv' uv
    subst u
    obtain_dep ⟨a',Y',A₁,β',p',V',A'',r',ua',oldcode',newcode',v,comp,basis,h,ag⟩ := lifted.row (e U) b ub
    have eq := ol.1.2 (e U) a' (e c) ua' ((edge U c L).mp uc)
    subst a'
    have eq := ol.1.2 (e U) a (e c) ua ((edge U c L).mp uc)
    subst a
    obtain_dep ⟨rfl,rfl,rfl,rfl⟩ := (quad code).unique_l oldcode
    obtain_dep ⟨rfl,rfl,rfl,rfl⟩ := (quad code).unique_l oldcode'
    obtain_dep ⟨rfl,rfl,_,rfl⟩ := newcode.unique_l newcode'
    refine_pack ⟨A',r,code',v,comp,fun B => (basis B).trans (and_congr_right fun _ => ?_),h,?_⟩
    · exact ⟨fun ⟨y,yu,yb⟩ => by
        obtain ⟨C,cu,rfl⟩ := (ef U y).mp yu
        exact ⟨C,cu,yb⟩,
      fun ⟨C,cu,cb⟩ => ⟨e C,(image_member_l e ei ef).mpr cu,cb⟩⟩
    · intro f a fa
      have hf := (fn0_function_l kp old.function).input_mem_of_pairMember uc
      obtain_dep ⟨n,Y,G,γ,w,_,c',_,_,h₀⟩ := old.row U c uc
      obtain_dep ⟨rfl,rfl,rfl,rfl⟩ := code.unique_l c'
      exact ag (e f) ((image_member_l e ei ef).mpr (h₀.function.input_mem_of_pairMember fa))
        (e a) ((image_member_l e ei ef).mpr (h₀.function.output_mem_of_pairMember fa)) ((edge f a q).mp fa)
  refine ⟨D,K,⟨fn0_of_function_l kn kf,fun V d vd => ?_⟩,bij,fun U c X A δ q V uc code uv => ?_⟩
  · obtain_dep ⟨u,_,uv⟩ := bij.2 V (kf.input_mem_of_pairMember vd)
    obtain ⟨U,u_t,rfl⟩ := (ef U_t u).mp (bij.1.1.input_mem_of_pairMember uv)
    obtain_dep ⟨c,_,uc⟩ := old.function.2.1 U u_t
    obtain_dep ⟨n,X,A,δ,q,nw,code,xx,_,_⟩ := old.row U c uc
    obtain_dep ⟨A',r,cd,v,_,_,h,_⟩ := read uc code uv vd
    exact_pack ⟨e n,e X,A',e δ,r,(image_member_l e ei ef).mpr nw,cd,
      rq_words_image_l Z ZN e ei ef hw hw' nw xx,v,h⟩
  · obtain_dep ⟨d,_,vd⟩ := kf.2.2 V (bij.1.1.output_mem_of_pairMember uv)
    obtain_dep ⟨A',r,rest⟩ := read uc code uv vd
    exact ⟨d,A',r,vd,rest⟩

include Z ZN ei ef in
/-- 扩张中所有提升候选词沿字母双射继承原词编号。 -/
theorem rq_reindex_words_l {ω U_t L i : M.Domain} {V_t π : N.Domain}
    (hw : M.IsOmega ω) (hw' : N.IsOmega (e ω))
    (words : Fseq_space_d I ω U_t L) (ii : M.IsSetInjectionFromTo I i L ω)
    (bij : N.IsSetBijectionFromTo J π (e U_t) V_t) :
    ∃ L' i', Fseq_space_d J (e ω) V_t L' ∧ N.IsSetInjectionFromTo J i' L' (e ω) ∧
      ∀ t' j, Rd_entry_d t' j i' ↔ ∃ t k, Rd_entry_d t k i ∧ e k = j ∧ Fseq_recode_d J π (e t) t' := by
  let kp := ZF.modelsKP Z
  let kn := ZF.modelsKP ZN
  obtain_dep ⟨L',words'⟩ := ZF.fseq_space_exists_l J ZN hw' V_t
  have es := image_fseq_l Z ZN e ei ef hw hw' words
  obtain_dep ⟨F,fb,law,_⟩ := ZF.fseq_recode_l J ZN hw' es words' bij
  obtain_dep ⟨G,gb,inv⟩ := ZF.exists_inverseBijectionWithPairs ZN J fb
  have ei' := image_injection_l (hEN := ZN.1) (hPN := KP.exists_pair kn) e ei ef ii
  obtain_dep ⟨i',fn,comp⟩ := ZF.exists_compositionFunction ZN J gb.1.1 ei'.1
  refine ⟨L',i',words',⟨fn,?_⟩,fun t' j => ?_⟩
  · intro p q j pj qj
    obtain_dep ⟨_,u,pu,uj⟩ := (comp p j).mp pj
    obtain_dep ⟨_,v,qv,vj⟩ := (comp q j).mp qj
    exact gb.1.2 p q u pu ((ei'.2 u v j uj vj).symm ▸ qv)
  · constructor
    · intro tj
      obtain_dep ⟨_,u,tu,uj⟩ := (comp t' j).mp tj
      obtain_dep ⟨t,k,tk,eq,ej⟩ := (image_entries_l e ef ii.1.1.1 u j).mp uj
      exact ⟨t,k,tk,ej,((law (e t) t').mp ((inv t' (e t)).mp (eq.symm ▸ tu))).2⟩
    · rintro ⟨t,k,tk,rfl,rec⟩
      have tl := ii.1.input_mem_of_pairMember tk
      have it := (image_entry_iff_l e ei ef (KP.exists_pair kp) ZN.1 t k i).mp tk
      have tg := (inv t' (e t)).mpr ((law (e t) t').mpr ⟨(image_member_l e ei ef).mpr tl,rec⟩)
      exact (comp t' (e k)).mpr ⟨gb.1.1.input_mem_of_pairMember tg,e t,tg,it⟩

end YesMetaZFC.SetTheory.LargeCardinal
end _merged_0_MeasureForcingIndex

section _merged_1_MeasureForcingCandidate
/-! # 每个原有限候选与其实际提升逐点等价 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal Descriptive Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {N : Structure.{v}} (Z : M.Models ZF) (ZN : N.Models ZF)
variable (e : M.Domain → N.Domain) (ei : Function.Injective e)
variable (ef : ∀ a x, N.mem x (e a) ↔ ∃ d, M.mem d a ∧ e d = x)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "J" => kp_pair_l (ZF.modelsKP ZN)

include Z ZN ei ef in
private theorem rq_sections_image_l {ω P Q T s t n U l X : M.Domain} {t' U' : N.Domain}
    (hw : M.IsOmega ω) (hw' : N.IsOmega (e ω)) (nw : M.mem n ω) (lw : M.mem l ω)
    (xx : Rq_words_d l P X)
    (u : FilterZF.Maximal_d (ℳ := M) X U) (v : FilterZF.Maximal_d (ℳ := N) (e X) U')
    (base : ∀ B, N.mem B U' ↔ N.MemberSubset B (e X) ∧ ∃ A, M.mem A U ∧ N.MemberSubset (e A) B)
    (tf : M.IsSetFunction I t) (tf' : N.IsSetFunction J t')
    (nU : Rd_entry_d n U t) (nU' : Rd_entry_d (e n) U' t') :
    (∃ E, Td_section_test_d ω P Q T s t n E) ↔
      ∃ E, Td_section_test_d (e ω) (e P) (e Q) (e T) (e s) t' (e n) E := by
  let kp := ZF.modelsKP Z
  let kn := ZF.modelsKP ZN
  constructor
  · rintro ⟨E,V,Y,r,nV,ev,yy,fr,rs,sec⟩
    have eq := tf.2 n V U nV nU
    subst V
    obtain_dep ⟨a,ae⟩ := u.2.1 E ev
    have eq := (fn0_function_l kp ((xx a).mp (u.1.1 E ev a ae))).2.1.eq Z.1
      (fn0_function_l kp ((yy a).mp ((sec a).mp ae).1)).2.1
    subst l
    have eq := Z.1.eq_of_same_members Y X fun a => (yy a).trans (xx a).symm
    subst Y
    exact_pack ⟨e E,U',e X,e r,nU',(rq_basis_image_mem_l e ei ef u.1 base).mp ev,
      rq_words_image_l Z ZN e ei ef hw hw' nw xx,(rq_fn_image_l Z ZN e ei ef n ω r).mp fr,
      (image_subset_iff_l e ei ef).mpr rs,
      rq_tag_section_image_l Z ZN e ei ef (fn0_function_l kp fr).1.1 xx sec⟩
  · rintro ⟨E,V,Y,r,nV,ev,yy,fr,rs,sec⟩
    have eq := tf'.2 (e n) V U' nV nU'
    subst V
    have xx' := rq_words_image_l Z ZN e ei ef hw hw' lw xx
    obtain_dep ⟨a,ae⟩ := v.2.1 E ev
    have eq := (fn0_function_l kn ((xx' a).mp (v.1.1 E ev a ae))).2.1.eq ZN.1
      (fn0_function_l kn ((yy a).mp ((sec a).mp ae).1)).2.1
    have eq₀ := ei eq
    subst l
    have eq := ZN.1.eq_of_same_members Y (e X) fun a => (yy a).trans (xx' a).symm
    subst Y
    obtain_dep ⟨m,r₀,_,rf,mn,er⟩ := image_finite_function_pull_l Z ZN e ei ef hw hw'
      ((image_member_l e ei ef).mpr nw) (fn0_function_l kn fr)
    have eq := ei mn
    subst m
    subst r
    obtain_dep ⟨E₀,eU,sec₀⟩ := (rq_concentrates_image_l Z ZN e ei ef rf.1.1 xx u.1 base).mpr ⟨E,ev,sec⟩
    exact_pack ⟨E₀,U,X,r₀,nU,eU,xx,fn0_of_function_l kp rf,(image_subset_iff_l e ei ef).mp rs,sec₀⟩

include Z ZN ei ef in
/-- 每个原候选有限词的集中性和全前缀协调在实际提升中双向保持。 -/
theorem rq_candidate_image_l {ω P Q T s ℓ t κ θ U_t C L : M.Domain} {t' V_t K π : N.Domain}
    (hw : M.IsOmega ω) (hw' : N.IsOmega (e ω)) (lw : M.mem ℓ ω) (ft : Fn0_d ℓ U_t t)
    (old : Rq_pool_quotients_d Z ω P θ U_t C L)
    (lifted : Rq_pool_alignment_d ZN e κ θ U_t L V_t K π)
    (recode : Fseq_recode_d J π (e t) t') :
    Rq_candidate_d ω P Q T s t ↔ Rq_candidate_d (e ω) (e P) (e Q) (e T) (e s) t' := by
  let kp := ZF.modelsKP Z
  let kn := ZF.modelsKP ZN
  have nf := fn0_function_l kn ((rq_fn_image_l Z ZN e ei ef ℓ U_t t).mp ft)
  have tf := fn0_function_l kp ft
  have tf' := recode.function_l J ZN lifted.map.1.1 nf
  have edge := image_entry_iff_l e ei ef (KP.exists_pair kp) ZN.1
  have to {n U : M.Domain} {V : N.Domain} (nU : Rd_entry_d n U t) (uv : Rd_entry_d (e U) V π) :=
    (recode.2 (e n) V).mpr ⟨e U,(edge n U t).mp nU,uv⟩
  have pull {n V : N.Domain} (nv : Rd_entry_d n V t') :
      ∃ i U, Rd_entry_d i U t ∧ e i = n ∧ Rd_entry_d (e U) V π := by
    obtain_dep ⟨u,nu,uv⟩ := (recode.2 n V).mp nv
    obtain_dep ⟨i,U,iu,rfl,rfl⟩ := (image_entries_l e ef tf.1.1 n u).mp nu
    exact ⟨i,U,iu,rfl,uv⟩
  have nw {n U} (nU : Rd_entry_d n U t) := hw.transitive kp ℓ lw n (ft.bound_l nU).1
  have conc {n U : M.Domain} {V : N.Domain} (nU : Rd_entry_d n U t) (uv : Rd_entry_d (e U) V π) :
      (∃ E, Td_section_test_d ω P Q T s t n E) ↔
        ∃ E, Td_section_test_d (e ω) (e P) (e Q) (e T) (e s) t' (e n) E := by
    obtain_dep ⟨c,_,uc⟩ := old.function.2.1 U (ft.bound_l nU).2
    obtain_dep ⟨i,X,A,δ,q,iw,code,xx,u,h⟩ := old.row U c uc
    obtain_dep ⟨d,A',r,vd,cd,v,comp,base,h',_⟩ := lifted.read U c X A δ q V uc code uv
    exact rq_sections_image_l Z ZN e ei ef hw hw' (nw nU) iw xx u v base tf.1 tf'.1 nU (to nU uv)
  have back (sections : ∀ n U, Rd_entry_d n U t → ∃ E, Td_section_test_d ω P Q T s t n E)
      {n m U V : M.Domain} {U' V' : N.Domain}
      (nU : Rd_entry_d n U t) (mV : Rd_entry_d m V t)
      (uv : Rd_entry_d (e U) U' π) (vv : Rd_entry_d (e V) V' π) (nm : M.MemberSubset n m) :
      Rq_project_at_d P n m U V ↔ Rq_project_at_d (e P) (e n) (e m) U' V' := by
    obtain_dep ⟨c,X,A,δ,q,uc,code,xx,u,h⟩ := old.at_section_l Z (ft.bound_l nU).2 (sections n U nU) nU tf.1.2
    obtain_dep ⟨d,Y,B,γ,r,vd,code',yy,v,h'⟩ := old.at_section_l Z (ft.bound_l mV).2 (sections m V mV) mV tf.1.2
    obtain_dep ⟨c',A',q',uc',cc,u',_,ub,_,_⟩ := lifted.read U c X A δ q U' uc code uv
    obtain_dep ⟨d',B',r',vd',dd,v',_,vb,_,_⟩ := lifted.read V d Y B γ r V' vd code' vv
    exact rq_project_image_l Z ZN e ei ef hw hw' (nw nU) (nw mV) nm xx yy u.1 v.1 u' v' ub vb
  have letter {n U : M.Domain} (nU : Rd_entry_d n U t) :=
    lifted.map.1.1.2.2 (e U) ((image_member_l e ei ef).mpr (ft.bound_l nU).2)
  constructor
  · intro c
    refine ⟨fun n V nv => ?_,fun n m U V nu mv nm => ?_⟩
    · obtain_dep ⟨i,W,iw,rfl,wv⟩ := pull nv
      exact (conc iw wv).mp (c.1 i W iw)
    · obtain_dep ⟨i,W,iw,rfl,wu⟩ := pull nu
      obtain_dep ⟨j,Y,jy,rfl,yv⟩ := pull mv
      have ij := (image_subset_iff_l e ei ef).mp nm
      exact (back c.1 iw jy wu yv ij).mp (c.2 i j W Y iw jy ij)
  · intro c
    have first n U (nU : Rd_entry_d n U t) : ∃ E, Td_section_test_d ω P Q T s t n E := by
      obtain_dep ⟨V,_,uv⟩ := letter nU
      exact (conc nU uv).mpr (c.1 (e n) V (to nU uv))
    refine ⟨first,fun n m U V nU mV nm => ?_⟩
    obtain_dep ⟨U',_,uv⟩ := letter nU
    obtain_dep ⟨V',_,vv⟩ := letter mV
    exact (back first nU mV uv vv nm).mpr (c.2 (e n) (e m) U' V' (to nU uv) (to mV vv)
      ((image_subset_iff_l e ei ef).mpr nm))

end YesMetaZFC.SetTheory.LargeCardinal
end _merged_1_MeasureForcingCandidate
