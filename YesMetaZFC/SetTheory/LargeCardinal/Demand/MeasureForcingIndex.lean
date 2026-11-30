import YesMetaZFC.SetTheory.LargeCardinal.Demand.MeasureForcingFinite

/-! # 提升池用新测度重编商表，旧词号沿实际双射保留 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal Descriptive Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {N : Structure.{v}} (Z : M.Models ZF) (ZN : N.Models ZF)
variable (e : M.Domain → N.Domain) (ei : Function.Injective e)
variable (ef : ∀ a x, N.mem x (e a) ↔ ∃ d, M.mem d a ∧ e d = x)
local notation "I" => kp_pair_l (ZF.modelsKP Z)
local notation "J" => kp_pair_l (ZF.modelsKP ZN)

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
    obtain ⟨p,hp,s,hs,hc⟩ := code
    exact ⟨e p,image_kpair_l e ef hp,e s,image_kpair_l e ef hs,image_kpair_l e ef hc⟩
  let ρ : Env N 3 := ⟨fun i => [π,F,e L].get i,fun _ => π⟩
  let φ : BinarySchema 3 := {code := closedₛ (rq_reindexed_chart_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest)}
  have sat V d : φ.denote ρ V d ↔ Rq_reindexed_chart_d (e L) F π V d := readₛ rq_reindexed_chart_sat_l ZN.1 ..
  obtain ⟨D,K,kf,law⟩ := ZFC.collect_choice_l J CN φ ρ V_t (fun V v_t => by
    obtain ⟨U,_,uv⟩ := bij.2 V v_t
    obtain ⟨c,A',δ',r,uc,new⟩ := (graph U V).mp uv
    obtain ⟨d,X,B,δ,q,V',B',r',ud,code,h,_,_,_,_,_⟩ := lifted.row U c uc
    obtain ⟨eq,eb,eδ,er⟩ := h.unique_l new
    subst V' B' δ' r'
    obtain ⟨a,ac⟩ := rd_quad_exists_l kn X A' δ r
    exact ⟨a,(sat V a).mpr ⟨U,d,c,X,B,δ,q,A',r,uv,ud,uc,code,new,ac⟩⟩)
  have read {U c X A δ q : M.Domain} {V d : N.Domain}
      (uc : Rd_entry_d U c L) (code : Rd_quad_d c X A δ q) (uv : Rd_entry_d (e U) V π)
      (vd : Rd_entry_d V d K) :
      ∃ A' r, Rd_quad_d d (e X) A' (e δ) r ∧
        FilterZF.Maximal_d (ℳ := N) (e X) V ∧ Ed_complete_d (e κ) (e X) V ∧
        (∀ B, N.mem B V ↔ N.MemberSubset B (e X) ∧ ∃ C, M.mem C U ∧ N.MemberSubset (e C) B) ∧
        Rq_ordinal_quotient_d ZN (e X) (e θ) V A' (e δ) r ∧
        ∀ f a, Rd_entry_d f a q → Rd_entry_d (e f) (e a) r := by
    obtain ⟨u,a,b,Y,A₀,β,p,A',r,uv',ua,ub,oldcode,newcode,code'⟩ := (sat V d).mp (law V d vd)
    have eq := bij.1.2 u (e U) V uv' uv
    subst u
    obtain ⟨a',Y',A₁,β',p',V',A'',r',ua',oldcode',newcode',v,comp,basis,h,ag⟩ := lifted.row (e U) b ub
    have eq := ol.1.2 (e U) a' (e c) ua' ((edge U c L).mp uc)
    subst a'
    have eq := ol.1.2 (e U) a (e c) ua ((edge U c L).mp uc)
    subst a
    obtain ⟨rfl,rfl,rfl,rfl⟩ := (quad code).unique_l oldcode
    obtain ⟨rfl,rfl,rfl,rfl⟩ := (quad code).unique_l oldcode'
    obtain ⟨rfl,rfl,_,rfl⟩ := newcode.unique_l newcode'
    refine ⟨A',r,code',v,comp,fun B => (basis B).trans (and_congr_right fun _ => ?_),h,?_⟩
    · exact ⟨fun ⟨y,yu,yb⟩ => by
        obtain ⟨C,cu,rfl⟩ := (ef U y).mp yu
        exact ⟨C,cu,yb⟩,
      fun ⟨C,cu,cb⟩ => ⟨e C,(image_member_l e ei ef).mpr cu,cb⟩⟩
    · intro f a fa
      have hf := (fn0_function_l kp old.function).input_mem_of_pairMember uc
      obtain ⟨n,Y,G,γ,w,_,c',_,_,h₀⟩ := old.row U c uc
      obtain ⟨rfl,rfl,rfl,rfl⟩ := code.unique_l c'
      exact ag (e f) ((image_member_l e ei ef).mpr (h₀.function.input_mem_of_pairMember fa))
        (e a) ((image_member_l e ei ef).mpr (h₀.function.output_mem_of_pairMember fa)) ((edge f a q).mp fa)
  refine ⟨D,K,⟨fn0_of_function_l kn kf,fun V d vd => ?_⟩,bij,fun U c X A δ q V uc code uv => ?_⟩
  · obtain ⟨u,_,uv⟩ := bij.2 V (kf.input_mem_of_pairMember vd)
    obtain ⟨U,u_t,rfl⟩ := (ef U_t u).mp (bij.1.1.input_mem_of_pairMember uv)
    obtain ⟨c,_,uc⟩ := old.function.2.1 U u_t
    obtain ⟨n,X,A,δ,q,nw,code,xx,_,_⟩ := old.row U c uc
    obtain ⟨A',r,cd,v,_,_,h,_⟩ := read uc code uv vd
    exact ⟨e n,e X,A',e δ,r,(image_member_l e ei ef).mpr nw,cd,
      rq_words_image_l Z ZN e ei ef hw hw' nw xx,v,h⟩
  · obtain ⟨d,_,vd⟩ := kf.2.2 V (bij.1.1.output_mem_of_pairMember uv)
    obtain ⟨A',r,rest⟩ := read uc code uv vd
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
  obtain ⟨L',words'⟩ := ZF.fseq_space_exists_l J ZN hw' V_t
  have es := image_fseq_l Z ZN e ei ef hw hw' words
  obtain ⟨F,fb,law,_⟩ := ZF.fseq_recode_l J ZN hw' es words' bij
  obtain ⟨G,gb,inv⟩ := ZF.exists_inverseBijectionWithPairs ZN J fb
  have ei' := image_injection_l (hEN := ZN.1) (hPN := KP.exists_pair kn) e ei ef ii
  obtain ⟨i',fn,comp⟩ := ZF.exists_compositionFunction ZN J gb.1.1 ei'.1
  refine ⟨L',i',words',⟨fn,?_⟩,fun t' j => ?_⟩
  · intro p q j pj qj
    obtain ⟨_,u,pu,uj⟩ := (comp p j).mp pj
    obtain ⟨_,v,qv,vj⟩ := (comp q j).mp qj
    exact gb.1.2 p q u pu ((ei'.2 u v j uj vj).symm ▸ qv)
  · constructor
    · intro tj
      obtain ⟨_,u,tu,uj⟩ := (comp t' j).mp tj
      obtain ⟨t,k,tk,eq,ej⟩ := (image_entries_l e ef ii.1.1.1 u j).mp uj
      exact ⟨t,k,tk,ej,((law (e t) t').mp ((inv t' (e t)).mp (eq.symm ▸ tu))).2⟩
    · rintro ⟨t,k,tk,rfl,rec⟩
      have tl := ii.1.input_mem_of_pairMember tk
      have it := (image_entry_iff_l e ei ef (KP.exists_pair kp) ZN.1 t k i).mp tk
      have tg := (inv t' (e t)).mpr ((law (e t) t').mpr ⟨(image_member_l e ei ef).mpr tl,rec⟩)
      exact (comp t' (e k)).mpr ⟨gb.1.1.input_mem_of_pairMember tg,e t,tg,it⟩

end YesMetaZFC.SetTheory.LargeCardinal
