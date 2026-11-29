import YesMetaZFC.SetTheory.LargeCardinal.Demand.MeasureForcingIndex

/-! # 每个原有限候选与其实际提升逐点等价 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal Descriptive Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {N : Structure.{v}} (Z : M.Models ZF) (ZN : N.Models ZF)
variable (e : M.Domain → N.Domain) (ei : Function.Injective e)
variable (ef : ∀ a x, N.mem x (e a) ↔ ∃ d, M.mem d a ∧ e d = x)
local notation "I" => kp_pair_l (ZF.modelsKP Z)
local notation "J" => kp_pair_l (ZF.modelsKP ZN)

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
    obtain ⟨a,ae⟩ := u.2.1 E ev
    have eq := (fn0_function_l kp ((xx a).mp (u.1.1 E ev a ae))).2.1.eq Z.1
      (fn0_function_l kp ((yy a).mp ((sec a).mp ae).1)).2.1
    subst l
    have eq := Z.1.eq_of_same_members Y X fun a => (yy a).trans (xx a).symm
    subst Y
    exact ⟨e E,U',e X,e r,nU',(rq_basis_image_mem_l e ei ef u.1 base).mp ev,
      rq_words_image_l Z ZN e ei ef hw hw' nw xx,(rq_fn_image_l Z ZN e ei ef n ω r).mp fr,
      (image_subset_iff_l e ei ef).mpr rs,
      rq_tag_section_image_l Z ZN e ei ef (fn0_function_l kp fr).1.1 xx sec⟩
  · rintro ⟨E,V,Y,r,nV,ev,yy,fr,rs,sec⟩
    have eq := tf'.2 (e n) V U' nV nU'
    subst V
    have xx' := rq_words_image_l Z ZN e ei ef hw hw' lw xx
    obtain ⟨a,ae⟩ := v.2.1 E ev
    have eq := (fn0_function_l kn ((xx' a).mp (v.1.1 E ev a ae))).2.1.eq ZN.1
      (fn0_function_l kn ((yy a).mp ((sec a).mp ae).1)).2.1
    have eq₀ := ei eq
    subst l
    have eq := ZN.1.eq_of_same_members Y (e X) fun a => (yy a).trans (xx' a).symm
    subst Y
    obtain ⟨m,r₀,_,rf,mn,er⟩ := image_finite_function_pull_l Z ZN e ei ef hw hw'
      ((image_member_l e ei ef).mpr nw) (fn0_function_l kn fr)
    have eq := ei mn
    subst m
    subst r
    obtain ⟨E₀,eU,sec₀⟩ := (rq_concentrates_image_l Z ZN e ei ef rf.1.1 xx u.1 base).mpr ⟨E,ev,sec⟩
    exact ⟨E₀,U,X,r₀,nU,eU,xx,fn0_of_function_l kp rf,(image_subset_iff_l e ei ef).mp rs,sec₀⟩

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
    obtain ⟨u,nu,uv⟩ := (recode.2 n V).mp nv
    obtain ⟨i,U,iu,rfl,rfl⟩ := (image_entries_l e ef tf.1.1 n u).mp nu
    exact ⟨i,U,iu,rfl,uv⟩
  have nw {n U} (nU : Rd_entry_d n U t) := hw.transitive kp ℓ lw n (ft.bound_l nU).1
  have conc {n U : M.Domain} {V : N.Domain} (nU : Rd_entry_d n U t) (uv : Rd_entry_d (e U) V π) :
      (∃ E, Td_section_test_d ω P Q T s t n E) ↔
        ∃ E, Td_section_test_d (e ω) (e P) (e Q) (e T) (e s) t' (e n) E := by
    obtain ⟨c,_,uc⟩ := old.function.2.1 U (ft.bound_l nU).2
    obtain ⟨i,X,A,δ,q,iw,code,xx,u,h⟩ := old.row U c uc
    obtain ⟨d,A',r,vd,cd,v,comp,base,h',_⟩ := lifted.read U c X A δ q V uc code uv
    exact rq_sections_image_l Z ZN e ei ef hw hw' (nw nU) iw xx u v base tf.1 tf'.1 nU (to nU uv)
  have back (sections : ∀ n U, Rd_entry_d n U t → ∃ E, Td_section_test_d ω P Q T s t n E)
      {n m U V : M.Domain} {U' V' : N.Domain}
      (nU : Rd_entry_d n U t) (mV : Rd_entry_d m V t)
      (uv : Rd_entry_d (e U) U' π) (vv : Rd_entry_d (e V) V' π) (nm : M.MemberSubset n m) :
      Rq_project_at_d P n m U V ↔ Rq_project_at_d (e P) (e n) (e m) U' V' := by
    obtain ⟨c,X,A,δ,q,uc,code,xx,u,h⟩ := old.at_section_l Z (ft.bound_l nU).2 (sections n U nU) nU tf.1.2
    obtain ⟨d,Y,B,γ,r,vd,code',yy,v,h'⟩ := old.at_section_l Z (ft.bound_l mV).2 (sections m V mV) mV tf.1.2
    obtain ⟨c',A',q',uc',cc,u',_,ub,_,_⟩ := lifted.read U c X A δ q U' uc code uv
    obtain ⟨d',B',r',vd',dd,v',_,vb,_,_⟩ := lifted.read V d Y B γ r V' vd code' vv
    exact rq_project_image_l Z ZN e ei ef hw hw' (nw nU) (nw mV) nm xx yy u.1 v.1 u' v' ub vb
  have letter {n U : M.Domain} (nU : Rd_entry_d n U t) :=
    lifted.map.1.1.2.2 (e U) ((image_member_l e ei ef).mpr (ft.bound_l nU).2)
  constructor
  · intro c
    refine ⟨fun n V nv => ?_,fun n m U V nu mv nm => ?_⟩
    · obtain ⟨i,W,iw,rfl,wv⟩ := pull nv
      exact (conc iw wv).mp (c.1 i W iw)
    · obtain ⟨i,W,iw,rfl,wu⟩ := pull nu
      obtain ⟨j,Y,jy,rfl,yv⟩ := pull mv
      have ij := (image_subset_iff_l e ei ef).mp nm
      exact (back c.1 iw jy wu yv ij).mp (c.2 i j W Y iw jy ij)
  · intro c
    have first n U (nU : Rd_entry_d n U t) : ∃ E, Td_section_test_d ω P Q T s t n E := by
      obtain ⟨V,_,uv⟩ := letter nU
      exact (conc nU uv).mpr (c.1 (e n) V (to nU uv))
    refine ⟨first,fun n m U V nU mV nm => ?_⟩
    obtain ⟨U',_,uv⟩ := letter nU
    obtain ⟨V',_,vv⟩ := letter mV
    exact (back first nU mV uv vv nm).mpr (c.2 (e n) (e m) U' V' (to nU uv) (to mV vv)
      ((image_subset_iff_l e ei ef).mpr nm))

end YesMetaZFC.SetTheory.LargeCardinal
