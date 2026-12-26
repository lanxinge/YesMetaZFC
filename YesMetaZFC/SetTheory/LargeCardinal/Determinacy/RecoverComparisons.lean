import YesMetaZFC.SetTheory.LargeCardinal.Determinacy.StableComparisons
import YesMetaZFC.SetTheory.LargeCardinal.Determinacy.ComparisonJoin
import YesMetaZFC.SetTheory.LargeCardinal.Determinacy.ScaleObstruction
open scoped YesMetaZFC.Tactic.Slim

/-! # 在包含全部实数的相对模型中解出两张半尺度表 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive
open YesMetaZFC.Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

theoremₛ Mq_table_d.recover_l {ω B P R K} (out : Baire_d I ω B) (table : Mq_table_d CM ω B R K)
    (tr : M.TransitiveSet P) (hr : La_d P R) :
    let D := la_model_l P (ZF.models_kpi_l Z)
    ∀ (w b : D.Domain), w.val = ω → b.val = B →
      Baire_d (kp_pair_l (ZF.modelsKP (la_model_zf_l P Z tr))) w b → La_d P K := by
  let k := ZF.models_kpi_l Z
  let D := la_model_l P k
  let z := la_model_zf_l P Z tr
  let kd := ZF.modelsKP z
  let J := kp_pair_l kd
  let e : D.Domain → M.Domain := Subtype.val
  have ei : Function.Injective e := fun _ _ eq => Subtype.ext eq
  have ef := la_full_l P k tr
  dsimp only
  intro w b ew eb base
  subst ω B
  obtain ⟨H,H',slots,read⟩ := table.read
  have inB {a} (f : M.IsSetFunctionFromTo I a w.val w.val) : M.mem a b.val := by
    exact (out.2 a).mpr f
  obtain ⟨l,lb,rfl⟩ := (ef b H).mp (inB slots.left.1)
  obtain ⟨r,rb,rfl⟩ := (ef b H').mp (inB slots.right.1)
  let u : D.Domain := ⟨R,hr⟩
  obtainₛ C, prod := ⟪w × b⟫ using J
  obtainₛ T,rel,rule := ⟪p, q ∈ C | ∃ n ∈ w, ∃ x ∈ b, ∃ y ∈ b, ∃ t ∈ u,
    KPair_d(p,n,x) ∧ KPair_d(q,n,y) ∧ Mq_code_d(w,l,r,t,n,x,y)⟫ using J
  have im : M.IsSetRelation I T.val := by
    intro v hv
    obtain ⟨v',vt,rfl⟩ := (ef T _).mp hv
    obtain ⟨p,q,pair⟩ := rel.1 v' vt
    exact ⟨e p,e q,image_kpair_l e ef pair⟩
  have eq : T.val = K := by
    apply im.eq_of_pairMember_iff Z.1 table.relation
    intro p q
    apply Iff.trans _ (read p q).symm
    constructor
    · intro pq
      obtain ⟨p',q',pq',rfl,rfl⟩ := (image_entries_l e ef rel.1 _ _).mp pq
      obtain ⟨_,_,n,nw,x,xb,y,yb,t,tu,px,qy,code⟩ := (rule _ _).mp pq'
      exact ⟨n.val,x.val,y.val,t.val,nw,xb,yb,image_kpair_l e ef px,image_kpair_l e ef qy,tu,
        mq_code_image_l z Z e ei ef code⟩
    · rintro ⟨n,x,y,t,nw,xb,yb,px,qy,tu,code⟩
      obtain ⟨n',hn,rfl⟩ := (ef w _).mp nw
      obtain ⟨x',hx,rfl⟩ := (ef b _).mp xb
      obtain ⟨y',hy,rfl⟩ := (ef b _).mp yb
      obtain ⟨t',ht,rfl⟩ := (ef u _).mp tu
      have tb := ((base.2 _).mp (show D.mem t' b from table.subset _ tu))
      obtain ⟨x₀,y₀,h,ex,ey⟩ := mq_code_pull_l z Z e ei ef base.1
        (fn0_of_function_l kd ((base.2 _).mp lb)) (fn0_of_function_l kd ((base.2 _).mp rb))
        (fn0_of_function_l kd tb) (n := n') code
      have xx : x₀ = x' := ei ex
      have yy : y₀ = y' := ei ey
      subst x₀ y₀
      obtain ⟨p',np⟩ := J.total n' x'
      obtain ⟨q',nq⟩ := J.total n' y'
      have pe := kpair_unique_l M Z.1 px (image_kpair_l e ef np)
      have qe := kpair_unique_l M Z.1 qy (image_kpair_l e ef nq)
      subst p q
      exact (image_entries_l e ef rel.1 _ _).mpr ⟨p',q',(rule _ _).mpr
        ⟨(prod _).mpr ⟨_,hn,_,hx,np⟩,(prod _).mpr ⟨_,hn,_,hy,nq⟩,n',hn,x',hx,y',hy,t',ht,np,nq,h⟩,rfl,rfl⟩
  exact eq ▸ T.property

/-- 在满足同一逐坐标判据的单个上方参数中，同时保存原谓词和正负比较表。 -/
theoremₛ Tc_low_d.upper_l (s : Nat → M.Domain) (onto : Function.Surjective s)
    {ω η m B A X} (seq : Wd_sequence_d I ω η) (bound : M.IsSetFunctionFromTo I η ω m)
    (meas : Measurable_d I m) (base : Baire_d I ω B) (test : Tc_each_d I ω η B A)
    (low : Tc_low_d I ω η m B X) :
    ∃ F P Q Q', Tc_each_d I ω η B F ∧ Lar_tc_d F B P ∧ La_d P A ∧ La_d P Q ∧ La_d P Q' ∧
      Ss_scale_d I true ω B X Q ∧ Ss_scale_d I false ω B X Q' := by
  obtain ⟨R,S,Q,Q',r,t,tr,ts,sp,sn⟩ := low.coded_scales_l CM s onto seq bound meas base
  obtain ⟨H,h,join⟩ := tc_join_l CM s onto base r t
  obtain ⟨F,f,both⟩ := tc_join_l CM s onto base test h
  obtain ⟨P,seed⟩ := lar_tc_exists_l Z F B
  obtain ⟨w,u,b,_,ew,eu,eb,_,native,_⟩ := lar_native_l Z (show Lar_seed_d Z ω F B P from ⟨base,seed⟩)
  have hb : La_d P B := eb ▸ b.property
  have hf : La_d P F := eu ▸ u.property
  have ha := both.recover_l CM base seed.1 hb hf
  have hh := (both.symm_l CM).recover_l CM base seed.1 hb hf
  have hr := join.recover_l CM base seed.1 hb hh
  have hs := (join.symm_l CM).recover_l CM base seed.1 hb hh
  exact ⟨F,P,Q,Q',f,seed,ha,tr.recover_l CM base seed.1 hr w b ew eb native.1,
    ts.recover_l CM base seed.1 hs w b ew eb native.1,sp,sn⟩

/-- 半尺度反例与上方参数给出的两张实际比较表矛盾。 -/
theoremₛ wd_tc_plus_countable_l (s : Nat → M.Domain) (onto : Function.Surjective s)
    {ω η m B A} (seq : Wd_sequence_d I ω η) (bound : M.IsSetFunctionFromTo I η ω m)
    (meas : Measurable_d I m) (base : Baire_d I ω B) (test : Tc_each_d I ω η B A) :
    (lar_model_l Z A).SatisfiesSentence Axioms.ad_plus := by
  apply Classical.byContradiction
  intro failure
  have reg := test.regular_countable_l CM s onto seq base
  obtain ⟨X,low,no⟩ := nm_scale_obstruction_l CM seq bound meas reg failure
  obtain ⟨F,P,Q,Q',f,seed,ha,hq,hq',sp,sn⟩ := low.upper_l CM s onto seq bound meas reg.baire test
  exact no F P f seed ha Q Q' hq hq' sp sn

end YesMetaZFC.SetTheory.LargeCardinal
