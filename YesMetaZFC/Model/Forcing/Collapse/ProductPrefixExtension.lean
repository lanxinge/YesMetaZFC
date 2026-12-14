import YesMetaZFC.Tactic.DSL.SetTheory.Predicate
import YesMetaZFC.Model.Forcing.Collapse.ProductGroundComparison
import YesMetaZFC.Model.Forcing.Order.GenericTreeGround
import YesMetaZFC.Model.Forcing.Ground.TreeShift

/-! # 在实际背景中延长原乘积的泛型前缀 -/
namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project SetTheory.InnerModel
universe u v
variable {M : Structure.{u}} {E : Structure.{v}} (z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP z)

private theoremₛ fp_cut_table_l {ω A n m C R D S}
    (small : Fp_prefix_d z ω A n C R) (big : Fp_prefix_d z ω A m D S) (nm : M.MemberSubset n m) :
    ∃ K, M.IsSetFunctionFromTo I K D C ∧ ∀ p q, Rd_entry_d p q K ↔ M.mem p D ∧ M.IsRestrictionOf I q p n := by
  obtainₛ K, f, law := ⟪p ∈ D ↦ q ∈ C | Formula.satisfies_isRestriction_iff(q, p, n)⟫ using I
  case total =>
    intro p hp
    obtain_dep ⟨q,cut,_⟩ := ((big.conditions p).mp hp).restrict_l z nm
    exact ⟨q,cut⟩
  case unique => exact fun p _ q r hq hr => hq.eq z.1 hr
  case bound =>
    intro p q hp hq
    obtain_dep ⟨r,cut,fr⟩ := ((big.conditions p).mp hp).restrict_l z nm
    exact (cut.eq z.1 hq) ▸ (small.conditions r).mpr fr
  exact ⟨K,f,law⟩

private theoremₛ fp_cut_dense_l {ω A n m C R D S K}
    (small big nm)
    (cuts : ∀ p q, Rd_entry_d p q K ↔ M.mem p D ∧ M.IsRestrictionOf I q p n)
    {H} (g : Generic_d M C R C H) {p c Y}
    (pc : Rd_entry_d p c K) (gc : H c) (dy : Dense_set_d M D S D Y) :
    ∃ q a, Entry_d M q p S ∧ M.mem q Y ∧ Rd_entry_d q a K ∧ H a := by
  obtainₛ J, j := ⟪a ∈ C | ∃ q ∈ Y, entry_sat_l(q, p, S) ∧ rd_entry0_sat_l(q, a, K)⟫
  obtain_dep ⟨a,ga,aj⟩ := g.meets c gc J (by
    intro b hb
    have fp := (big.conditions p).mp ((cuts p c).mp pc).1
    obtain_dep ⟨r,fr,cut,_,entries⟩ := fp.splice_l z ((small.conditions b).mp hb.1) nm
    have rp := fp_splice_lower_l z ((cuts p c).mp pc).2 ((small.order b c).mp hb.2.2).2.2 entries
    have rD := (big.conditions r).mpr fr
    obtain_dep ⟨q,qr,qy⟩ := dy.2 r rD (fun eq => KP.mem_irrefl_d (ZF.modelsKP z) D (eq ▸ rD))
    obtain_dep ⟨a,ca,fa⟩ := ((big.conditions q).mp qr.1).restrict_l z nm
    have aC := (small.conditions a).mpr fa
    have ab : Fp_le_d I a b := by
      intro i x ix
      obtain_dep ⟨s,is,xs⟩ := ((big.order q r).mp qr.2.2).2.2 i x ((cut.2 i x).mp ix).2
      exact ⟨s,(ca.2 i s).mpr ⟨(((small.conditions b).mp hb.1).domain i).mpr ⟨x,ix⟩,is⟩,xs⟩
    have qp := (big.order q p).mpr ⟨qr.1,((cuts p c).mp pc).1,
      (((big.order q r).mp qr.2.2).2.2).trans_l I rp⟩
    exact ⟨a,⟨aC,fun eq => KP.mem_irrefl_d (ZF.modelsKP z) C (eq ▸ aC),(small.order a b).mpr ⟨aC,hb.1,ab⟩⟩,
      (j a).mpr ⟨aC,⟨q,qy,qp,(cuts q a).mpr ⟨qr.1,ca⟩⟩⟩⟩)
  obtain_dep ⟨q,qy,qp,qa⟩ := ((j a).mp aj).2
  exact_pack ⟨q,a,qp,qy,qa,ga⟩

section
variable {M : YesMetaZFC.SetTheory.Structure}

private set_predicate fp_cut_hit_native_d / fp_cut_hit_m (K H p) in M satisfies fp_cut_hit_shape_l :=
  ⟪∃ a ∈ H, rd_entry0_sat_l(p, a, K)⟫

end

/-- 可数的旧稠密族允许在实际背景中沿原滤子的限制图延长前缀，并命中指定初始条件。 -/
theoremₛ Fp_prefix_d.extend_in_l {ω A n m C R B S Y}
    (small) (big : Fp_prefix_d z ω A m B S) (nm)
    (family : ∀ D, M.mem D Y ↔ Dense_set_d M B S B D)
    (ZE : E.Models ZF) (e : M.Domain → E.Domain) (ei : Function.Injective e)
    (ef : ∀ a y, E.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    (hw : E.IsOmega (e ω)) (dc : Dc_d (kp_pair_l (ZF.modelsKP ZE)) (e ω))
    (count : E.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP ZE)) (e Y) (e ω))
    {H} (hH : E.MemberSubset H (e C))
    (gen : Generic_d M C R C (fun p => E.mem (e p) H)) {p c}
    (pB : M.mem p B) (cut : M.IsRestrictionOf I c p n) (hc : E.mem (e c) H) :
    ∃ K, E.mem (e p) K ∧ Gset_d (e B) (e S) (e B) (e Y) K ∧
      ∀ a, M.mem a C → (E.mem (e a) H ↔ ∃ q, E.mem (e q) K ∧ Fp_le_d I q a) := by
  let J := kp_pair_l (ZF.modelsKP ZE)
  have em {a b : M.Domain} : E.mem (e a) (e b) ↔ M.mem a b := image_member_l e ei ef
  have ee := image_entry_iff_l e ei ef (KP.exists_pair (ZF.modelsKP z)) ZE.1
  obtain_dep ⟨L,_,cuts⟩ := fp_cut_table_l z small big nm
  obtainₛ U, inU := ⟪x ∈ (e B) | ∃ a ∈ H, rd_entry0_sat_l(x, a, ⌜e L⌝ₛ)⟫
  have pU := (inU (e p)).mpr ⟨em.mpr pB,e c,hc,(ee p c L).mp ((cuts p c).mpr ⟨pB,cut⟩)⟩
  have nonempty : M.mem B Y := (family B).mpr
    ⟨fun p hp => ⟨hp,fun eq => KP.mem_irrefl_d (ZF.modelsKP z) B (eq ▸ hp)⟩,
      fun p hp np => ⟨p,below_refl_l (big.order_l z) hp np,hp⟩⟩
  obtain_dep ⟨i,fi⟩ := count
  obtain_dep ⟨g,fg,back⟩ := ZF.injection_retract_l J ZE fi (fun _ h => h) (em.mpr nonempty)
  have onto : E.IsSetSurjectiveOnto J g (e ω) (e Y) := by
    intro x hx
    obtain_dep ⟨n,hn,xn⟩ := fi.1.2.2 x hx
    exact ⟨n,hn,back x n xn⟩
  let σ : Env E 1 := ⟨fun _ => e S,fun _ => e S⟩
  let χ : UnarySchema 3 := { code := closedₛ .conj (rd_entry0_m .newest (.bound 2) (.bound 3)) (.mem .newest (.bound 1)) }
  have sat x D y : χ.denote ((σ.push x).push D) y ↔ Entry_d E y x (e S) ∧ E.mem y D := by
    simp only [χ,schema_eval,Formula.satisfies_conj_iff,Formula.satisfies_mem_iff,rd_entry0_sat_l ZE.1]
    rfl
  obtain_dep ⟨f,hf,zero,step⟩ := dc.parameter_l J ZE hw χ σ fg pU (by
    intro x D hx hD
    obtain_dep ⟨xp,a,ha,xa⟩ := (inU x).mp hx
    obtain ⟨p,pB,rfl⟩ := (ef B x).mp xp
    obtain ⟨a₀,_,rfl⟩ := (ef C a).mp (hH a ha)
    obtain ⟨D',dy,rfl⟩ := (ef Y D).mp hD
    obtain_dep ⟨q,b,qp,qy,qb,hb⟩ := fp_cut_dense_l z small big nm cuts gen ((ee p a₀ L).mpr xa)
      ha ((family D').mp dy)
    exact ⟨e q,(inU _).mpr ⟨em.mpr ((cuts _ _).mp qb).1,e b,hb,(ee q b L).mp qb⟩,
      (sat _ _ _).mpr ⟨(ee q p S).mp qp,em.mpr qy⟩⟩)
  have ff : E.IsSetFunctionFromTo J f (e ω) (e B) := ⟨hf.1,hf.2.1,fun i hi =>
    (hf.2.2 i hi).imp fun x hx => ⟨((inU x).mp hx.1).1,hx.2⟩⟩
  let O := image_cond_order_l (ZF.modelsKP z) ZE.1 e ei ef (big.order_l z)
  obtain_dep ⟨K,mem,gK,_⟩ := sequence_filter_l ZE O hw (D := e Y) ff (by
    intro i j x y succ ix jy
    obtain_dep ⟨D,_,iD⟩ := fg.2.2 i (ff.input_mem_of_pairMember ix)
    exact ((sat _ _ _).mp (step i j x y succ ix jy D iD)).1) (by
    intro D hD
    obtain_dep ⟨i,hi,iD⟩ := onto D hD
    obtain_dep ⟨j,succ,hj⟩ := hw.1.2 i hi
    obtain_dep ⟨x,_,ix⟩ := ff.2.2 i hi
    obtain_dep ⟨y,_,jy⟩ := ff.2.2 j hj
    exact ⟨j,y,jy,((sat _ _ _).mp (step i j x y succ ix jy D iD)).2⟩)
  obtain_dep ⟨o,empty,ho⟩ := hw.1.1
  have pK := (mem (e p)).mpr ⟨em.mpr pB,o,e p,zero o empty,O.refl _ (em.mpr pB)⟩
  have g := gK.ground_global_l z ZE.1 e ei ef (big.order_l z) (fun D hD => (family D).mpr hD)
  have projected := small.project_generic_l z big nm g
  have sub a (ha : Fp_project_d I C (fun q => E.mem (e q) K) a) : E.mem (e a) H := by
    obtain_dep ⟨aC,q,hq,qa⟩ := ha
    obtain_dep ⟨_,_,r,tr,rq⟩ := (mem _).mp hq
    obtain_dep ⟨rB,b,hb,rb⟩ := (inU _).mp (hf.output_mem_of_pairMember tr)
    obtain ⟨d,dB,rfl⟩ := (ef B r).mp rB
    obtain ⟨b',_,rfl⟩ := (ef C b).mp (hH b hb)
    have da := (((big.order d q).mp ((ee _ _ _).mpr rq)).2.2).trans_l I qa
    have cap := ((cuts d b').mp ((ee _ _ _).mpr rb)).2
    have ba : Fp_le_d I b' a := by
      intro i x ix
      obtain_dep ⟨y,iy,xy⟩ := da i x ix
      exact ⟨y,(cap.2 i y).mpr ⟨(((small.conditions a).mp aC).domain i).mpr ⟨x,ix⟩,iy⟩,xy⟩
    exact gen.upward b' a hb aC ((small.order b' a).mpr ⟨(gen.proper b' hb).1,aC,ba⟩)
  refine ⟨K,pK,gK,fun a aC => ⟨?_,fun h => sub a ⟨aC,h⟩⟩⟩
  intro ha
  -- 两个原前缀泛型若一方包含在另一方，则由相容性稠密集推出相等。
  obtain_dep ⟨b,hb⟩ := projected.inhabited
  obtain_dep ⟨D,glob,read⟩ := dense_globalize_l z (small.order_l z) aC
    (D := C) (fun q hq => ⟨q,below_refl_l (small.order_l z) hq.1 hq.2.1,hq.1⟩)
  obtain_dep ⟨q,hq,qD⟩ := projected.meets b hb D (fun r hr => glob.2 r hr.1 hr.2.1)
  rcases ((read q).mp qD).2.2 with no | ⟨qa,_⟩
  · obtain_dep ⟨r,hr,rq,ra⟩ := gen.directed q a (sub q hq) ha
    exact (no ⟨r,⟨(gen.proper r hr).1,(gen.proper r hr).2,rq⟩,ra⟩).elim
  · exact (projected.upward q a hq aC qa).2

end YesMetaZFC.Model.Forcing.Internal


