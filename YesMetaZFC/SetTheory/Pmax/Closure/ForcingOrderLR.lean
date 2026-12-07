import YesMetaZFC.SetTheory.Pmax.Closure.ForcingOrder
import YesMetaZFC.SetTheory.Pmax.Condition.ConditionAbsolute
import YesMetaZFC.SetTheory.Pmax.Condition.OrderAbsolute

/-! # L(ℝ) 的实际 Pmax 偏序 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal Descriptive Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {N : Structure.{v}} (W : N.Models ZF) (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "K" => ZF.modelsKP Z
local_alias "L" => ZF.modelsKP W
local_alias "I" => kp_pair_l K
local_alias "J" => kp_pair_l L
variable (e : N.Domain → M.Domain) (ei : Function.Injective e)
variable (ef : ∀ x y, M.mem y (e x) ↔ ∃ a, N.mem a x ∧ e a = y)
include ei ef

/-- 共同 HC 给出全部实际条件。两侧的条件集和原加强关系图逐成员相等。 -/
theorem co_pmax_poset_image_l {ω Ω z : N.Domain} {B' R' : M.Domain}
    (wf : WellFounded M.mem) (hw : N.IsOmega ω) (hw' : M.IsOmega (e ω))
    (hΩ : N.IsHartogsNumber J Ω ω) (hΩ' : M.IsHartogsNumber I (e Ω) (e ω))
    (cover : ∀ x, Hmem_d I (e Ω) x → ∃ a, e a = x) (zero : ∀ a, ¬ N.mem a z)
    (P : Co_pmax_poset_d Z (e ω) (e Ω) (e z) B' R') :
    ∃ B R : N.Domain, e B = B' ∧ e R = R' ∧ Co_pmax_poset_d W ω Ω z B R := by
  have wfn : WellFounded N.mem := Subrelation.wf (fun h => (image_member_l e ei ef).mpr h) (InvImage.wf e wf)
  obtain_dep ⟨B,R,carrier,rel,edges⟩ := co_pmax_relation_l W wfn hw hΩ (z := z)
  have qualify (p : N.Domain) := co_condition_absolute_l W e ei ef CM (p := p) wf hw hw' hΩ' cover zero
  obtain ⟨f,idω⟩ := ZF.exists_identityBijection Z I (e ω)
  have wΩ := (hΩ'.2 (e ω) (hw'.isOrdinal K)).mpr ⟨f,idω.1⟩
  have reg := ZFC.hartogs_regular_l I CM hw' ⟨ZF.omega_cardinal_l I Z hw',f,idω.1⟩ hΩ'
  obtain_dep ⟨HC,hc⟩ := ZF.h_exists_l I Z reg.isCardinal
  have eqB : e B = B' := Z.1.eq_of_same_members _ _ fun p => by
    rw [ef B p]
    constructor
    · rintro ⟨q,qB,rfl⟩
      exact (P.carrier _).mpr ((qualify q).mp ((carrier q).mp qB))
    · intro hp
      obtain_dep ⟨q,eq⟩ := cover p ((hc p).mp ((P.carrier p).mp hp |>.elim
        (co_condition_hc_l Z hw' reg.isLimitOrdinal wΩ hc)))
      exact ⟨q,(carrier q).mpr ((qualify q).mpr ((P.carrier _).mp (eq.symm ▸ hp))),eq⟩
  have matchEdge p q (pB : N.mem p B) (qB : N.mem q B) :
      Rd_entry_d q p R ↔ Rd_entry_d (e q) (e p) R' := by
    obtain ⟨A⟩ := (carrier p).mp pB
    obtain ⟨D⟩ := (carrier q).mp qB
    obtain ⟨A'⟩ := (qualify p).mp ⟨A⟩
    obtain ⟨D'⟩ := (qualify q).mp ⟨D⟩
    exact (edges p q A D).trans ((or_congr ei.eq_iff.symm
      (co_strength_absolute_l W CM e ei ef wf hw hw' zero A D A' D')).trans (P.edges _ _ A' D').symm)
  have entry := image_entry_iff_l e ei ef (KP.exists_pair L) Z.1
  have eqR : e R = R' := Z.1.eq_of_same_members _ _ fun s => by
    constructor
    · intro hs
      obtain ⟨t,ht,rfl⟩ := (ef R s).mp hs
      obtain_dep ⟨q,p,qp⟩ := rel.1 t ht
      obtain_dep ⟨qB,pB⟩ := rel.2 q p ⟨t,qp,ht⟩
      obtain_dep ⟨r,qr,hr⟩ := (matchEdge p q pB qB).mp ⟨t,qp,ht⟩
      exact (kpair_unique_l M Z.1 qr (image_kpair_l e ef qp)) ▸ hr
    · intro hs
      obtain_dep ⟨q,p,qp⟩ := P.relation.1 s hs
      obtain_dep ⟨qB,pB⟩ := P.relation.2 q p ⟨s,qp,hs⟩
      obtain ⟨a,aB,rfl⟩ := (ef B q).mp (eqB.symm ▸ qB)
      obtain ⟨b,bB,rfl⟩ := (ef B p).mp (eqB.symm ▸ pB)
      obtain_dep ⟨r,ab,hr⟩ := (matchEdge b a bB aB).mpr ⟨s,qp,hs⟩
      exact (ef R s).mpr ⟨r,hr,kpair_unique_l M Z.1 (image_kpair_l e ef ab) qp⟩
  have order' : Cond_order_d M (e B) (e R) (e B) := by
    rw [eqB,eqR]
    exact P.order
  have mem {p : N.Domain} := image_member_l e ei ef (a := p) (b := B)
  refine_pack ⟨B,R,eqB,eqR,carrier,rel,edges,⟨?_,?_,?_⟩⟩
  · exact fun a h => (entry a a R).mpr (order'.refl (e a) (mem.mpr h))
  · intro a b c ha hb hc ab bc
    exact (entry a c R).mpr
      (order'.trans (e a) (e b) (e c) (mem.mpr ha) (mem.mpr hb) (mem.mpr hc)
        ((entry a b R).mp ab) ((entry b c R).mp bc))
  · exact fun a h az => ei (order'.zero (e a) (mem.mpr h) ((entry a B R).mp az))

include W CM in
/-- 内层的下降链送入外层，所得下界从同一个偏序载体逐点回收。 -/
private theorem co_closed_reflect_l {ω B R : N.Domain}
    (h : Closed_d I (e B) (e R) (e B) (e ω)) : Closed_d J B R B ω := by
  intro f hf
  have entry := image_entry_iff_l e ei ef (KP.exists_pair L) Z.1
  have pull {x y : M.Domain} (xy : Rd_entry_d x y (e f)) :
      ∃ a b, Rd_entry_d a b f ∧ e a = x ∧ e b = y :=
    (image_entries_l e ef hf.1.1.1 x y).mp xy
  have chain : Chain_d I (e B) (e R) (e B) (e ω) (e f) := by
    refine ⟨image_function_l (hEM := W.1) (hPM := KP.exists_pair L) (hEN := Z.1) (hPN := KP.exists_pair K)
      e ei ef hf.1,?_,?_⟩
    · intro i p ip eq
      obtain_dep ⟨a,b,ab,_,eb⟩ := pull ip
      exact hf.2.1 a b ab (ei (eb.trans eq))
    · intro i j p q suc ip jq
      obtain_dep ⟨i₀,p₀,ip₀,rfl,rfl⟩ := pull ip
      obtain_dep ⟨j₀,q₀,jq₀,rfl,rfl⟩ := pull jq
      let ρ : Env N 2 := ⟨fun t => [j₀,i₀].get t,fun _ => i₀⟩
      have s : N.SuccessorOf j₀ i₀ := (KP.succ0_sat_l W.1 ρ (.bound 0) (.bound 1)).mp
        ((delta0_image_l e ei ef (KP.succ0_delta_l ..) ρ).mpr
          ((KP.succ0_sat_l Z.1 (image_env_l e ρ) (.bound 0) (.bound 1)).mpr suc))
      exact (entry q₀ p₀ R).mp (hf.2.2 i₀ j₀ p₀ q₀ s ip₀ jq₀)
  obtain_dep ⟨q,qB,nq,lower⟩ := h (e f) chain
  obtain ⟨a,aB,rfl⟩ := (ef B q).mp qB
  exact ⟨a,aB,fun eq => nq (congrArg e eq),fun i p ip =>
    (entry a p R).mpr (lower (e i) (e p) ((entry i p f).mp ip))⟩

include W CM in
/-- 共同偏序上，内层的原稠密开族在外层仍逐行稠密且向下闭合。 -/
private theorem co_distributive_reflect_l {ω B R : N.Domain}
    (h : Distributive_d (M := M) (e B) (e R) (e B) (e ω)) :
    Distributive_d (M := N) B R B ω := by
  intro F p dense lower pB np
  have entry := image_entry_iff_l e ei ef (KP.exists_pair L) Z.1
  have mem {a b : N.Domain} : M.mem (e a) (e b) ↔ N.mem a b := image_member_l e ei ef
  have below a b : Below_d M (e B) (e R) (e B) (e a) (e b) ↔ Below_d N B R B a b :=
    and_congr mem (and_congr (not_congr ei.eq_iff) (entry a b R).symm)
  have dn : ∀ i, M.mem i (e ω) →
      Dense_d M (e B) (e R) (e B) (fun q => Rd_entry_d i q (e F)) (e p) := by
    intro i iw q qp
    obtain ⟨j,jw,rfl⟩ := (ef ω i).mp iw
    obtain ⟨a,_,rfl⟩ := (ef B q).mp qp.1
    obtain_dep ⟨b,ba,jb⟩ := dense j jw a ((below a p).mp qp)
    exact ⟨e b,(below b a).mpr ba,(entry j b F).mp jb⟩
  have ln : ∀ i, M.mem i (e ω) →
      Lower_d M (e B) (e R) (e B) (fun q => Rd_entry_d i q (e F)) := by
    intro i iw s q sB qs is
    obtain ⟨j,jw,rfl⟩ := (ef ω i).mp iw
    obtain ⟨a,aB,rfl⟩ := (ef B s).mp sB
    obtain ⟨b,_,rfl⟩ := (ef B q).mp qs.1
    exact (entry j b F).mp (lower j jw a b aB ((below b a).mp qs) ((entry j a F).mpr is))
  obtain_dep ⟨q,qp,all⟩ := h (e F) dn ln (mem.mpr pB) (fun eq => np (ei eq))
  obtain ⟨a,_,rfl⟩ := (ef B q).mp qp.1
  exact ⟨a,(below a p).mp qp,fun i iw => (entry i a F).mpr (all (e i) (mem.mpr iw))⟩

omit ei ef in
section
local_alias "LR" => InnerModel.Relative.lr_model_l Z
local_alias "LZ" => InnerModel.Relative.lr_model_zf_l Z
local_alias "LI" => kp_pair_l (ZF.modelsKP LZ)

/-- 由共同实数层识别 L(ℝ) 的实际 Pmax，载体和加强图的字面值就是母背景的原对象。 -/
theorem co_pmax_lr_l {ω Ω z : M.Domain} (wf : WellFounded M.mem)
    (hw : M.IsOmega ω) (zero : ∀ x, ¬ M.mem x z) (hΩ : M.IsHartogsNumber I Ω ω) :
    ∃ w k z₀ B R : (LR).Domain, w.val = ω ∧ k.val = Ω ∧ z₀.val = z ∧ (LR).IsOmega w ∧
      (LR).IsHartogsNumber LI k w ∧ Co_pmax_poset_d LZ w k z₀ B R ∧
      Co_pmax_poset_d Z ω Ω z B.val R.val := by
  let j : (LR).Domain → M.Domain := Subtype.val
  have ji : Function.Injective j := fun _ _ h => Subtype.ext h
  have full := lr_inclusion_full_l Z
  obtain_dep ⟨w,k,ew,ek,ow,ok,hc⟩ := lr_hc_agreement_l Z hw hΩ
  obtain ⟨z₀,zEmpty⟩ := KP.exists_empty (ZF.modelsKP LZ)
  have ez : j z₀ = z := Z.1.eq_of_same_members _ _ fun t => by
    constructor
    · intro ht
      obtain_dep ⟨s,hs,_⟩ := (full z₀ t).mp ht
      exact (zEmpty s hs).elim
    · intro ht
      exact (zero t ht).elim
  change j w = ω at ew
  change j k = Ω at ek
  obtain_dep ⟨B',R',P⟩ := co_pmax_poset_l CM wf hw zero hΩ
  have P' : Co_pmax_poset_d Z (j w) (j k) (j z₀) B' R' := by
    rw [ew,ek,ez]
    exact P
  obtain_dep ⟨B,R,eB,eR,Q⟩ := co_pmax_poset_image_l LZ CM j ji full wf ow (ew.symm ▸ hw)
    ok (ew.symm ▸ ek.symm ▸ hΩ) (fun x hx => ((hc x).mp (ek ▸ hx)).imp fun _ h => h.1) zEmpty P'
  refine_pack ⟨w,k,z₀,B,R,ew,ek,ez,ow,ok,Q,?_⟩
  change Co_pmax_poset_d Z ω Ω z (j B) (j R)
  rw [eB,eR]
  exact P

/-- 原 Pmax 在 L(ℝ) 内可数闭、可数分配，普通泛型扩张的实数都来自旧规范名称。 -/
theorem co_pmax_forcing_lr_l {ω Ω Λ m B₀ K₀ z : M.Domain}
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (zero : ∀ x, ¬ M.mem x z)
    (hΩ : M.IsHartogsNumber I Ω ω) (hΛ : M.IsOrdinal Λ) (wΛ : M.mem ω Λ)
    (cof : ∀ a, M.mem a Λ → ∃ c, M.mem c Λ ∧ M.mem a c ∧ Woodin_d I c)
    (Λm : M.mem Λ m) (meas : Measurable_d I m) (baire : Baire_d I ω B₀) (tc : Tc_d B₀ K₀) :
    ∃ w k z₀ B R : (LR).Domain, w.val = ω ∧ k.val = Ω ∧ z₀.val = z ∧ (LR).IsOmega w ∧
      (LR).IsHartogsNumber LI k w ∧ Co_pmax_poset_d LZ w k z₀ B R ∧
      Co_pmax_poset_d Z ω Ω z B.val R.val ∧ Closed_d LI B R B w ∧ Distributive_d (M := LR) B R B w ∧
      ∀ {U : (LR).Domain → Prop}, Generic_d LR B R B U →
        ∀ {b s t : (LR).Domain} {Y x : Name_quot_l LR B R B U}, U b →
          Check_d LR b w s → Qval_d LR B R B U s Y → Qval_d LR B R B U t x →
          (∀ y, y ∈ x → y ∈ Y) →
          ∃ a g : (LR).Domain, (LR).MemberSubset a w ∧ Check_d LR b a g ∧ Qval_d LR B R B U g x := by
  obtain_dep ⟨w,k,z₀,B,R,ew,ek,ez,ow,ok,inner,outer⟩ := co_pmax_lr_l CM wf hw zero hΩ
  let j : (LR).Domain → M.Domain := Subtype.val
  have ji : Function.Injective j := fun _ _ h => Subtype.ext h
  have full := lr_inclusion_full_l Z
  have close : Closed_d I (j B) (j R) (j B) (j w) := by
    change Closed_d I B.val R.val B.val w.val
    rw [ew]
    exact outer.closed_lr_l CM wf hw zero hΩ hΛ wΛ cof Λm meas baire tc
  have dist : Distributive_d (M := M) (j B) (j R) (j B) (j w) := by
    change Distributive_d (M := M) B.val R.val B.val w.val
    rw [ew]
    exact outer.distributive_lr_l CM wf hw zero hΩ hΛ wΛ cof Λm meas baire tc
  have close₀ := co_closed_reflect_l LZ CM j ji full close
  have dist₀ := co_distributive_reflect_l LZ CM j ji full dist
  exact_pack ⟨w,k,z₀,B,R,ew,ek,ez,ow,ok,inner,outer,close₀,dist₀,fun g => no_new_reals_l inner.order LZ g dist₀⟩

end

end YesMetaZFC.SetTheory.Pmax
