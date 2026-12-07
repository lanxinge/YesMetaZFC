import YesMetaZFC.SetTheory.Pmax.Condition.PreparationWoodinBadHull
import YesMetaZFC.SetTheory.CountableClub
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.WoodinImageCover
import YesMetaZFC.Model.Forcing.Proper.Generic.ElementaryOn

/-! # 保迹扩壳的目标载体与主条件 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Prep LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

private set_predicate Co_shell_carrier_d / co_shell_carrier_m (B H) in M :=
  ⟪Formula.satisfies_isTransitive_iff(H) ∧ ∀ D, D ⊆ B → D ∈ H⟫

/-- 像壳层在目标中传递并包含目标偏序的全部内部子集。外层强窗的每个原名称也在像壳层内。 -/
theorem co_woodin_shell_carrier_l {ω κ δ η θ L A R B V N S F i δ' W H P Q : M.Domain}
    (CM : M.Models ZFC) (hw : M.IsOmega ω) (wκ : M.mem ω κ) (κδ : M.mem κ δ) (δθ : M.mem δ θ)
    (rθ : M.IsRegularCardinal I θ) (sθ : M.IsStrongLimitCardinal I θ)
    (rankθ : V_d I θ H) (rankδ : V_d I δ W) (rankL : V_d I L V) (rank : V_d I η A)
    (lim : M.IsLimitOrdinal η)
    (strong : Wd_closed_strength_d Z ω δ L A R B V N S F i δ')
    (early : Lcoll_d I ω κ δ P Q) (ny : Nonempty {a // M.mem a N})
    {C T : (rt_model_l N ny).Domain} (eC : Rd_entry_d P C.val i) (eT : Rd_entry_d H T.val i) :
    let E := rt_model_l N ny
    E.TransitiveSet T ∧ (∀ D, E.MemberSubset D C → E.mem D T) ∧ M.MemberSubset V T.val := by
  intro E
  have κθ := rθ.isCardinal.1.transitive δ δθ κ κδ
  have wθ := rθ.isCardinal.1.transitive κ κθ ω wκ
  have PH := ((lcoll_on_inacc_v_mem_l CM hw wθ rθ sθ κθ rankθ).2 δ δ P Q δθ (fun _ h => h) early).1
  obtain_dep ⟨_,_,src,dst,map,_,_⟩ := strong.models
  have tr := v_transitive_l I rank
  let nx : Nonempty {a // M.mem a A} := ⟨⟨P,map.1.1.input_mem_of_pairMember eC⟩⟩
  let D := rt_model_l A nx
  let H₀ : D.Domain := ⟨H,map.1.1.input_mem_of_pairMember eT⟩
  let P₀ : D.Domain := ⟨P,map.1.1.input_mem_of_pairMember eC⟩
  let ρ : Env D 2 := ⟨Fin.cases P₀ (fun _ => H₀),fun _ => P₀⟩
  let σ : Env E 2 := ⟨Fin.cases C (fun _ => T),fun _ => C⟩
  let φ : Formula 1 2 := co_shell_carrier_m (.bound 0) (.bound 1)
  have source : Co_shell_carrier_d P₀ H₀ :=
    ⟨fun a ha x hx => v_transitive_l I rankθ a.val ha x.val hx,fun a sub =>
      v_subset_mem_l I rankθ PH (fun x hx => sub ⟨x,tr _ a.property x hx⟩ hx)⟩
  have dst₀ := (co_shell_carrier_sat_l σ (.bound 0) (.bound 1)).mp
    ((spred_source_l I Z hw strong.embedding nx ny φ (co_shell_carrier_m_freeClosed _ _ rfl rfl)
      ρ σ (Fin.cases eC (fun _ => eT))).mp ((co_shell_carrier_sat_l ρ (.bound 0) (.bound 1)).mpr source))
  have WH := ZF.v_mem_l I (ZFC.models_zf_l CM) rankδ rankθ δθ
  obtain_dep ⟨W',_,eq⟩ := map.1.1.2.2 W (tr _ H₀.property W WH)
  have w'T := (map.member_l I Z hw src dst eq eT).mp WH
  exact ⟨dst₀.1,dst₀.2,fun x hx => dst₀.1 ⟨W',strong.transitive _ T.property _ w'T⟩ w'T
    ⟨x,strong.cover x hx⟩ (strong.image_cover_l Z hw rank lim rankL rankδ eq x hx)⟩

/-- 外层与目标共用同一偏序，因而对目标中的壳保留外层主条件。 -/
private theorem co_rt_shell_master_l (hE : Extensional M) {N : M.Domain} (tr : M.TransitiveSet N)
    (ny : Nonempty {a // M.mem a N}) {C U Y p : (rt_model_l N ny).Domain}
    (m : Mstr_d M C.val U.val C.val Y.val p.val) :
    Mstr_d (rt_model_l N ny) C U C Y p := by
  let E := rt_model_l N ny
  have entry := rt_entry_l tr ny hE
  have below (r s : E.Domain) : Below_d E C U C r s ↔ Below_d M C.val U.val C.val r.val s.val :=
    and_congr Iff.rfl (and_congr (not_congr ⟨congrArg Subtype.val,Subtype.ext⟩) (entry r s U))
  refine ⟨m.1,fun e => m.2.1 (congrArg Subtype.val e),?_⟩
  intro D dy dense r rp
  have d : Dense_set_d M C.val U.val C.val D.val := by
    refine ⟨fun s hs => ?_,fun s hs hn => ?_⟩
    · obtain_dep ⟨hb,he⟩ := dense.1 ⟨s,tr _ D.property s hs⟩ hs
      exact ⟨hb,fun e => he (Subtype.ext e)⟩
    · let s₀ : E.Domain := ⟨s,tr _ C.property s hs⟩
      obtain_dep ⟨v,vs,vd⟩ := dense.2 s₀ hs (fun e => hn (congrArg Subtype.val e))
      exact ⟨v.val,(below v s₀).mp vs,vd⟩
  obtain_dep ⟨s,sd,sy,v,vr,vs⟩ := m.2.2 D.val dy d r.val ((below r p).mp rp)
  let s₀ : E.Domain := ⟨s,tr _ Y.property s sy⟩
  let v₀ : E.Domain := ⟨v,tr _ C.property v vr.1⟩
  exact_pack ⟨s₀,sd,sy,v₀,(below v₀ r).mpr vr,(entry v₀ s₀ U).mpr vs⟩

/-- 目标内的壳俱乐部在外层仍闭无界。每个外层可数种子和每条实际递增序列
    都由同一个目标的可数闭性回收，序列并在两边逐成员相同。 -/
theorem co_woodin_shell_club_l {ω δ L A R B V N S F i δ' : M.Domain}
    (hw : M.IsOmega ω) (strong : Wd_closed_strength_d Z ω δ L A R B V N S F i δ')
    (ny : Nonempty {a // M.mem a N}) (ZE : (rt_model_l N ny).Models ZF)
    {w H C : (rt_model_l N ny).Domain} (ew : w.val = ω)
    (club : Cc_club_d (kp_pair_l (ZF.modelsKP ZE)) w H C) :
    Cc_club_d I ω H.val C.val := by
  let E := rt_model_l N ny
  let J := kp_pair_l (ZF.modelsKP ZE)
  have tr := strong.transitive
  obtain_dep ⟨_,_,_,dst,_,_,zn⟩ := strong.models
  have pair := ((zn.theory_l Z hw).algebra_l I K tr dst).pair
  have entry := rt_entry_l tr ny Z.1
  have sub (x y : E.Domain) : E.MemberSubset x y ↔ M.MemberSubset x.val y.val :=
    ⟨fun h a ax => h ⟨a,tr _ x.property a ax⟩ ax,fun h a ax => h a.val ax⟩
  refine ⟨fun x xC => ?_,fun A AH size => ?_,fun f Y ff inc union => ?_⟩
  · let X : E.Domain := ⟨x,tr _ C.property x xC⟩
    obtain_dep ⟨xh,g,inj⟩ := club.members X xC
    exact ⟨(sub X H).mp xh,g.val,ew ▸ (rt_injection_l tr ny Z.1 (KP.exists_pair K) pair g X w).mp inj⟩
  · obtain_dep ⟨aN,g,gN,inj⟩ := strong.countable_l hw (fun x ax => tr _ H.property x (AH x ax)) size
    let A₀ : E.Domain := ⟨A,aN⟩
    have sz : E.CardinalLessOrEqual J A₀ w := ⟨⟨g,gN⟩,
      (rt_injection_l tr ny Z.1 (KP.exists_pair K) pair ⟨g,gN⟩ A₀ w).mpr (ew.symm ▸ inj)⟩
    obtain_dep ⟨X,xC,aX⟩ := club.unbounded A₀ ((sub A₀ H).mpr AH) sz
    exact ⟨X.val,xC,(sub A₀ X).mp aX⟩
  · have ffN := (fn0_of_function_l K ff).mono_target_l (tr _ C.property)
    obtain_dep ⟨fN,_,_,_⟩ := (sc_omega_closed_mem_l K hw tr dst strong.omega_mem).mp strong.closed f ffN
    let f₀ : E.Domain := ⟨f,fN⟩
    have fn : E.IsSetFunctionFromTo J f₀ w C :=
      (rt_function_from_l tr ny Z.1 (KP.exists_pair K) pair f₀ w C).mpr (ew.symm ▸ ff)
    obtain_dep ⟨Q,hQ⟩ := ZF.exists_range_of_setFunction ZE J fn.1 fn.2.1
    obtain ⟨Y₀,hY⟩ := KP.exists_union (ZF.modelsKP ZE) Q
    have inc₀ : Cc_increasing_d J f₀ := fun a b x y ab ax by' =>
      (sub x y).mpr (inc a.val b.val x.val y.val ab ((entry a x f₀).mp ax) ((entry b y f₀).mp by'))
    have union₀ : Cc_union_d J f₀ Y₀ := fun x =>
      (hY x).trans ⟨fun ⟨A,hA,hx⟩ => let ⟨n,hn⟩ := (hQ A).mp hA; ⟨n,A,hn,hx⟩,
        fun ⟨n,A,hn,hx⟩ => ⟨A,(hQ A).mpr ⟨n,hn⟩,hx⟩⟩
    have equal : Y₀.val = Y := Z.1.eq_of_same_members _ _ (fun x => by
      constructor
      · intro h
        obtain_dep ⟨n,A,hn,hx⟩ := (union₀ ⟨x,tr _ Y₀.property x h⟩).mp h
        exact (union x).mpr ⟨n.val,A.val,(entry n A f₀).mp hn,hx⟩
      · intro h
        obtain_dep ⟨n,A,hn,hx⟩ := (union x).mp h
        obtain_dep ⟨nN,AN⟩ := rd_entry_transitive_l tr fN hn
        let n₀ : E.Domain := ⟨n,nN⟩
        let A₀ : E.Domain := ⟨A,AN⟩
        exact (union₀ ⟨x,tr _ AN x hx⟩).mpr ⟨n₀,A₀,(entry n₀ A₀ f₀).mpr hn,hx⟩)
    exact equal ▸ (show M.mem Y₀.val C.val from club.closed f₀ Y₀ fn inc₀ union₀)

/-- 外层选壳俱乐部上的主条件与目标全内部初等求值的对应。 -/
noncomputable def Co_shell_lift_d {N : M.Domain} (trans : M.TransitiveSet N)
    (ny : Nonempty {a // M.mem a N}) (ZE : (rt_model_l N ny).Models ZF)
    {H C U t : (rt_model_l N ny).Domain}
    (O : Cond_order_d M C.val U.val C.val) (D : (rt_model_l N ny).Domain) : Prop :=
      let E := rt_model_l N ny
      ∀ (X Y : M.Domain) (p : E.Domain), M.mem Y D.val →
        (∀ x, M.mem x Y ↔ M.mem x X ∧ M.mem x H.val) →
        Mstr_d M C.val U.val C.val X p.val →
        ∀ {G : M.Domain → Prop} (_g : Generic_d M C.val U.val C.val G), G t.val → G p.val →
          let G₀ : E.Domain → Prop := fun x => G x.val
          let g₀ : Generic_d E C U C G₀ := rt_generic_l trans ny (B := C) (R := U) (z := C) _g
          let O₀ : Cond_order_d E C U C := rt_cond_order_l trans ny (B := C) (R := U) (z := C) O
          let E₀ := extension_l E ZE C U C G₀
          let J := kp_pair_l (ZF.modelsKP (preserves_zf_l O₀ ZE g₀))
          ∃ Y₀ : E.Domain, ∃ H₁ Y₁ v c T d Q : E₀.Domain,
            Y₀.val = Y ∧
            (∀ x, E₀.mem x H₁ ↔ Ng_mem_d E C U C G₀ H x) ∧
            (∀ x, E₀.mem x Y₁ ↔ Ng_mem_d E C U C G₀ Y₀ x) ∧
            E₀.IsOmega v ∧ E₀.CardinalLessOrEqual J Y₁ v ∧
            Smem_d J c H₁ T ∧ Ssub_d J c d H₁ T Y₁ Q ∧ Selem_d J v c d

/-- 在选择平稳迹之前即有外层壳俱乐部。它的任意成员一旦沿外层主条件求值，
    便在目标泛型中给出覆盖全部内部公式的实际可数初等子壳。 -/
theorem co_woodin_shell_extension_l {ω δ L A R B V N S F i δ' : M.Domain}
    (hw : M.IsOmega ω) (strong : Wd_closed_strength_d Z ω δ L A R B V N S F i δ')
    (ny : Nonempty {a // M.mem a N}) (CE : (rt_model_l N ny).Models ZFC)
    {w H C U t : (rt_model_l N ny).Domain} (ew : w.val = ω)
    (O : Cond_order_d M C.val U.val C.val) (tC : M.mem t.val C.val)
    (tr : (rt_model_l N ny).TransitiveSet H)
    (bounds : ∀ D, (rt_model_l N ny).MemberSubset D C → (rt_model_l N ny).mem D H) :
    ∃ D : (rt_model_l N ny).Domain, Cc_club_d I ω H.val D.val ∧
      Co_shell_lift_d strong.transitive ny (ZFC.models_zf_l CE) (H := H) (t := t) O D := by
  let E := rt_model_l N ny
  let ZE := ZFC.models_zf_l CE
  let J := kp_pair_l (ZF.modelsKP ZE)
  have hw₀ := rt_omega_l strong.transitive ny Z.1 w (ew.symm ▸ hw)
  let O₀ := rt_cond_order_l strong.transitive ny (B := C) (R := U) (z := C) O
  obtain_dep ⟨D₀,d₀,_⟩ := ZFC.cc_all_l J CE hw₀ H
  obtain_dep ⟨D,d,lift⟩ := ng_elementary_club_l O₀ CE hw₀ tC tr bounds d₀
  refine ⟨D,co_woodin_shell_club_l Z hw strong ny ZE ew d,?_⟩
  intro X Y p YD exactY master G g tg pg
  have yN := strong.transitive D.val D.property Y YD
  let Y₀ : E.Domain := ⟨Y,yN⟩
  have cond : M.MemberSubset C.val H.val := fun x hx =>
    tr C (bounds C (fun _ h => h)) ⟨x,strong.transitive _ C.property x hx⟩ hx
  have cut := mstr_trace_l (M := M) cond exactY master
  have hm := co_rt_shell_master_l Z.1 strong.transitive ny (C := C) (U := U) (Y := Y₀) (p := p) cut
  let g₀ := rt_generic_l strong.transitive ny (B := C) (R := U) (z := C) g
  obtain_dep ⟨H₁,Y₁,v,c,T,d,Q,Hread,Yread,vo,_,count,hc,hs,he⟩ :=
    (lift Y₀ YD).2 p hm _ g₀ tg pg
  exact_pack ⟨Y₀,H₁,Y₁,v,c,T,d,Q,rfl,Hread,Yread,vo,count,hc,hs,he⟩

end YesMetaZFC.SetTheory.Pmax
