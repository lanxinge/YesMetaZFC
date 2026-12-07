import YesMetaZFC.SetTheory.Pmax.Closure.NameRun
import YesMetaZFC.SetTheory.Pmax.Closure.NameRunLowerBound

/-! # 原 L(ℝ) 名称的准备行内完整运行及正决定位集合 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Descriptive Relative LargeCardinal Ideal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l CM
local notation "K" => ZF.modelsKP Z
local notation "I" => kp_pair_l K
local notation "N" => InnerModel.Relative.lr_model_l Z
local notation "W" => InnerModel.Relative.lr_model_zf_l Z
local notation "W[" src "," R₀ "]" => smdl_structure_l I (R := R₀) (And.left (And.right (And.left src)))

/-- 任意原名称及任意起始条件都得到真实准备加强。
    同一个行内运行给出原条件列、正决定位集合，以及附全部末档案的真实严格下界。 -/
theorem co_pmax_name_run_lr_l {ω Ω Λ m B₀ K₀ z : M.Domain}
    {w k z₀ B R τ : (N).Domain}
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (zero : ∀ x, ¬ M.mem x z)
    (hΩ : M.IsHartogsNumber I Ω ω) (hΛ : M.IsOrdinal Λ) (wΛ : M.mem ω Λ)
    (cof : ∀ a, M.mem a Λ → ∃ c, M.mem c Λ ∧ M.mem a c ∧ Woodin_d I c)
    (Λm : M.mem Λ m) (meas : Measurable_d I m) (baire : Baire_d I ω B₀) (tc : Tc_d B₀ K₀)
    (ew : w.val = ω) (ek : k.val = Ω) (ez : z₀.val = z)
    (ord : Co_pmax_poset_d W w k z₀ B R) (outer : Co_pmax_poset_d Z ω Ω z B.val R.val)
    (name : Name_d N B τ) :
    ∃ V U A H o t f g, Co_name_tables_d W B R B τ k V U ∧
      La_d K₀ A ∧ M.MemberSubset A B₀ ∧ H_d I Ω H ∧ M.mem o ω ∧ M.mem t ω ∧ Kc_index_d I ω f g ∧
      (∀ p r,
        (Rd_entry_d p r V.val ↔ ∃ b, M.mem b A ∧ Co_name_label_d H ω z f g b p r o) ∧
        (Rd_entry_d p r U.val ↔ ∃ b, M.mem b A ∧ Co_name_label_d H ω z f g b p r z) ∧
        (Rd_entry_d p r R.val ↔ ∃ b, M.mem b A ∧ Co_name_label_d H ω z f g b p r t)) ∧
      ∀ p, (N).mem p B →
        ∃ (P : Co_pmax_condition_d Z ω Ω z p.val) (q a x : M.Domain) (v : Fin 29 → M.Domain)
          (Q : Co_prepared_q_d CM ω Ω A z P.D p.val a x v)
          (code : Rt_tuple_d (fun j : Fin 3 => [Q.D,Q.J.val,Q.a.val].get j) q),
          Co_pmax_lt_d Z P (Q.condition_l CM code) ∧
          let W₀ := W[Q.src,Q.R]
          ∃ z' f' g' o' t' p' L T S F C E Y D h U₀ b₀ Dneg : W₀.Domain,
            z'.val = z ∧ f'.val = f ∧ g'.val = g ∧ o'.val = o ∧ t'.val = t ∧ p'.val = p.val ∧
            M.IsCartesianProduct I L.val Q.k.val ω ∧ Fn0_d L T S ∧
            (∀ y a, Rd_entry_d y a S → Id_pos_d Q.k Q.J a ∧ Oc_stationary_d Q.k a) ∧
            W₀.IsRecursiveSequence (kp_pair_l Q.kpD)
              (cl_name_run_schema_l.denote ⟨fun j => [Q.w,Q.k,z',⟨Q.A₀,Q.A_mem⟩,f',g',o',t',S,p'].get j,fun _ => z'⟩)
              F Q.k ∧
            W₀.IsSequenceOfLength (kp_pair_l Q.kpD) C Q.k ∧ W₀.IsSequenceOfLength (kp_pair_l Q.kpD) E Q.k ∧
            (∀ i q a, Cl_name_read_d F i q a ↔ Rd_entry_d i q C ∧ Rd_entry_d i a E) ∧
            Cl_name_rows_d Z ω Ω z Q.D Q.k.val C.val E.val ∧
            Fn0_d Q.k Q.k h ∧
            (∀ i η, Rd_entry_d i η h ↔ W₀.mem i Q.k ∧ Cl_name_height_at_d Q.w F i η) ∧
            Oc_club_d Q.k U₀ ∧
            (∀ β, W₀.mem β U₀ ↔ W₀.mem β Q.k ∧ W₀.IsLimitOrdinal β ∧
              ∀ i η, W₀.mem i β → Rd_entry_d i η h → W₀.mem η β) ∧
            (∀ y, M.mem y b₀.val ↔ ∃ i p, Rd_entry_d i p C.val ∧
              ∃ R : Co_pmax_condition_d Z ω Ω z p, M.mem y R.a.val) ∧
            (∀ q, M.mem q Y.val ↔ ∃ i, Rd_entry_d i q C.val) ∧
            (∀ q, M.mem q Y.val → Kh_counted_in_d Q.D ω q) ∧
            (∀ α, M.mem α D.val ↔ M.mem α Q.k.val ∧
              ∃ β, M.mem β Q.k.val ∧ M.SuccessorOf β α ∧ ∃ q, Rd_entry_d β q C.val ∧ Rd_entry_d q α V.val) ∧
            Co_name_chain_bits_d Q.D ω z f g o Q.A₀ C.val Q.k.val D.val ∧
            Co_name_chain_bits_d Q.D ω z f g z Q.A₀ C.val Q.k.val Dneg.val ∧
            (∀ α, M.mem α Dneg.val ↔ M.mem α Q.k.val ∧ ¬ M.mem α D.val) ∧
            ∃ q', ∃ P' : Co_pmax_condition_d Z ω Ω z q',
              Co_pmax_lt_d Z P P' ∧ P'.D = Q.D ∧ P'.k.val = Q.k.val ∧ P'.J.val = Q.J.val ∧ P'.a.val = b₀.val ∧
              (∀ r, M.mem r Y.val → Kh_counted_in_d P'.D ω r ∧
                Cl_saved_archive_d P'.D ω z P'.k.val P'.a.val P'.J.val r ∧
                ∀ R : Co_pmax_condition_d Z ω Ω z r, Co_pmax_lt_d Z R P') ∧
              ∃ q₁ T₀ : (N).Domain, q₁.val = q' ∧ T₀.val = Y.val ∧ Rd_entry_d q₁ p R ∧
                ∃ P₁ : Co_pmax_condition_d W w k z₀ q₁, (N).mem T₀ P₁.D ∧
                  ∀ r, (N).mem r T₀ → (N).mem r B ∧ Kh_counted_in_d P₁.D w r ∧
                    Cl_saved_archive_d P₁.D w z₀ P₁.k.val P₁.a.val P₁.J.val r := by
  obtain_dep ⟨V,U,A,H,o,t,f,g,tables,la,sub,hH,so,ow,_,tw,index,codes,prep⟩ :=
    co_pmax_name_prepare_l CM wf hw zero hΩ hΛ wΛ cof Λm meas baire tc ew ek ez ord name
  have zw := (hw.isOrdinal K).transitive o ow z so.predecessor_mem
  refine_pack ⟨V,U,A,H,o,t,f,g,tables,la,sub,hH,ow,tw,index,codes,?_⟩
  intro p pB
  obtain_dep ⟨P,q,a,x,v,Q,code,pq,bits,next,sep⟩ := prep p pB
  obtain_dep ⟨z',f',g',o',t',p',L,T,S,F,ez',ef',eg',eo',et',ep',prod,fs,stat,run⟩ :=
    Q.name_run_l CM P wf hw zero hΩ hΛ wΛ cof Λm meas baire tc sub hH zw ow tw index outer codes next
  let W₀ := W[Q.src,Q.R]
  let e : W₀.Domain → M.Domain := Subtype.val
  let k₀ := Q.kpD
  have ei : Function.Injective e := fun _ _ h => Subtype.ext h
  have full := smem_full_l I Q.src Q.transitive
  have rd := image_entry_iff_l e ei full (KP.exists_pair k₀) K.1
  let A' : W₀.Domain := ⟨Q.A₀,Q.A_mem⟩
  let ρ : Env W₀ 10 := ⟨fun j => [Q.w,Q.k,z',A',f',g',o',t',S,p'].get j,fun _ => z'⟩
  have step : W₀.IsRecursiveSequence (kp_pair_l Q.kpD) (cl_name_run_schema_l.denote ρ) F Q.k := run
  obtain_dep ⟨C,E,cs,es,columns⟩ := cl_name_run_columns_l k₀ run
  have wΩ := cl_omega_below_hartogs_l K hw hΩ
  have lim := co_hartogs_omega_limit_l K hw hΩ
  have elem := Q.root_hc_l CM hw (hΩ.1.transitive ω wΩ z zw) zero
  obtain_dep ⟨wh,fh,gh⟩ := co_name_stage_index_l Z hw lim wΩ hH index elem
  have zh := wh.transitive_l zw
  have oh := wh.transitive_l ow
  have nativeBit (r s i : W₀.Domain) (rh : Kh_counted_in_d Q.D ω r.val)
      (sh : Kh_counted_in_d Q.D ω s.val) (ih : Kh_counted_in_d Q.D ω i.val) :
      (Kh_truth_d A' (Kh_counted_d Q.w) co_name_stage_form_l
        (fun j => [Q.w,z',f',g',r,s,i].get j)) ↔
        Co_name_stage_bit_d (Kh_counted_in_d Q.D ω) Q.A₀ ω z f g r.val s.val i.val := by
    have move := cl_name_truth_image_l Z Q.src Q.transitive k₀ Q.w A' z' f' g' r s i
    rw [Q.omega_eq,ez',ef',eg'] at move
    have own : ∀ j : Fin 7, Kh_counted_in_d Q.D ω ([ω,z,f,g,r.val,s.val,i.val].get j) :=
      Fin.cases wh (Fin.cases zh (Fin.cases fh (Fin.cases gh (Fin.cases rh
        (Fin.cases sh (Fin.cases ih (fun j => j.elim0)))))))
    exact move.trans ((co_name_stage_bit_truth_l Z.1 (fun _ h _ m => h.transitive_l m)
      Q.A₀ ω z f g r.val s.val i.val own))
  have ordread (r s : W₀.Domain) (rh : Kh_counted_in_d Q.D ω r.val) (sh : Kh_counted_in_d Q.D ω s.val) :
      (Kh_truth_d A' (Kh_counted_d Q.w) co_name_stage_form_l
        (fun j => [Q.w,z',f',g',r,s,t'].get j)) ↔ Rd_entry_d r.val s.val R.val := by
    have h := nativeBit r s t' rh sh (et'.symm ▸ wh.transitive_l tw)
    rw [et'] at h
    exact h.trans (bits r.val s.val rh sh).2.2
  have view := Q.name_run_rows_l CM (ρ := ρ) rfl step cs es columns outer ordread
  obtain_dep ⟨h,U₀,hf,heights,_,club,closed,_⟩ := Q.name_run_club_l CM hw rfl step
  obtain ⟨b₀,parameters⟩ := Q.name_run_parameter_l CM view
  obtain_dep ⟨Y,yr⟩ := rd_fun_exists_l k₀ .range C C C
  have range q : M.mem q Y.val ↔ ∃ i, Rd_entry_d i q C.val := by
    constructor
    · intro qY
      obtain ⟨q,qY',rfl⟩ := (full Y q).mp qY
      obtain_dep ⟨i,iq⟩ := (yr q).mp qY'
      exact ⟨i.val,(rd i q C).mp iq⟩
    · rintro ⟨i,iq⟩
      obtain_dep ⟨i,q,iq',rfl,rfl⟩ := cl_image_entry_pull_l K k₀ e ei full iq
      exact (full Y q.val).mpr ⟨q,(yr q).mpr ⟨i,iq'⟩,rfl⟩
  have counted {i r} (ir : Rd_entry_d i r C.val) : Kh_counted_in_d Q.D ω r := by
    obtain_dep ⟨i,r,ir',rfl,rfl⟩ := cl_image_entry_pull_l K k₀ e ei full ir
    obtain_dep ⟨a,ia⟩ := (es.2.2 i).mp ((cs.2.2 i).mpr ⟨r,ir'⟩)
    obtain_dep ⟨s,is,tag⟩ := (columns i r a).mpr ⟨ir',ia⟩
    obtain_dep ⟨_,_,_,p₁,a₁,_,_,_,_,_,tag',small,_,_⟩ := cl_name_run_at_l k₀ run is
    obtain ⟨rfl,rfl⟩ := kpair_injective_l W₀ tag tag'
    exact (Q.name_counted_iff_l CM r).mp small
  obtain_dep ⟨D,dD,read⟩ := sep C.val C.property
  let D₀ : W₀.Domain := ⟨D,dD⟩
  let Pq := Q.condition_l CM (p := q) code
  have yesLaw : Co_name_chain_bits_d Q.D ω z f g o Q.A₀ C.val Q.k.val D := by
    intro α
    refine (read α).trans (and_congr_right fun _ => exists_congr fun β =>
      and_congr_right fun _ => and_congr_right fun _ => exists_congr fun r => ?_)
    exact and_congr_right fun _ => and_congr_right fun ah => and_congr_right fun rh => (bits r α rh ah).1.symm
  obtain_dep ⟨Dn,dn,noLaw⟩ := co_name_chain_bits_l Z Q.src Q.transitive
    (Co_zf_core_d.separates_l Q.circle.core) wh zh fh gh zh Q.A_mem C.property Q.k.property
  let D₁ : W₀.Domain := ⟨Dn,dn⟩
  have decision {α β r : M.Domain} (aκ : M.mem α Q.k.val) (sβ : M.SuccessorOf β α)
      (br : Rd_entry_d β r C.val) : Rd_entry_d r α V.val ∨ Rd_entry_d r α U.val := by
    obtain_dep ⟨β₀,r₀,br₀,rfl,rfl⟩ := cl_image_entry_pull_l K k₀ e ei full br
    let i : W₀.Domain := ⟨α,Q.transitive Q.k.val Q.k.property α aκ⟩
    have sn : W₀.SuccessorOf β₀ i := (image_successor_iff_l k₀ K.1 e ei full).mpr sβ
    obtain_dep ⟨a,ba⟩ := (es.2.2 β₀).mp ((cs.2.2 β₀).mpr ⟨r₀,br₀⟩)
    obtain_dep ⟨s,bs,tag⟩ := (columns β₀ r₀ a).mpr ⟨br₀,ba⟩
    obtain_dep ⟨_,_,_,r',a',_,_,_,_,_,tag',_,_,_,_,_,_,_,_,dec,_⟩ := cl_name_run_at_l k₀ run bs
    obtain_dep ⟨er,_⟩ := kpair_injective_l W₀ tag' tag
    subst r'
    have ah := co_below_height_counted_l CM Pq aκ
    have rh := counted br
    have yes := nativeBit r₀ i o' rh ah (eo'.symm ▸ oh)
    have no := nativeBit r₀ i z' rh ah (ez'.symm ▸ zh)
    rw [eo'] at yes
    rw [ez'] at no
    exact (dec i sn.predecessor_mem sn).imp
      (fun h => (bits r₀.val α rh ah).1.mp (yes.mp h))
      (fun h => (bits r₀.val α rh ah).2.1.mp (no.mp h))
  have disjoint {r α : M.Domain} (pos : Rd_entry_d r α V.val) (neg : Rd_entry_d r α U.val) : False := by
    let j : (N).Domain → M.Domain := Subtype.val
    have ji : Function.Injective j := fun _ _ h => Subtype.ext h
    have jf := lr_inclusion_full_l Z
    let kN := ZF.modelsKP W
    obtain_dep ⟨r₀,α₀,rα,rfl,rfl⟩ := cl_image_entry_pull_l K kN j ji jf pos
    exact (tables.disjoint r₀ α₀ rα) ((image_entry_iff_l j ji jf (KP.exists_pair kN) Z.1 r₀ α₀ U).mpr neg)
  have complement α : M.mem α Dn ↔ M.mem α Q.k.val ∧ ¬ M.mem α D := by
    constructor
    · intro an
      obtain_dep ⟨aκ,β,bκ,sb,r,br,ah,rh,no⟩ := (noLaw α).mp an
      refine ⟨aκ,fun ay => ?_⟩
      obtain_dep ⟨_,γ,gκ,sg,s,gs,sh,th,yes⟩ := (read α).mp ay
      have eq := Z.1.eq_of_same_members β γ fun t => (sb t).trans (sg t).symm
      subst γ
      have eq := view.conditions.1.2 β r s br gs
      subst s
      exact disjoint yes ((bits r α rh ah).2.1.mp no)
    · rintro ⟨aκ,an⟩
      obtain ⟨β,sb⟩ := KP.exists_successor K α
      have limκ₀ := co_hartogs_omega_limit_l k₀ Q.omega Q.height
      let η : Env W₀ 1 := ⟨fun _ => Q.k,fun _ => Q.k⟩
      have limκ : M.IsLimitOrdinal Q.k.val := (KP.limit0_sat_l K (image_env_l e η) .newest).mp
        ((delta0_image_l e ei full (KP.limit0_delta_l _) η).mp ((KP.limit0_sat_l k₀ η .newest).mpr limκ₀))
      obtain_dep ⟨γ,gκ,ag⟩ := limκ.2.2 α aκ
      have bg : M.MemberSubset β γ := fun x xb => ((sb x).mp xb).elim
        ((limκ.1.mem gκ).transitive α ag x) (fun eq => (Z.1.eq_of_same_members x α eq).symm ▸ ag)
      have bκ := ordinal_down_l K (KP.successor_isOrdinal K (limκ.1.mem aκ) sb) limκ.1 bg gκ
      obtain_dep ⟨r,br⟩ := (view.conditions.2 β).mp bκ
      have ah := co_below_height_counted_l CM Pq aκ
      have rh := counted br
      refine (noLaw α).mpr ⟨aκ,β,bκ,sb,r,br,ah,rh,?_⟩
      exact (decision aκ sb br).elim
        (fun h => (an ((read α).mpr ⟨aκ,β,bκ,sb,r,br,ah,rh,h⟩)).elim)
        (fun h => (bits r α rh ah).2.1.mpr h)
  refine_pack ⟨P,q,a,x,v,Q,code,pq,z',f',g',o',t',p',L,T,S,F,C,E,Y,D₀,h,U₀,b₀,D₁,ez',ef',eg',eo',et',ep',
    prod,fs,stat,run,cs,es,columns,view,hf,heights,club,closed,parameters,range,?_,?_,yesLaw,noLaw,complement,?_⟩
  · intro r rY
    obtain_dep ⟨i,ir⟩ := (range r).mp rY
    exact counted ir
  · intro α
    refine (read α).trans (and_congr_right fun aκ => exists_congr fun β =>
      and_congr_right fun _ => and_congr_right fun _ => exists_congr fun r => ?_)
    exact and_congr_right fun br => ⟨fun h => h.2.2,
      fun hit => ⟨co_below_height_counted_l CM Pq aκ,counted br,hit⟩⟩
  · obtain_dep ⟨q',P',eD,eκ,eJ,par,lower⟩ := Q.name_run_lower_bound_l CM wf hw zero hΩ (ρ := ρ) rfl ez'
      step cs es columns prod fs (fun y a ya => (stat y a ya).2) view
    have eb := Z.1.eq_of_same_members P'.a.val b₀.val fun t => (par t).trans (parameters t).symm
    have zω : W₀.mem z' Q.w := (image_member_l e ei full).mp (by simpa only [e,ez',Q.omega_eq] using zw)
    have zk := Q.height.1.transitive Q.w (cl_omega_below_hartogs_l k₀ Q.omega Q.height) z' zω
    obtain_dep ⟨s,zs⟩ := (run.1.2.2 z').mp zk
    obtain_dep ⟨_,_,_,r,a',_,_,_,_,_,tag,_,_,_,_,_,_,start,_⟩ := cl_name_run_at_l k₀ run zs
    have er : r = p' := start rfl
    have zr : Rd_entry_d z' p' C := er ▸ ((columns z' r a').mp ⟨s,zs,tag⟩).1
    have root : Rd_entry_d z'.val p'.val C.val := (rd z' p' C).mp zr
    rw [ez',ep'] at root
    have pP := (lower z p.val root P).1
    have family r (rY : M.mem r Y.val) : Kh_counted_in_d P'.D ω r ∧
        Cl_saved_archive_d P'.D ω z P'.k.val P'.a.val P'.J.val r ∧
        ∀ R : Co_pmax_condition_d Z ω Ω z r, Co_pmax_lt_d Z R P' := by
      obtain_dep ⟨i,ir⟩ := (range r).mp rY
      obtain ⟨R⟩ := view.roots i r ir
      exact ⟨eD.symm ▸ counted ir,(lower i r ir R).2,fun S => (lower i r ir S).1⟩
    refine_pack ⟨q',P',pP,eD,eκ,eJ,eb,family,?_⟩
    let j : (N).Domain → M.Domain := Subtype.val
    let kN := ZF.modelsKP W
    have ji : Function.Injective j := fun _ _ h => Subtype.ext h
    have jf := lr_inclusion_full_l Z
    have memN {a b : (N).Domain} := image_member_l j ji jf (a := a) (b := b)
    obtain_dep ⟨q₁,qB,eqQ⟩ := (jf B q').mp ((outer.carrier q').mpr ⟨P'⟩)
    obtain ⟨P₁⟩ := (ord.carrier q₁).mp qB
    have edge : Rd_entry_d q₁ p R := by
      apply (image_entry_iff_l j ji jf (KP.exists_pair kN) Z.1 q₁ p R).mpr
      change Entry_d M q₁.val p.val R.val
      rw [eqQ]
      exact (outer.edges p.val q' P P').mpr (.inr pP)
    obtain_dep ⟨_,_,_,_,_,_,hc⟩ := lr_hc_agreement_l Z hw hΩ
    have yHC := ZF.hmem_of_subset_l I Z lim Q.transitive (Q.transitive Y.val Y.property) wΩ Q.count
    obtain_dep ⟨T₀,eqY,_⟩ := (hc Y.val).mp yHC
    cases ew
    cases ek
    cases ez
    cases eqQ
    obtain_dep ⟨eD₁,_,_,eκ₁,eJ₁,ea₁⟩ := co_condition_coords_image_l W CM j ji jf P₁ P'
    have inside : M.mem T₀.val (j P₁.D) := by
      rw [eD₁,eD,eqY]
      exact Y.property
    refine_pack ⟨q₁,T₀,rfl,eqY,edge,P₁,memN.mp inside,?_⟩
    intro r rT
    have rY : M.mem r.val Y.val := eqY ▸ memN.mpr rT
    obtain_dep ⟨cnt,⟨v,own,record,eJ⟩,_⟩ := family r.val rY
    have rB : (N).mem r B := by
      obtain_dep ⟨i,ir⟩ := (range r.val).mp rY
      obtain ⟨S⟩ := view.roots i r.val ir
      exact memN.mp ((outer.carrier r.val).mpr ⟨S⟩)
    have small : Kh_counted_in_d (j P₁.D) (j w) (j r) := eD₁.symm ▸ cnt
    refine ⟨rB,(kh_counted_image_l W.1 Z.1 j ji jf).mpr small,?_⟩
    have coord i : M.mem (v i) (j P₁.D) := eD₁.symm ▸ own i
    obtain_dep ⟨s,hs⟩ := Classical.axiomOfChoice fun i => (jf P₁.D (v i)).mp (coord i)
    have eqv : (fun i => j (s i)) = v := funext fun i => (hs i).2
    refine ⟨s,fun i => (hs i).1,(cl_limit_record_image_l K kN j ji jf).mpr ?_,?_⟩
    · rw [eκ₁,ea₁,eqv]
      exact record
    · exact ji (((hs 18).2.trans eJ).trans eJ₁.symm)

end YesMetaZFC.SetTheory.Pmax
