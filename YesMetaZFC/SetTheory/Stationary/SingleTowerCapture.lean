import YesMetaZFC.SetTheory.Stationary.SingleTowerSchedule
import YesMetaZFC.SetTheory.Stationary.BadShellClubTable
import YesMetaZFC.SetTheory.Stationary.CountableCompatibleInitial
import YesMetaZFC.Model.Forcing.Stage.Embedding

/-! # 单一 Woodin 塔的同时有界捕获 -/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal LargeCardinal
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (zC : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l zC
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zC))

/-- 同一 Woodin 预算同时裁下全部任务。任意旧条件以下有一个实际塔条件，
    其每一点都捕获每个有界截迹。 -/
theorem ct_woodin_capture_l {ω δ V A J a : M.Domain} (hw : M.IsOmega ω) (woodin : Woodin_d I δ)
    (rank : V_d I δ V) (a₀ : Ct_cond_d I ω V a) (fn : M.IsSetFunctionFromTo I A ω J)
    (predense : ∀ n D, Rd_entry_d n D A → Ct_predense_d I ω V D) :
    ∃ κ K c E U, M.mem κ δ ∧ V_d I κ K ∧ Ct_cond_d I ω V c ∧ Ft_le_d c a ∧
      M.IsUnionOf U c ∧ M.MemberSubset K U ∧ M.IsSetFunctionFromTo I E ω U ∧
      ∀ n D e, Rd_entry_d n D A → Rd_entry_d n e E →
        Sp_inter_d D K e ∧ ∀ x, M.mem x c → Ch_capture_d e x := by
  obtain ⟨κ,K,U,T,C,Q,B,hκ,mκ,rankK,aK,pow,space,prod,fb,table⟩ :=
    bh_woodin_club_table_l zC hw woodin rank a₀.1.1 fn predense
  obtain ⟨_,_,_,_,regδ,_,_,_⟩ := woodin
  have limδ := regδ.isLimitOrdinal
  have limκ := (mκ.regular_l I Z).isLimitOrdinal
  obtain ⟨d,f,fd,ff,pairRead⟩ := cl_pair_maps_l Z prod
  obtain ⟨E,ef,er⟩ := ZF.fseq_compose_l I Z fd fb
  obtain ⟨F,ff',fr⟩ := ZF.fseq_compose_l I Z ff fb
  have read n D e h (nD : Rd_entry_d n D A) (ne : Rd_entry_d n e E) (nh : Rd_entry_d n h F) :
      Sp_inter_d D K e ∧ M.IsSetFunctionFromTo I h T U ∧
      ∀ X, Bh_elem_d I ω U X → M.CardinalLessOrEqual I X ω → M.mem κ X → M.mem e X →
        Fs_closed_d I ω h X → Bh_extension_d I ω κ K U e X := by
    obtain ⟨p,_,np⟩ := fb.2.2 n (fn.input_mem_of_pairMember nD)
    obtain ⟨e',h',pair,cut,fn',good⟩ := table n D p nD np
    have ⟨de,fh⟩ := pairRead p e' h' (fb.output_mem_of_pairMember np) pair
    have eEq := ef.1.2 n e' e ((er.2 n e').mpr ⟨p,np,de⟩) ne
    have fEq := ff'.1.2 n h' h ((fr.2 n h').mpr ⟨p,np,fh⟩) nh
    exact eEq ▸ fEq ▸ ⟨cut,fn',good⟩
  have ready n e f (ne : Rd_entry_d n e E) (nf : Rd_entry_d n f F) :
      M.IsSetFunctionFromTo I f T U ∧ M.MemberSubset e K ∧
      ∀ X, Bh_elem_d I ω U X → M.CardinalLessOrEqual I X ω → M.mem κ X → M.mem e X →
        Fs_closed_d I ω f X → Bh_extension_d I ω κ K U e X := by
    obtain ⟨D,_,nD⟩ := fn.2.2 n (ef.input_mem_of_pairMember ne)
    obtain ⟨cut,fn',good⟩ := read n D e f nD ne nf
    exact ⟨fn', (fun x hx => ((cut x).mp hx).1 : M.MemberSubset e K),good⟩
  have cut n D e (nD : Rd_entry_d n D A) (ne : Rd_entry_d n e E) : Sp_inter_d D K e := by
    obtain ⟨f,_,nf⟩ := ff'.2.2 n (fn.input_mem_of_pairMember nD)
    exact (read n D e f nD ne nf).1
  obtain ⟨l,R,model,rel⟩ := smdl_membership_l I Z ⟨K,(pow K).mpr (fun _ h => h)⟩
  obtain ⟨u,C',Q',L,S,G,skolem⟩ := ssk_exists_l I zC hw l model.2.1
  have trK := v_transitive_l I rankK
  have low : M.MemberSubset K U := fun x hx => (pow x).mpr (trK x hx)
  obtain ⟨_,Xa,Sa,ua,statA⟩ := a₀.1
  have xaK := ft_support_rank_l I Z rankK aK ua
  let test : UnarySchema 3 := {
    code := closedₛ .conj (Formula.cardinalLessOrEqual kpair_convention_l .newest (.bound 1))
      (.conj (Formula.existsMem (.bound 2) (ch_hit_m (.bound 3) (.bound 1) .newest))
        (set[4] ⟪∀ n e, ⌜rd_entry0_m⌝ₚ(n,e,⌜(.bound 3 : Term 4)⌝ₛ) →
          ⌜ch_capture_m⌝ₚ(e,⌜(.newest : Term 4)⌝ₛ)⟫)) }
  let ρ : Env M 3 := ⟨fun i => [ω,a,E].get i,fun _ => a⟩
  have sat x : test.denote ρ x ↔ M.CardinalLessOrEqual I x ω ∧
      (∃ t, M.mem t a ∧ Ch_hit_d a x t) ∧ ∀ n e, Rd_entry_d n e E → Ch_capture_d e x := by
    simp only [test,schema_eval,Formula.satisfies_conj_iff,Formula.satisfies_cardinalLessOrEqual_iff I Z.1,
      Formula.satisfies_existsMem_iff,ch_hit_sat_l,Formula.satisfies_forall_iff,Formula.satisfies_imp_iff,
      rd_entry0_sat_l Z.1,ch_capture_sat_l,Definitional.Term.eval_weaken]
    rfl
  obtain ⟨P,power⟩ := ZF.exists_powerSet Z U
  obtain ⟨c,sep⟩ := ZF.separation_exists_d Z test ρ P
  have law x : M.mem x c ↔ M.MemberSubset x U ∧ M.CardinalLessOrEqual I x ω ∧
      (∃ t, M.mem t a ∧ Ch_hit_d a x t) ∧ ∀ n e, Rd_entry_d n e E → Ch_capture_d e x :=
    (sep x).trans (and_congr (power x) (sat x))
  have meets f₀ (test₀ : M.IsSetFunctionFromTo I f₀ T U) : ∃ x, M.mem x c ∧ Fs_closed_d I ω f₀ x := by
    let p : Fin 9 → M.Domain := fun i => [ω,κ,K,E,F,L,G,Xa,f₀].get i
    obtain ⟨B,finite,params⟩ := ZF.finite_params_l I Z hw p
    obtain ⟨χ,H,reg,above,hered,bH⟩ := ZFC.h_cover_l I zC hw B
    have trans := ZF.h_transitive_l I Z hered
    have inB i : M.mem (p i) B := (params (p i)).mpr ⟨i,rfl⟩
    obtain ⟨m,R,base,relH⟩ := smdl_membership_l I Z ⟨ω,trans B bH ω (inB 0)⟩
    obtain ⟨X,d,Q',sx,ex,bX,countX,t,ta,traceA⟩ := ch_stationary_initial_l I zC hw base
      (trans B bH) (ZF.finite_countable_l I Z hw finite)
      (trans Xa (trans B bH Xa (inB 7))) ⟨statA,a₀.2⟩
    obtain ⟨Y,elem,countY,keep,capture⟩ := ct_fixed_capture_l zC hw limκ rankK pow ⟨model,rel⟩ skolem
      ef ff' ready reg above hered ⟨m,R,d,Q',⟨base,relH⟩,sx,ex⟩ countX
      (Fin.cases (bX _ (inB 0)) (Fin.cases (bX _ (inB 1)) (Fin.cases (bX _ (inB 2))
        (Fin.cases (bX _ (inB 3)) (Fin.cases (bX _ (inB 4)) (Fin.cases (bX _ (inB 5))
          (Fin.cases (bX _ (inB 6)) (fun i => Fin.elim0 i))))))))
    obtain ⟨n,R',e,T',modelY,subY,elemY⟩ := elem
    obtain ⟨x,trace⟩ := sp_inter_exists_l (ZF.modelsKP Z) U Y
    have xy : M.MemberSubset x Y := fun v h => ((trace v).mp h).1
    have xu : M.MemberSubset x U := fun v h => ((trace v).mp h).2
    obtain ⟨j,hj⟩ := countY
    obtain ⟨k,hk⟩ := ZF.exists_inclusionInjection Z I xy
    have count := ZF.exists_compositionInjection Z I hk hj
    have hit := ch_hit_of_trace_l ua traceA
    have hit' : Ch_hit_d a x t := ⟨fun v hv => (trace v).mpr ⟨keep.1 v (hit.1 v hv),
      low v (trK Xa xaK v ((ua v).mpr (hit.2.1 v hv)))⟩,hit.2.1,fun z hz v hv hx =>
      hit.2.2 z hz v hv ((keep.2 Xa xaK (bX Xa (inB 7)) v ((ua v).mpr ⟨z,hz,hv⟩)).mp (xy v hx))⟩
    have reads i e (ie : Rd_entry_d i e E) : Ch_capture_d e x := by
      obtain ⟨f,_,if₀⟩ := ff'.2.2 i (ef.input_mem_of_pairMember ie)
      obtain ⟨b,be,bY,t,bt,h⟩ := capture i e ie
      have bK := (ready i e f ie if₀).2.1 b be
      exact ⟨b,be,(trace b).mpr ⟨bY,low b bK⟩,t,bt,fun v hv => (trace v).mpr ⟨h.1 v hv,
        low v (trK t (trK b bK t bt) v hv)⟩,h.2.1,fun z hz v hv hx => h.2.2 z hz v hv (xy v hx)⟩
    exact ⟨x,(law x).mpr ⟨xu,count,⟨t,ta,hit'⟩,reads⟩,
      mh_trace_closed_l zC hw reg above hered modelY subY elemY (keep.1 _ (bX _ (inB 8)))
        (fn0_of_function_l (ZF.modelsKP Z) test₀) trace⟩
  obtain ⟨v,constant,_⟩ := ZF.exists_constantFunction Z I (source := T) ((pow K).mpr (fun _ h => h))
  obtain ⟨x,hx,_⟩ := meets v constant
  have stat : Fs_stationary_d I ω U T c := ⟨space,fun x hx => ((law x).mp hx).1,⟨x,hx⟩,meets⟩
  have uc := stat.union_l I Z hw
  have hvU := v_power_mem_l I rank limδ (ZF.v_mem_l I Z rankK rank hκ) pow
  have cv := v_subset_mem_l I rank (v_power_mem_l I rank limδ hvU power)
    (fun x hx => (power x).mpr ((law x).mp hx).1)
  have below : Ft_le_d c a := ⟨U,Xa,uc,ua,fun v hv => low v (trK Xa xaK v hv),fun x hx => by
    obtain ⟨t,ta,hit⟩ := ((law x).mp hx).2.2.1
    exact ⟨t,ta,fun v => ⟨fun hv => ⟨hit.1 v hv,(ua v).mpr (hit.2.1 v hv)⟩,fun ⟨vx,vu⟩ => by
      obtain ⟨z,za,vz⟩ := (ua v).mp vu
      exact hit.2.2 z za v vz vx⟩⟩⟩
  exact ⟨κ,K,c,E,U,hκ,rankK,⟨⟨cv,U,T,uc,stat⟩,fun x hx => ((law x).mp hx).2.1⟩,below,uc,low,ef,
    fun n D e nd ne => ⟨cut n D e nd ne,fun x hx => ((law x).mp hx).2.2.2 n e ne⟩⟩

/-- 共同加强上的捕获条件是回归取值。实际平稳常值纤维使原反链的一项与有界项相容。 -/
private theorem ct_capture_compatible_l {ω δ κ V K U c e b : M.Domain} (hw : M.IsOmega ω)
    (rank : V_d I δ V) (rankK : V_d I κ K) (inside : M.MemberSubset e K)
    (uc : M.IsUnionOf U c) (cover : M.MemberSubset K U)
    (points : ∀ x, M.mem x c → Ch_capture_d e x) (compat : Ct_compatible_d I ω V c b)
    (legal : ∀ s, M.mem s e → Ct_cond_d I ω V s) :
    ∃ s, M.mem s e ∧ Ct_compatible_d I ω V b s := by
  obtain ⟨r,hr,rc,rb⟩ := compat
  obtain ⟨X,U',ux,uu,sub,trace⟩ := rc
  have eq := uu.eq Z.1 uc
  subst U'
  obtain ⟨_,Y,T,uy,stat⟩ := hr.1
  have eq := ux.eq Z.1 uy
  subst Y
  let ρ : Env M 3 := ⟨fun i => [U,c,e].get i,fun _ => e⟩
  let φ : BinarySchema 3 := {
    code := closedₛ .conj (.mem .newest (.bound 4)) (Formula.existsMem (.bound 3)
      (.conj (sp_inter_m (.bound 3) (.bound 2) .newest) (.conj (.mem (.bound 1) .newest)
        (Formula.existsMem (.bound 1) (ch_hit_m (.bound 2) (.bound 1) .newest))))) }
  have read z s : φ.denote ρ z s ↔ M.mem s e ∧ ∃ q, M.mem q c ∧ Sp_inter_d U z q ∧
      M.mem s q ∧ ∃ t, M.mem t s ∧ Ch_hit_d s q t := by
    simp only [φ,schema_eval,Formula.satisfies_conj_iff,Formula.satisfies_mem_iff,
      Formula.satisfies_existsMem_iff,sp_inter_sat_l,ch_hit_sat_l]
    rfl
  obtain ⟨f,hf,law⟩ := ZFC.uniformize_formula_l I zC φ ρ (X := r) (Y := X) (by
    intro z hz
    obtain ⟨q,hq,cap⟩ := trace z hz
    obtain ⟨s,hs,sq,t,ht,hit⟩ := points q hq
    exact ⟨s,(ux s).mpr ⟨z,hz,((cap s).mp sq).1⟩,(read z s).mpr ⟨hs,q,hq,cap,sq,t,ht,hit⟩⟩)
  have reg z s (zs : Rd_entry_d z s f) : M.mem s z := by
    obtain ⟨_,q,_,cap,sq,_,_,_⟩ := (read z s).mp (law z s zs)
    exact ((cap s).mp sq).1
  obtain ⟨s,B,_,statB,fiber⟩ := fs_normal_l I zC hw stat hf reg
  have br : M.MemberSubset B r := fun z hz => ((fiber z).mp hz).1
  obtain ⟨Bcond,Br⟩ := ft_stationary_refine_l I Z hw rank hr.1 ux br statB
  obtain ⟨z,hz⟩ := statB.2.2.1
  have se := ((read z s).mp (law z s ((fiber z).mp hz).2)).1
  obtain ⟨_,Xs,_,us,_⟩ := (legal s se).1
  have xsK := ft_support_rank_l I Z rankK (inside s se) us
  have xsU : M.MemberSubset Xs U := fun x hx => cover x (v_transitive_l I rankK Xs xsK x hx)
  refine ⟨s,se,B,⟨Bcond,fun z hz => hr.2 z (br z hz)⟩,ft_le_trans_l Z.1 Br rb,?_⟩
  refine ⟨X,Xs,statB.union_l I Z hw,us,fun x hx => sub x (xsU x hx),fun z hz => ?_⟩
  obtain ⟨_,q,_,cap,_,t,ht,hit⟩ := (read z s).mp (law z s ((fiber z).mp hz).2)
  exact ⟨t,ht,fun x => ⟨fun hx => ⟨((cap x).mp (hit.1 x hx)).1,(us x).mpr (hit.2.1 x hx)⟩,
    fun ⟨xz,xs⟩ => by
      obtain ⟨v,hv,hx⟩ := (us x).mp xs
      exact hit.2.2 v hv x hx ((cap x).mpr ⟨xz,xsU x xs⟩)⟩⟩

/-- ST10：同一加强、同一秩界控制整列极大反链的所有相容成员。 -/
theorem ct_woodin_antichains_l {ω δ V P R F A a : M.Domain} (hw : M.IsOmega ω)
    (woodin : Woodin_d I δ) (rank : V_d I δ V) (carrier : Ct_carrier_d I ω V P)
    (order : ∀ b c, Entry_d M b c R ↔ M.mem b P ∧ M.mem c P ∧ Ft_le_d b c)
    (ha : M.mem a P) (fn : M.IsSetFunctionFromTo I F ω A)
    (maximal : ∀ n D, Rd_entry_d n D F → Max_antichain_d M P R P D) :
    ∃ κ K c, M.mem κ δ ∧ V_d I κ K ∧ M.mem c P ∧ Entry_d M c a R ∧
      ∀ n D b, Rd_entry_d n D F → M.mem b D → Cmp_d M P R P c b → M.mem b K := by
  have nz x (hx : M.mem x P) : x ≠ P := fun eq => KP.mem_irrefl_d (ZF.modelsKP Z) P (eq ▸ hx)
  have predense n D (nD : Rd_entry_d n D F) : Ct_predense_d I ω V D := by
    intro b hb
    have bP := (carrier b).mpr hb
    obtain ⟨s,hs,r,hr,rs⟩ := (maximal n D nD).2 b bP (nz b bP)
    exact ⟨s,hs,(carrier s).mp ((maximal n D nD).1.1 s hs).1,r,(carrier r).mp hr.1,
      ((order r b).mp hr.2.2).2.2,((order r s).mp rs).2.2⟩
  obtain ⟨κ,K,c,E,U,hκ,rK,hc,ca,uc,cover,ef,points⟩ :=
    ct_woodin_capture_l zC hw woodin rank ((carrier a).mp ha) fn predense
  have cP := (carrier c).mpr hc
  refine ⟨κ,K,c,hκ,rK,cP,(order c a).mpr ⟨cP,ha,ca⟩,fun n D b nD hb compat => ?_⟩
  obtain ⟨e,_,ne⟩ := ef.2.2 n (fn.input_mem_of_pairMember nD)
  obtain ⟨cut,captures⟩ := points n D e nD ne
  obtain ⟨r,hr,rb⟩ := compat
  have common : Ct_compatible_d I ω V c b := ⟨r,(carrier r).mp hr.1,
    ((order r c).mp hr.2.2).2.2,((order r b).mp rb).2.2⟩
  have legal s (hs : M.mem s e) := (carrier s).mp ((maximal n D nD).1.1 s ((cut s).mp hs).2).1
  obtain ⟨s,hs,t,tcond,tb,ts⟩ := ct_capture_compatible_l zC hw rank rK (fun s hs => ((cut s).mp hs).1)
    uc cover captures common legal
  have ht := (carrier t).mpr tcond
  have bP := ((maximal n D nD).1.1 b hb).1
  have sD := ((cut s).mp hs).2
  have sP := ((maximal n D nD).1.1 s sD).1
  have eq := (maximal n D nD).1.2 b s hb sD
    ⟨t,⟨ht,nz t ht,(order t b).mpr ⟨ht,bP,tb⟩⟩,(order t s).mpr ⟨ht,sP,ts⟩⟩
  exact eq.symm ▸ ((cut s).mp hs).1

/-- 捕获判据由地面分离得到实际稠密集，故原泛型命中一个同时捕获条件。 -/
theorem ct_generic_capture_l {ω δ V P R F A a : M.Domain} (hw : M.IsOmega ω)
    (woodin : Woodin_d I δ) (rank : V_d I δ V) (carrier : Ct_carrier_d I ω V P)
    (order : ∀ b c, Entry_d M b c R ↔ M.mem b P ∧ M.mem c P ∧ Ft_le_d b c)
    {G : M.Domain → Prop} (generic : Generic_d M P R P G) (ga : G a)
    (fn : M.IsSetFunctionFromTo I F ω A)
    (predense : ∀ n D, Rd_entry_d n D F → Ct_predense_d I ω V D) :
    ∃ κ K c E U, M.mem κ δ ∧ V_d I κ K ∧ G c ∧ Ft_le_d c a ∧ M.IsUnionOf U c ∧
      M.MemberSubset K U ∧ M.IsSetFunctionFromTo I E ω U ∧
      ∀ n D e, Rd_entry_d n D F → Rd_entry_d n e E → Sp_inter_d D K e ∧ ∀ x, M.mem x c → Ch_capture_d e x := by
  let φ : UnarySchema 4 := { code := closedₛ set[5] ⟪⌜ft_le_m⌝ₚ(⌜(.newest : Term 5)⌝ₛ,⌜(.bound 4 : Term 5)⌝ₛ) ∧ (∃ κ K E U,
    κ ∈ ⌜(.bound 1 : Term 5)⌝ₛ ∧ ⌜(v_m kpair_convention_l)⌝ₚ(κ,K) ∧
    ⌜Formula.isUnion⌝ₚ(U,⌜(.newest : Term 5)⌝ₛ) ∧ ⌜Formula.subset⌝ₚ(K,U) ∧
    ⌜(Formula.isFunctionFromTo kpair_convention_l)⌝ₚ(E,⌜(.bound 2 : Term 5)⌝ₛ,U) ∧
    (∀ n D e, ⌜rd_entry0_m⌝ₚ(n,D,⌜(.bound 3 : Term 5)⌝ₛ) → ⌜rd_entry0_m⌝ₚ(n,e,E) →
      ⌜sp_inter_m⌝ₚ(D,K,e) ∧ (∀ x ∈ ⌜(.newest : Term 5)⌝ₛ, ⌜ch_capture_m⌝ₚ(e,x))))⟫ }
  let ρ : Env M 4 := ⟨fun i => [δ,ω,F,a].get i,fun _ => a⟩
  have sat c : φ.denote ρ c ↔ Ft_le_d c a ∧ ∃ κ K E U, M.mem κ δ ∧ V_d I κ K ∧ M.IsUnionOf U c ∧
      M.MemberSubset K U ∧ M.IsSetFunctionFromTo I E ω U ∧
      ∀ n D e, Rd_entry_d n D F → Rd_entry_d n e E → Sp_inter_d D K e ∧ ∀ x, M.mem x c → Ch_capture_d e x := by
    simp only [φ,schema_eval,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,Formula.satisfies_mem_iff,
      v_sat_l I Z.1,Formula.satisfies_isUnion_iff,Formula.satisfies_subset_iff,Formula.satisfies_isFunctionFromTo_iff I Z.1,
      Formula.satisfies_forall_iff,Formula.satisfies_imp_iff,Formula.satisfies_forallMem_iff,rd_entry0_sat_l Z.1,
      sp_inter_sat_l,ch_capture_sat_l,ft_le_sat_l,Definitional.Term.eval_weaken]
    rfl
  obtain ⟨B,sep⟩ := ZF.separation_exists_d Z φ ρ P
  obtain ⟨c,gc,cb⟩ := generic.meets a ga B (by
    intro b hb
    obtain ⟨κ,K,c,E,U,hκ,rK,hc,cb,uc,cover,ef,points⟩ :=
      ct_woodin_capture_l zC hw woodin rank ((carrier b).mp hb.1) fn predense
    have cp := (carrier c).mpr hc
    exact ⟨c,⟨cp,fun eq => KP.mem_irrefl_d (ZF.modelsKP Z) P (eq ▸ cp),(order c b).mpr ⟨cp,hb.1,cb⟩⟩,
      (sep c).mpr ⟨cp,(sat c).mpr ⟨ft_le_trans_l Z.1 cb ((order b a).mp hb.2.2).2.2,
        κ,K,E,U,hκ,rK,uc,cover,ef,points⟩⟩⟩)
  obtain ⟨ca,κ,K,E,U,hκ,rK,uc,cover,ef,points⟩ := (sat c).mp ((sep c).mp cb).2
  exact ⟨κ,K,c,E,U,hκ,rK,gc,ca,uc,cover,ef,points⟩

end YesMetaZFC.SetTheory.Stationary
