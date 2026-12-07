import YesMetaZFC.SetTheory.Pmax.Closure.CriticalSharpCanonicalClub
import YesMetaZFC.SetTheory.Pmax.Closure.CriticalSharpClub
import YesMetaZFC.SetTheory.Pmax.Condition.ScheduledHistory

section _merged_0_CriticalPairedSchedule
/-! # 同一原根的临界点配对及限制后的平稳调度 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Relative LargeCardinal Ideal Stationary Descriptive
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "K" => ZF.modelsKP (ZFC.models_zf_l CM)
local_alias "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))

variable (z : M.Models ZF) in
private set_predicate Cl_sched_inter_d / cl_sched_inter_m (i A S D) in M using z.1 :=
  ⟪∃ B, rd_entry0_sat_l(i,B,S) ∧ ∀ x, x ∈ A ↔ x ∈ B ∧ x ∈ D⟫

/-- 一次实际函数收集把每片 Ulam 平稳集和同一个俱乐部相交，保留全任务域。 -/
theorem cl_ulam_restrict_l {ω Ω J D : M.Domain} (hw : M.IsOmega ω)
    (hΩ : M.IsHartogsNumber I Ω ω) (ns : Ns_ideal_d Ω J) (club : Oc_club_d Ω D) :
    ∃ L P S, M.IsCartesianProduct I L Ω ω ∧ M.IsPowerSetOf P Ω ∧ Fn0_d L P S ∧
      (∀ i A, Rd_entry_d i A S → Oc_stationary_d Ω A ∧ M.MemberSubset A D) ∧
      ∀ i j A B, Rd_entry_d i A S → Rd_entry_d j B S → i ≠ j → ∀ x, M.mem x A → ¬ M.mem x B := by
  have wΩ := cl_omega_below_hartogs_l K hw hΩ
  have reg := ZFC.hartogs_regular_l I CM hw ⟨ZF.omega_cardinal_l I Z hw,
    ZF.exists_inclusionInjection Z I (fun _ h => h)⟩ hΩ
  obtain_dep ⟨L,P,F,prod,pow,fn,stat,dis⟩ := co_ulam_schedule_l CM hw wΩ hΩ ns
  let φ : BinarySchema 2 := {code := closedₛ cl_sched_inter_m (.bound 1) .newest (.bound 2) (.bound 3)}
  let ρ : Env M 2 := ⟨Fin.cases F (fun _ => D),fun _ => D⟩
  have sat i A : φ.denote ρ i A ↔ Cl_sched_inter_d i A F D := readₛ cl_sched_inter_sat_l Z ((ρ.push i).push A) ..
  obtain_dep ⟨S,sf,sread⟩ := ZF.exists_setFunctionFromTo_of_denote Z I φ ρ (source := L) (target := P)
    (fun i hi => by
      obtain_dep ⟨B,_,iB⟩ := fn.2.1 i hi
      obtain_dep ⟨A,hA⟩ := KP.intersection_exists_d K B D
      exact ⟨A,(sat i A).mpr ⟨B,iB,hA⟩⟩)
    (fun i _ A B hA hB => by
      obtain_dep ⟨X,ix,hx⟩ := (sat i A).mp hA
      obtain_dep ⟨Y,iy,hy⟩ := (sat i B).mp hB
      have eq := (fn0_function_l K fn).1.2 i X Y ix iy
      exact Z.1.eq_of_same_members A B (fun x => (hx x).trans ((eq.symm ▸ hy) x).symm))
    (fun i A _ hA => by
      obtain_dep ⟨B,iB,hB⟩ := (sat i A).mp hA
      exact (pow A).mpr (fun x hx => (stat i B iB).1 x ((hB x).mp hx).1))
  have read i A (ia : Rd_entry_d i A S) := (sat i A).mp ((sread i A).mp ia).2
  refine_pack ⟨L,P,S,prod,pow,fn0_of_function_l K sf,?_,?_⟩
  · intro i A ia
    obtain_dep ⟨B,iB,hA⟩ := read i A ia
    have st := stat i B iB
    refine ⟨⟨fun x hx => st.1 x ((hA x).mp hx).1,?_⟩,fun x hx => ((hA x).mp hx).2⟩
    intro E ec
    obtain_dep ⟨H,hc,hr⟩ := oc_inter_club_l I Z hw wΩ reg club ec
    obtain_dep ⟨x,hx,hh⟩ := st.2 H hc
    exact ⟨x,(hA x).mpr ⟨hx,((hr x).mp hh).1⟩,((hr x).mp hh).2⟩
  · intro i j A B ia jb ne x xA xB
    obtain_dep ⟨U,iu,readA⟩ := read i A ia
    obtain_dep ⟨W,jw,readB⟩ := read j B jb
    exact dis i j U W iu jw ne x ((readA x).mp xA).1 ((readB x).mp xB).1

/-- 原根、(E1) 的规范双射和两个调度集来自同一个实际不可分辨元枚举。
    后继阶段的旧伙伴由实际逆函数唯一读出。 -/
theorem cl_root_paired_schedule_l {ω Ω z c X R κ J P m NS : M.Domain}
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (hΩ : M.IsHartogsNumber I Ω ω)
    (zero : ∀ x, ¬ M.mem x z) (meas : Measurable_d I m) (ns : Ns_ideal_d Ω NS)
    (root : Co_row_d Z ω c X R κ J P) (size : M.CardinalLessOrEqual I X ω)
    (iter : Co_iterable_d Z ω Ω z c κ J) :
    ∃ x B S Δ j C γ π D E F g L W A,
      Rc_read_d I ω x c ∧ Cr_long_d CM ω B (fun a => M.mem a Δ) ∧
      M.IsNormalOrdinalSequence I j m ∧ M.IsOrdinal γ ∧ M.IsSetBijectionFromTo I π Ω γ ∧
      Oc_club_d Ω C ∧ Oc_club_d Ω D ∧ Cl_e1_club_d Ω C γ π ∧
      (∀ a, M.mem a D ↔ M.mem a Ω ∧ Oc_acc_d C a) ∧
      M.IsSetBijectionFromTo I F D E ∧ M.IsSetBijectionFromTo I g E D ∧
      (∀ a b, Rd_entry_d a b F ↔ Rd_entry_d b a g) ∧
      (∀ a b, Rd_entry_d a b F ↔ M.mem a D ∧ Cl_ind_next_d C a b) ∧
      (∀ b, M.mem b E → ¬ M.mem b D) ∧
      M.MemberSubset D C ∧ M.MemberSubset E C ∧
      (∀ a, M.mem a C → Cl_root_point_d CM ω z c κ J S a) ∧
      M.IsCartesianProduct I L Ω ω ∧ M.IsPowerSetOf W Ω ∧ Fn0_d L W A ∧
      (∀ i U, Rd_entry_d i U A → Oc_stationary_d Ω U ∧ M.MemberSubset U D) ∧
      ∀ i j U V, Rd_entry_d i U A → Rd_entry_d j V A → i ≠ j → ∀ a, M.mem a U → ¬ M.mem a V := by
  obtain_dep ⟨x,B,S,code,single,tc,smallS⟩ := cl_root_real_seed_l CM hw root.transitive root.model.1 size
  obtain_dep ⟨Δ,K₀,j,θ,γ,π,C,long,_,jb,normal,kclub,ΩΩ,succ,θγ,Ωγ,πb,club,Cread,e1,levels⟩ :=
    cl_real_canonical_club_l CM wf hw hΩ (rc_read_binary_l Z code) single tc meas
  have wΩ := cl_omega_below_hartogs_l K hw hΩ
  have reg := ZFC.hartogs_regular_l I CM hw ⟨ZF.omega_cardinal_l I Z hw,
    ZF.exists_inclusionInjection Z I (fun _ h => h)⟩ hΩ
  obtain_dep ⟨f,ff,fr⟩ := cl_ind_next_graph_l Z hΩ.1 club
  obtain_dep ⟨D,dc,dr,dC,apart⟩ := cl_ind_schedule_club_l Z hw wΩ reg club ff (fun i a h => ((fr i a).mp h).2)
  obtain_dep ⟨F,fs⟩ := ZF.exists_restriction Z I f D
  have Ff := fs.isSetFunctionFromTo (fn0_function_l K ff) dc.1.1
  obtain_dep ⟨E,er⟩ := ZF.exists_range_of_setFunction Z I Ff.1 Ff.2.1
  have pair a b : Rd_entry_d a b F ↔ M.mem a D ∧ Cl_ind_next_d C a b := by
    exact (fs.2 a b).trans (and_congr_right fun ha => (fr a b).trans (and_iff_right (dc.1.1 a ha)))
  have inj a d b (ab : Rd_entry_d a b F) (db : Rd_entry_d d b F) : a = d := by
    obtain_dep ⟨ad,h⟩ := (pair a b).mp ab
    obtain_dep ⟨dd,k⟩ := (pair d b).mp db
    rcases hΩ.1.wellOrder.linear.compare a (dc.1.1 a ad) d (dc.1.1 d dd) with eq | ad | da
    · exact Z.1.eq_of_same_members a d eq
    · exact (h.2.2 d k.2.1 (dC d dd) ad).elim
    · exact (k.2.2 a h.2.1 (dC a ((pair a b).mp ab).1) da).elim
  have fb : M.IsSetBijectionFromTo I F D E :=
    ⟨⟨⟨Ff.1,Ff.2.1,fun a ha => (Ff.2.2 a ha).imp fun b hb => ⟨(er b).mpr ⟨a,hb.2⟩,hb.2⟩⟩,inj⟩,
      fun b hb => ((er b).mp hb).imp fun a ab => ⟨Ff.input_mem_of_pairMember ab,ab⟩⟩
  obtain_dep ⟨g,gb,gs⟩ := ZF.exists_inverseBijectionWithPairs Z I fb
  obtain_dep ⟨L,W,A,prod,pow,af,stat,dis⟩ := cl_ulam_restrict_l CM hw hΩ ns dc
  have oγ := normal.1.1.2 θ (jb.1.1.input_mem_of_pairMember θγ) γ θγ
  refine_pack ⟨x,B,S,Δ,j,C,γ,π,D,E,F,g,L,W,A,code,long,normal,oγ,πb,club,dc,e1,dr,fb,gb,fun a b => (gs b a).symm,pair,?_,dC,?_,?_,
    prod,pow,af,stat,dis⟩
  · intro b be
    obtain_dep ⟨a,ad,ab⟩ := fb.2 b be
    exact apart a b ad ((fs.2 a b).mp ab).2
  · intro b be
    obtain_dep ⟨a,_,ab⟩ := fb.2 b be
    exact ((pair a b).mp ab).2.1
  · intro a ha
    obtain_dep ⟨Y,lev,cut,ny,native⟩ := levels a ((Cread a).mp ha).1
    exact cl_root_point_l CM wf hw hΩ zero root iter code tc.1 (tc.1 B tc.2.1 x ((single x).mpr rfl)) smallS
      (club.1.1 a ha) lev cut native

end YesMetaZFC.SetTheory.Pmax
end _merged_0_CriticalPairedSchedule

section _merged_1_CriticalPairedAdvance
/-! # 配对阶段实际选择正集并兑现旧滤子记录 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Ideal LargeCardinal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "K" => ZF.modelsKP (ZFC.models_zf_l CM)
local_alias "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))

variable (z : M.Models ZF) in
/-- 逆函数指出此前的阶段，两张原根箭头和两行滤子同时读取该步的成员决定。 -/
set_predicate Cl_pair_bit_d / cl_pair_bit_m (o A B g ξ G H U) in M using z.1 :=
  ⟪∀ i, rd_entry0_sat_l(ξ,i,g) → ∃ j p q V a b,
    KP.succ0_sat_l(j,i) ∧ It_map_d(G,o,i,p) ∧ It_map_d(G,o,ξ,q) ∧
    rd_entry0_sat_l(A,a,p) ∧ rd_entry0_sat_l(B,b,q) ∧ rd_entry0_sat_l(j,V,H) ∧ (a ∈ V ↔ b ∈ U)⟫

set_predicate Cl_pair_disjoint_d / cl_pair_disjoint_m (A B) in M :=
  ⟪∀ x ∈ A, ¬ x ∈ B⟫

/-- 真正的原正集泛型不能同时接受一对不相交的集合。 -/
private theorem cl_pair_filter_disjoint_l {ω c X R κ J P q U a b : M.Domain}
    (row : Co_row_d Z ω c X R κ J P) (gen : Il_pos_generic_d X R κ J q U)
    (dis : Cl_pair_disjoint_d a b) (aU : M.mem a U) (bU : M.mem b U) : False := by
  obtain_dep ⟨d,dU,da,db⟩ := gen.2.2.2.2.2.2.1 a aU b bU
  have dX := gen.2.1 d dU
  have empty x (xd : M.mem x d) : False := by
    have xX := row.transitive d dX x xd
    have x_d := (row.model.2 x d).mpr ⟨xX,dX,xd⟩
    exact dis x ((row.model.2 x a).mp (da.2.2 x xX x_d)).2.2
      ((row.model.2 x b).mp (db.2.2 x xX x_d)).2.2
  obtain_dep ⟨o,oEmpty,oJ⟩ := row.ideal.1.2.1
  have dJ := row.ideal.1.2.2.1 o ⟨d,dX⟩ oJ (fun x xd => (empty x.val ((row.model.2 x.val d).mp xd).2.2).elim)
  exact ((gen.2.2.1 d dX).mp ((gen.2.2.2.1 d dU).1)).2 dJ

/-- 在配对的后一个阶段，由旧滤子决定在两个原正集的像中选择哪一个。
    其他阶段保留 Ulam 选择。两种情况都生成同一个原后继算子的真实延长。 -/
theorem cl_paired_advance_l
    {ω Ω z c₀ X₀ R₀ κ₀ J₀ P₀ A₀ B₀ B₁ S₀ D₀ E₀ g α T Q G H E : M.Domain}
    (hw : M.IsOmega ω) (dc : Dc_d I ω) (limΩ : M.IsLimitOrdinal Ω) (hΩ : M.IsHartogsNumber I Ω ω)
    (αΩ : α = Ω ∨ M.mem α Ω) (zero : ∀ x, ¬ M.mem x z)
    (iter : Co_iterable_d Z ω Ω z c₀ κ₀ J₀) (root : Co_row_d Z ω c₀ X₀ R₀ κ₀ J₀ P₀)
    (aX : M.mem A₀ X₀) (bX : M.mem B₀ X₀) (b'X : M.mem B₁ X₀)
    (bpos : Id_pos_d κ₀ J₀ B₀) (b'pos : Id_pos_d κ₀ J₀ B₁) (disB : Cl_pair_disjoint_d B₀ B₁)
    (gf : M.IsSetFunctionFromTo I g E₀ D₀) (earlier : ∀ i j, Rd_entry_d j i g → M.mem i j)
    (apart : ∀ i, M.mem i E₀ → ¬ M.mem i D₀)
    (kept : ∀ t U, Rd_entry_d t U S₀ → M.MemberSubset U D₀)
    (dis : ∀ p q C D, Rd_entry_d p C S₀ → Rd_entry_d q D S₀ → p ≠ q → ∀ a, M.mem a C → ¬ M.mem a D)
    {S : M.Domain} (points : ∀ a, M.mem a E₀ → Cl_root_point_d CM ω z c₀ κ₀ J₀ S a)
    (hist : Co_history_d Z ω Ω z c₀ κ₀ J₀ S₀ α T Q G H E) :
    ∃ β T' Q' G' H' E', M.SuccessorOf β α ∧ Co_history_d Z ω Ω z c₀ κ₀ J₀ S₀ β T' Q' G' H' E' ∧
      Co_keeps_d α Q G H E Q' G' H' E' ∧
      ∀ ξ, M.SuccessorOf α ξ → ∃ U, Rd_entry_d α U H' ∧ Cl_pair_bit_d z A₀ B₀ g ξ G' H' U := by
  classical
  have old := hist
  obtain_dep ⟨diag,lin,zc,stage,ef,eb,hi,steps,limits,_⟩ := old
  have rows i (ia : M.mem i α) : ∃ d Y R, Rd_entry_d i d Q ∧ M.TransitiveSet Y ∧ Smem_d I d Y R := by
    obtain_dep ⟨d,Y,R,id,tr,src,_⟩ := stage i ia
    exact_pack ⟨d,Y,R,id,tr,src⟩
  have trans : Co_trans_history_d Z ω z c₀ κ₀ J₀ α T Q G H := ⟨diag,lin,zc,rows,steps,limits,hi⟩
  have enums i e (ie : Rd_entry_d i e E) : M.IsSetFunction I e := by
    obtain ⟨iα,iΩ⟩ := eb i e ie
    obtain_dep ⟨_,_,_,_,_,_,only⟩ := stage i iα
    obtain_dep ⟨_,f,if',fn,_⟩ := co_enum_read_l Z (only iΩ)
    exact ef.2 i f e if' ie ▸ fn.1
  let policy (ξ p _ _ A : M.Domain) := ∀ i, Rd_entry_d ξ i g → ∃ j q V a b n,
    M.SuccessorOf j i ∧ M.mem j α ∧ It_map_d G z i q ∧ Rd_entry_d A₀ a q ∧
    Rd_entry_d B₀ b p ∧ Rd_entry_d B₁ n p ∧ Rd_entry_d j V H ∧ Cl_pair_disjoint_d b n ∧
    (M.mem a V ∧ A = b ∨ ¬ M.mem a V ∧ A = n)
  obtain_dep ⟨β,T',Q',G',H',E',hβ,new,keep,chosen⟩ := co_scheduled_advance_seed_l CM (policy := policy)
    hw dc limΩ hΩ αΩ zero iter root hist (by
      intro ξ d X R p k J P hα ξd zp kk jJ row
      by_cases next : ∃ i, Rd_entry_d ξ i g
      · obtain ⟨i,ξi⟩ := next
        have eξ := gf.input_mem_of_pairMember ξi
        have ξα := hα.predecessor_mem
        have iξ := earlier i ξ ξi
        have iα := diag.order.ordinal.transitive ξ ξα i iξ
        have m := diag.elementary z ξ p c₀ X₀ R₀ d X R zp zc ξd root.model.1 row.model.1
        obtain_dep ⟨p',zp',kk'⟩ := (points ξ eξ).2.2.1 trans ξα
        have eq := diag.map_unique_l Z zp' zp
        have kξ := m.1.1.1.2 κ₀ k ξ kk (eq ▸ kk')
        have noReq C (req : Co_seed_request_d S₀ E G ξ k J C) : False := by
          obtain_dep ⟨_,_,i,n,t,D,e,B,q,_,tD,kD,_,_,_,_⟩ := req
          exact apart ξ eξ (kept t D tD ξ (kξ ▸ kD))
        obtain_dep ⟨j,oj,sj⟩ := KP.ordinal_successor_l K (diag.order.ordinal.mem iα)
        have ojα := ordinal_down_l K oj diag.order.ordinal (b := ξ) (fun x hx => ((sj x).mp hx).elim
          ((diag.order.ordinal.mem ξα).transitive i iξ x) (fun e => (Z.1.eq_of_same_members x i e).symm ▸ iξ)) ξα
        obtain_dep ⟨V,jV,_⟩ := steps.2 j i ojα sj
        obtain_dep ⟨q,zq⟩ := trans.root_leg_l Z zero iα
        obtain_dep ⟨d',X',R',id,_,src⟩ := rows i iα
        have mq := diag.elementary z i q c₀ X₀ R₀ d' X' R' zq zc id root.model.1 src.1
        obtain_dep ⟨a,_,Aa⟩ := mq.1.1.2.2 A₀ aX
        obtain_dep ⟨b,bX',Bb⟩ := m.1.1.2.2 B₀ bX
        obtain_dep ⟨n,nX',Bn⟩ := m.1.1.2.2 B₁ b'X
        have pos {B y : M.Domain} (By : Rd_entry_d B y p) (yX : M.mem y X) (h : Id_pos_d κ₀ J₀ B) :
            M.mem y P ∧ ¬ M.mem y J :=
          ⟨(row.power y).mpr ⟨yX,(m.subset_l Z hw root.transitive row.transitive root.model row.model By kk).mp h.1⟩,
          fun hy => h.2 ((m.member_l I Z hw root.model row.model By jJ).mpr hy)⟩
        let φ := cl_pair_disjoint_m (.bound (0 : Fin 2)) (.bound 1)
        let ρ : Env M 2 := ⟨Fin.cases B₀ (fun _ => B₁),fun _ => B₀⟩
        let τ : Env M 2 := ⟨Fin.cases b (fun _ => n),fun _ => b⟩
        have dis' := (cl_pair_disjoint_sat_l τ ..).mp ((smap_delta_l I Z hw root.transitive row.transitive
          root.model row.model m φ (cl_pair_disjoint_m_freeClosed _ _ rfl rfl) (.forallMem _ (.neg (.mem ..)))
          ρ τ (Fin.cases Bb fun _ => Bn)).mp ((cl_pair_disjoint_sat_l ρ ..).mpr disB))
        have captured {L : M.Domain} (h : M.mem a V ∧ L = b ∨ ¬ M.mem a V ∧ L = n) : policy ξ p k J L := by
          intro i' hit
          have eq := gf.1.2 ξ i i' ξi hit
          exact_pack ⟨j,q,V,a,b,n,eq ▸ sj,ojα,eq ▸ zq,Aa,Bb,Bn,jV,dis',h⟩
        by_cases h : M.mem a V
        · exact ⟨b,(pos Bb bX' bpos).1,(pos Bb bX' bpos).2,fun C req => (noReq C req).elim,captured (Or.inl ⟨h,rfl⟩)⟩
        · exact ⟨n,(pos Bn nX' b'pos).1,(pos Bn nX' b'pos).2,fun C req => (noReq C req).elim,captured (Or.inr ⟨h,rfl⟩)⟩
      · obtain_dep ⟨A,_,AP,nJ,only⟩ := co_seed_selection_l Z diag ξd row.model.1 row.power row.kappa_mem
          (row.proper_l Z) ef enums dis
        exact ⟨A,AP,nJ,only,fun i h => (next ⟨i,h⟩).elim⟩)
  refine_pack ⟨β,T',Q',G',H',E',hβ,new,keep,?_⟩
  intro ξ hα
  obtain_dep ⟨p,k,J,A,U,zp,kk,jJ,αU,AU,decision⟩ := chosen ξ hα
  refine ⟨U,αU,?_⟩
  intro i gi
  obtain_dep ⟨j,q,V,a,b,n,ji,jα,zq,Aa,Bb,Bn,jV,bd,sign⟩ := decision i gi
  have ξα := hα.predecessor_mem
  have iα := diag.order.ordinal.transitive ξ ξα i (earlier i ξ gi)
  obtain_dep ⟨d,X,R,ξd,tr,src⟩ := rows ξ ξα
  have m := diag.elementary z ξ p c₀ X₀ R₀ d X R zp zc ξd root.model.1 src.1
  obtain_dep ⟨k',J',P,kk',jJ',_,row⟩ := root.image_l Z hw tr src m
  have kEq := m.1.1.1.2 κ₀ k' k kk' kk
  have jEq := m.1.1.1.2 J₀ J' J jJ' jJ
  subst k' J'
  obtain_dep ⟨diag',lin',_,stage',_,_,_,steps',_,_⟩ := new
  obtain_dep ⟨d',Y,R',αd',_,src',_⟩ := stage' α hβ.predecessor_mem
  obtain ⟨f,ξf⟩ := diag'.map_l Z (lin' ξ α hβ.predecessor_mem ξα)
  obtain_dep ⟨V',αV',archive⟩ := steps'.2 α ξ hβ.predecessor_mem hα
  have eq := steps'.1.2 α V' U αV' αU
  have leg := archive p k J d X R d' Y R' f ((keep.2.1 z ξ p ξα).mpr zp) kk jJ
    ((keep.1 ξ ξα d).mpr ξd) src.1 αd' src'.1 ξf
  obtain_dep ⟨q₀,_,_,_,_,_,_,_,_,_,_,_,filter,_⟩ := leg
  have both : M.mem a V ↔ M.mem b U := by
    rcases sign with ⟨ha,Ae⟩ | ⟨na,Ae⟩
    · exact ⟨fun _ => Ae ▸ AU,fun _ => ha⟩
    · exact ⟨fun h => (na h).elim,fun h => (cl_pair_filter_disjoint_l CM row (eq ▸ filter) bd h (Ae ▸ AU)).elim⟩
  exact_pack ⟨j,q,p,V,a,b,ji,(keep.2.1 z i q iα).mpr zq,(keep.2.1 z ξ p ξα).mpr zp,
    Aa,Bb,(keep.2.2.1 j jα V).mpr jV,both⟩

end YesMetaZFC.SetTheory.Pmax
end _merged_1_CriticalPairedAdvance
