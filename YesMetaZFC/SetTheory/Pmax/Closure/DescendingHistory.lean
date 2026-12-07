import YesMetaZFC.SetTheory.Pmax.Closure.PrefixArchive
import YesMetaZFC.SetTheory.Pmax.Closure.PrefixEndpoint
import YesMetaZFC.Model.SetTheory.Nonstandard.StandardCut
import YesMetaZFC.SetTheory.KP.Iteration

/-! # 原严格下降链的完整普通迭代 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

theorem cl_condition_parameter_subset_l (W : M.Models ZF) {ω Ω z q : M.Domain}
    (R : Co_pmax_condition_d W ω Ω z q) : M.MemberSubset R.a.val R.k.val := by
  let I₀ := kp_pair_l (ZF.modelsKP W)
  obtain_dep ⟨_,h⟩ := R.parameter
  intro x xa
  let u : (smdl_structure_l I₀ (R := R.R) R.src.1.2.1).Domain := ⟨x,R.transitive R.a.val R.a.property x xa⟩
  exact (smem_member_l I₀ R.src.1 R.src.2 u R.k).mp (h.1 u ((smem_member_l I₀ R.src.1 R.src.2 u R.a).mpr xa))

/-- 原严格加强在旧第一不可数序数以下保持参数的每个取值。 -/
theorem cl_strength_parameter_trace_l {ω Ω z p q : M.Domain}
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (zero : ∀ x, ¬ M.mem x z)
    (P : Co_pmax_condition_d Z ω Ω z p) (Q : Co_pmax_condition_d Z ω Ω z q) (pq : Co_pmax_lt_d Z P Q) :
    ∀ x, M.mem x P.k.val → (M.mem x P.a.val ↔ M.mem x Q.a.val) := by
  obtain_dep ⟨_,root⟩ := P.row_l Z wf hw
  obtain_dep ⟨v,av,_⟩ := cl_strength_archive_l CM wf hw zero P Q pq
  obtain_dep ⟨_,_,_,_,h,last,tip,tr,src,zj,_,aj⟩ := cl_chain_archive_read_l Z hw P Q root av
  have zα := (h.diagram.model_domain z).mpr ⟨P.c,h.first⟩
  obtain_dep ⟨e,ze⟩ := h.leg_l Z zα (.inl rfl)
  have em := h.diagram.elementary z z e P.c P.D P.R P.c P.D P.R ze h.first h.first P.src.1 P.src.1
  obtain_dep ⟨k,_,ke⟩ := em.1.1.2.2 P.k.val P.k.property
  have kp := (h.diagram.identity z e ze P.k.val k ke).symm ▸ ke
  have jm := h.diagram.elementary z Q.k.val (v 14) P.c P.D P.R (v 11) (v 12) (v 13)
    zj h.first tip P.src.1 src.1
  have fix := co_history_tail_fixed_l Z wf hw zero h.diagram h.linear h.steps h.limits
    (fun _ _ t => h.model_l Z t) root h.first h.first P.src P.transitive ze kp Q.k.val last.predecessor_mem
    (h.diagram.order.forward z Q.k.val (h.diagram.map_bound_l Z zj)) (v 14) zj
  exact fun x hx => Smap_d.member_l I Z hw P.src src jm (fix x hx) aj

/-- 从原链的实际函数图取严格尾段。其临界高度之并给出普通泛型迭代的末索引，
    所有较早的实际加强档案均逐阶段保留。 -/
theorem cl_descending_history_l {ω Ω z p E : M.Domain}
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (zero : ∀ x, ¬ M.mem x z)
    (hΩ : M.IsHartogsNumber I Ω ω) (P : Co_pmax_condition_d Z ω Ω z p)
    (chain : M.IsSetFunction I E) (dom : M.IsDomainOf I ω E)
    (upper : ∀ i q, Rd_entry_d i q E → ∃ Q : Co_pmax_condition_d Z ω Ω z q, Co_pmax_lt_d Z P Q)
    (desc : ∀ {i j q r}, M.mem i j → Rd_entry_d i q E → Rd_entry_d j r E →
      ∀ (Q : Co_pmax_condition_d Z ω Ω z q) (R : Co_pmax_condition_d Z ω Ω z r), Co_pmax_lt_d Z Q R) :
    ∃ δ α T Q G H d Y S j a, M.IsLimitOrdinal δ ∧ M.mem δ Ω ∧
      M.SuccessorOf α δ ∧ Co_trans_history_d Z ω z P.c P.k.val P.J.val α T Q G H ∧
      Rd_entry_d δ d Q ∧ M.TransitiveSet Y ∧ Smem_d I d Y S ∧ It_map_d G z δ j ∧ Rd_entry_d P.k.val δ j ∧
      Rd_entry_d P.a.val a j ∧ (∀ x, M.mem x a ↔ ∃ i q, Rd_entry_d i q E ∧
        ∃ R : Co_pmax_condition_d Z ω Ω z q, M.mem x R.a.val) ∧
      (∀ x, M.mem x δ ↔ ∃ i q, Rd_entry_d i q E ∧ ∃ R : Co_pmax_condition_d Z ω Ω z q, M.mem x R.k.val) ∧
      ∀ i q, Rd_entry_d i q E → ∀ v, Cl_chain_archive_d ω z P.c P.k.val P.J.val P.a.val q v →
        M.MemberSubset (v 1) δ ∧
        ∀ k, M.mem k (v 1) → Co_history_stage_same_d k (v 3) Q (v 4) G (v 5) H := by
  obtain_dep ⟨A,rng⟩ := rd_fun_exists_l K .range E E E
  have above q (qa : M.mem q A) : ∃ R : Co_pmax_condition_d Z ω Ω z q, Co_pmax_lt_d Z P R := by
    obtain_dep ⟨i,iq⟩ := (rng q).mp qa
    exact upper i q iq
  obtain ⟨P₀,root⟩ := P.row_l Z wf hw
  obtain_dep ⟨Q₀,qf,qd,qr⟩ := cl_chain_archive_column_l CM wf hw zero P above 3 (.inl rfl)
  obtain_dep ⟨G₀,gf,gd,gr⟩ := cl_chain_archive_column_l CM wf hw zero P above 4 (.inr (.inl rfl))
  obtain_dep ⟨H₀,hf,hd,hr⟩ := cl_chain_archive_column_l CM wf hw zero P above 5 (.inr (.inr (.inl rfl)))
  obtain_dep ⟨F,ff,fd,fr⟩ := cl_chain_archive_column_l CM wf hw zero P above 10 (.inr (.inr (.inr rfl)))
  obtain_dep ⟨C,ran⟩ := rd_fun_exists_l K .range F F F
  obtain ⟨δ,un⟩ := KP.exists_union K C
  have height {i q} (iq : Rd_entry_d i q E) (R : Co_pmax_condition_d Z ω Ω z q) : Rd_entry_d q R.k.val F := by
    obtain_dep ⟨U,pu⟩ := upper i q iq
    obtain_dep ⟨v,av,_⟩ := cl_strength_archive_l CM wf hw zero P U pu
    exact (fr q R.k.val).mpr ⟨(rng q).mpr ⟨i,iq⟩,v,av,(cl_chain_archive_read_l Z hw P R root av).2.1⟩
  have read x : M.mem x δ ↔ ∃ i q, Rd_entry_d i q E ∧ ∃ R : Co_pmax_condition_d Z ω Ω z q, M.mem x R.k.val := by
    constructor
    · intro xd
      obtain_dep ⟨a,ac,xa⟩ := (un x).mp xd
      obtain_dep ⟨q,qa⟩ := (ran a).mp ac
      obtain_dep ⟨qA,v,av,e⟩ := (fr q a).mp qa
      obtain_dep ⟨i,iq⟩ := (rng q).mp qA
      obtain_dep ⟨R,_⟩ := upper i q iq
      exact ⟨i,q,iq,R,((cl_chain_archive_read_l Z hw P R root av).2.1.symm.trans e) ▸ xa⟩
    · rintro ⟨i,q,iq,R,xk⟩
      exact (un x).mpr ⟨R.k.val,(ran R.k.val).mpr ⟨q,height iq R⟩,xk⟩
  have high {i q} (iq : Rd_entry_d i q E) (R : Co_pmax_condition_d Z ω Ω z q) : M.mem R.k.val δ := by
    obtain_dep ⟨j,s,jw⟩ := hw.1.2 i ((dom i).mpr ⟨q,iq⟩)
    obtain_dep ⟨r,jr⟩ := (dom j).mp jw
    obtain_dep ⟨S,_⟩ := upper j r jr
    exact (read R.k.val).mpr ⟨j,r,jr,S,co_strength_height_strict_l Z R S (desc s.predecessor_mem iq jr R S)⟩
  have bound : M.MemberSubset δ Ω := by
    intro x xd
    obtain_dep ⟨i,q,iq,R,xk⟩ := (read x).mp xd
    have ok := (cl_condition_height_l Z R).2.2.1
    exact hΩ.1.transitive _ (co_critical_countable_l Z hΩ R.transitive R.count ok R.k.property) x xk
  have oδ : M.IsOrdinal δ := Structure.IsOrdinal.of_transitive_subset hΩ.1 bound (by
    intro x xd y yx
    obtain_dep ⟨i,q,iq,R,xk⟩ := (read x).mp xd
    exact (read y).mpr ⟨i,q,iq,R,(cl_condition_height_l Z R).2.2.1.transitive x xk y yx⟩)
  have lim : M.IsLimitOrdinal δ := ⟨oδ,by
    obtain_dep ⟨i,_,iw⟩ := hw.1.1
    obtain_dep ⟨q,iq⟩ := (dom i).mp iw
    obtain_dep ⟨R,_⟩ := upper i q iq
    exact ⟨R.k.val,high iq R⟩,fun x xd => by
      obtain_dep ⟨i,q,iq,R,xk⟩ := (read x).mp xd
      exact ⟨R.k.val,high iq R,xk⟩⟩
  have below : M.mem δ Ω := by
    have ea : M.IsSetFunctionFromTo I E ω A := ⟨chain,dom,fun i hi => by
      obtain_dep ⟨q,iq⟩ := (dom i).mp hi
      exact ⟨q,(rng q).mpr ⟨i,iq⟩,iq⟩⟩
    have fa : M.IsSetFunctionFromTo I F A δ := ⟨ff,fd,fun q qa => by
      obtain_dep ⟨i,iq⟩ := (rng q).mp qa
      obtain_dep ⟨R,_⟩ := upper i q iq
      exact ⟨R.k.val,high iq R,height iq R⟩⟩
    obtain_dep ⟨D,df,dr⟩ := ZF.exists_compositionFunction Z I ea fa
    have stages {i k} (ik : Rd_entry_d i k D) :
        ∃ q, Rd_entry_d i q E ∧ ∃ R : Co_pmax_condition_d Z ω Ω z q, k = R.k.val := by
      obtain_dep ⟨_,q,iq,qk⟩ := (dr i k).mp ik
      obtain_dep ⟨R,_⟩ := upper i q iq
      exact ⟨q,iq,R,ff.2 q k R.k.val qk (height iq R)⟩
    have ord : M.IsOrdinalValuedSequence I D ω := ⟨⟨hw.isOrdinal K,df.1,df.2.1⟩,fun i _ k ik => by
      obtain_dep ⟨_,_,R,rfl⟩ := stages ik
      exact (cl_condition_height_l Z R).2.2.1⟩
    have inc : M.IsIncreasingOrdinalSequence I D ω := ⟨ord,fun i _ j _ ij k l ik jl => by
      obtain_dep ⟨q,iq,R,rfl⟩ := stages ik
      obtain_dep ⟨r,jr,S,rfl⟩ := stages jl
      exact co_strength_height_strict_l Z R S (desc ij iq jr R S)⟩
    obtain_dep ⟨B,br⟩ := rd_fun_exists_l K .range D D D
    have un' : M.IsUnionOf δ B := fun x => (read x).trans ⟨fun ⟨i,q,iq,R,xk⟩ =>
      ⟨R.k.val,(br R.k.val).mpr ⟨i,(dr i R.k.val).mpr ⟨(dom i).mpr ⟨q,iq⟩,q,iq,height iq R⟩⟩,xk⟩,
      fun ⟨k,kB,xk⟩ => by
        obtain_dep ⟨i,ik⟩ := (br k).mp kB
        obtain_dep ⟨q,iq,R,rfl⟩ := stages ik
        exact ⟨i,q,iq,R,xk⟩⟩
    rcases oδ.trichotomy Z.1 hΩ.1 (KP.difference_exists_d K) (KP.intersection_exists_d K δ Ω) with e | l | h
    · have eq := Z.1.eq_of_same_members δ Ω e
      have cofinal : M.IsCofinalOrdinalSequence I D ω Ω := eq ▸
        (show M.IsCofinalOrdinalSequence I D ω δ from ⟨lim,inc,⟨oδ,ord,B,br,un'⟩,fun _ _ _ h => df.output_mem_of_pairMember h⟩)
      obtain_dep ⟨id,hi⟩ := ZF.exists_identityBijection Z I ω
      have wΩ := (hΩ.2 ω (hw.isOrdinal K)).mpr ⟨id,hi.1⟩
      have reg := ZFC.hartogs_regular_l I CM hw ⟨ZF.omega_cardinal_l I Z hw,id,hi.1⟩ hΩ
      exact (reg.2.2 ω ⟨D,cofinal⟩).elim (fun h => (KP.mem_irrefl_d K ω (h ▸ wΩ)).elim)
        (fun h => (KP.mem_irrefl_d K Ω (hΩ.1.transitive ω wΩ Ω h)).elim)
    · exact l
    · exact (KP.mem_irrefl_d K Ω (bound Ω h)).elim
  have row {i q} (iq : Rd_entry_d i q E) (R : Co_pmax_condition_d Z ω Ω z q) {v : Fin 19 → M.Domain}
      (av : Cl_chain_archive_d ω z P.c P.k.val P.J.val P.a.val q v) :
      Cl_prefix_row_d Z ω z P.c P.k.val P.J.val δ Q₀ G₀ H₀ q (v 1) (v 2) (v 3) (v 4) (v 5) := by
    obtain_dep ⟨_,_,_,_,hist,last,_⟩ := cl_chain_archive_read_l Z hw P R root av
    have qa := (rng q).mpr ⟨i,iq⟩
    refine ⟨(qr q _).mpr ⟨qa,v,av,rfl⟩,(gr q _).mpr ⟨qa,v,av,rfl⟩,(hr q _).mpr ⟨qa,v,av,rfl⟩,?_,hist⟩
    intro k kv
    exact ((last k).mp kv).elim (oδ.transitive _ (high iq R) k)
      (fun e => (Z.1.eq_of_same_members k R.k.val e).symm ▸ high iq R)
  have rows q (qa : M.mem q A) : ∃ α T Q G H, Cl_prefix_row_d Z ω z P.c P.k.val P.J.val δ Q₀ G₀ H₀ q α T Q G H := by
    obtain_dep ⟨i,iq⟩ := (rng q).mp qa
    obtain_dep ⟨R,pr⟩ := upper i q iq
    obtain_dep ⟨v,av,_⟩ := cl_strength_archive_l CM wf hw zero P R pr
    exact_pack ⟨v 1,v 2,v 3,v 4,v 5,row iq R av⟩
  have choose {q a T Q G H} (s : Cl_prefix_row_d Z ω z P.c P.k.val P.J.val δ Q₀ G₀ H₀ q a T Q G H) :
      ∃ i, Rd_entry_d i q E ∧ ∃ R : Co_pmax_condition_d Z ω Ω z q, Co_pmax_lt_d Z P R ∧
        ∃ v, Cl_chain_archive_d ω z P.c P.k.val P.J.val P.a.val q v ∧ a = v 1 ∧ Q = v 3 ∧ G = v 4 ∧ H = v 5 := by
    obtain_dep ⟨qa,_,_,_⟩ := (qr q Q).mp s.row
    obtain_dep ⟨i,iq⟩ := (rng q).mp qa
    obtain_dep ⟨R,pr⟩ := upper i q iq
    obtain_dep ⟨v,av,_⟩ := cl_strength_archive_l CM wf hw zero P R pr
    have t := row iq R av
    have eq := qf.2 q Q (v 3) s.row t.row
    have len := Z.1.eq_of_same_members a (v 1) fun k =>
      (s.history.diagram.model_domain k).trans (eq.symm ▸ t.history.diagram.model_domain k).symm
    exact_pack ⟨i,iq,R,pr,v,av,len,eq,gf.2 q G (v 4) s.map t.map,hf.2 q H (v 5) s.filter t.filter⟩
  obtain_dep ⟨α,T,Q,G,H,d,Y,S,j,last,hist,tip,tr,src,zj,kj,keep⟩ :=
    cl_history_cofinal_end_l CM hw zero hΩ.1 (.inr below) lim P.iterable root qf gf hf qd gd hd rows
    (fun x xd => by
      obtain_dep ⟨i,q,iq,R,xk⟩ := (read x).mp xd
      obtain_dep ⟨U,pu⟩ := upper i q iq
      obtain_dep ⟨v,av,_⟩ := cl_strength_archive_l CM wf hw zero P U pu
      obtain_dep ⟨_,_,_,_,_,last,_,_,_,zj,kj,_⟩ := cl_chain_archive_read_l Z hw P R root av
      exact_pack ⟨R.k.val,q,v 1,v 2,v 3,v 4,v 5,v 14,row iq R av,last,xk,zj,kj⟩)
    (by
      intro q r a b T V Q N G F H L s t k ka kb
      obtain_dep ⟨i,iq,R,pr,v,av,av₁,av₃,av₄,av₅⟩ := choose s
      obtain_dep ⟨j,jr,S,ps,w,aw,bw₁,bw₃,bw₄,bw₅⟩ := choose t
      rcases (hw.isOrdinal K).wellOrder.linear.compare i ((dom i).mpr ⟨q,iq⟩) j ((dom j).mpr ⟨r,jr⟩) with ij | ij | ji
      · have eq := chain.2 i q r iq ((Z.1.eq_of_same_members i j ij).symm ▸ jr)
        subst r
        rw [qf.2 q Q N s.row t.row,gf.2 q G F s.map t.map,hf.2 q H L s.filter t.filter]
        exact ⟨fun _ => Iff.rfl,fun _ _ _ => Iff.rfl,fun _ => Iff.rfl⟩
      · simpa only [av₃,av₄,av₅,bw₃,bw₄,bw₅] using
          cl_chain_archive_prefix_l CM wf hw zero P R S root pr (desc ij iq jr R S) av aw k (av₁ ▸ ka)
      · have h := cl_chain_archive_prefix_l CM wf hw zero P S R root ps (desc ji jr iq S R) aw av k (bw₁ ▸ kb)
        rw [av₃,av₄,av₅,bw₃,bw₄,bw₅]
        exact ⟨fun _ => (h.model _).symm,fun _ lk _ => (h.arrows _ lk _).symm,fun _ => (h.filter _).symm⟩)
  have jm := hist.diagram.elementary z δ j P.c P.D P.R d Y S zj hist.first tip root.model.1 src.1
  obtain_dep ⟨a,aY,ja⟩ := jm.1.1.2.2 P.a.val P.a.property
  have tail {i q} (iq : Rd_entry_d i q E) (R : Co_pmax_condition_d Z ω Ω z q) :
      ∃ b B V e, Rd_entry_d R.k.val b Q ∧ M.TransitiveSet B ∧ Smem_d I b B V ∧
        It_map_d G R.k.val δ e ∧ Rd_entry_d R.a.val a e ∧ ∀ x, M.mem x R.k.val → Rd_entry_d x x e := by
    obtain_dep ⟨U,pu⟩ := upper i q iq
    obtain_dep ⟨v,av,_⟩ := cl_strength_archive_l CM wf hw zero P U pu
    obtain_dep ⟨_,_,_,_,_,ha,hb,tb,sb,zv,kv,pa⟩ := cl_chain_archive_read_l Z hw P R root av
    have pre := keep (row iq R av) R.k.val ha.predecessor_mem
    have hq := (pre.model (v 11)).mp hb
    have zk := (row iq R av).history.diagram.order.forward z R.k.val
      ((row iq R av).history.diagram.map_bound_l Z zv)
    have zg := (pre.arrows z zk (v 14)).mp zv
    obtain_dep ⟨e,re⟩ := hist.leg_l Z last.predecessor_mem (.inr (high iq R))
    have em := hist.diagram.elementary R.k.val δ e (v 11) (v 12) (v 13) d Y S re hq tip sb.1 src.1
    have rm := hist.diagram.elementary z R.k.val (v 14) P.c P.D P.R (v 11) (v 12) (v 13)
      zg hist.first hq root.model.1 sb.1
    obtain_dep ⟨a',_,ea⟩ := em.1.1.2.2 R.a.val (rm.1.1.output_mem_of_pairMember pa)
    have eq := jm.1.1.1.2 _ _ _ (hist.diagram.comp z R.k.val δ (v 14) e j zg re zj _ _ _ pa ea) ja
    exact_pack ⟨v 11,v 12,v 13,e,hq,tb,sb,re,eq ▸ ea,
      co_history_tail_fixed_l Z wf hw zero hist.diagram hist.linear hist.steps hist.limits
        (fun _ _ h => hist.model_l Z h) root hist.first hq sb tb zg kv δ last.predecessor_mem (.inr (high iq R)) e re⟩
  have param x : M.mem x a ↔ ∃ i q, Rd_entry_d i q E ∧
      ∃ R : Co_pmax_condition_d Z ω Ω z q, M.mem x R.a.val := by
    constructor
    · intro xa
      obtain_dep ⟨s,sd,g,u,sg,ux⟩ := hist.limits δ d Y S last.predecessor_mem lim tip src.1 x (tr a aY x xa)
      obtain_dep ⟨i,q,iq,R,sk⟩ := (read s).mp sd
      obtain_dep ⟨b,B,V,e,kb,_,sm,ke,ea,fix⟩ := tail iq R
      have sa := hist.diagram.order.ordinal.transitive δ last.predecessor_mem s sd
      have ka := hist.diagram.order.ordinal.transitive δ last.predecessor_mem R.k.val (high iq R)
      obtain_dep ⟨c,C,U,sc,_,src₀⟩ := hist.rows s sa
      obtain_dep ⟨f,sf⟩ := hist.leg_l Z ka (.inr sk)
      have gm := hist.diagram.elementary s δ g c C U d Y S sg sc tip src₀.1 src.1
      have fm := hist.diagram.elementary s R.k.val f c C U b B V sf sc kb src₀.1 sm.1
      have em := hist.diagram.elementary R.k.val δ e b B V d Y S ke kb tip sm.1 src.1
      obtain_dep ⟨v,vB,uv⟩ := fm.1.1.2.2 u (gm.1.1.input_mem_of_pairMember ux)
      obtain_dep ⟨y,_,vy⟩ := em.1.1.2.2 v vB
      have eq := gm.1.1.1.2 _ _ _ (hist.diagram.comp s R.k.val δ f e g sf ke sg _ _ _ uv vy) ux
      have va := (Smap_d.member_l I Z hw sm src em (eq ▸ vy) ea).mpr xa
      exact ⟨i,q,iq,R,(em.1.1.1.2 _ _ _ (fix v (cl_condition_parameter_subset_l Z R v va)) (eq ▸ vy)) ▸ va⟩
    · rintro ⟨i,q,iq,R,xa⟩
      obtain_dep ⟨b,B,V,e,kb,_,sm,ke,ea,fix⟩ := tail iq R
      have em := hist.diagram.elementary R.k.val δ e b B V d Y S ke kb tip sm.1 src.1
      exact (Smap_d.member_l I Z hw sm src em (fix x (cl_condition_parameter_subset_l Z R x xa)) ea).mp xa
  refine_pack ⟨δ,α,T,Q,G,H,d,Y,S,j,a,lim,below,last,hist,tip,tr,src,zj,kj,ja,param,read,fun i q iq v av => ?_⟩
  obtain_dep ⟨R,_⟩ := upper i q iq
  exact ⟨(row iq R av).bounded,keep (row iq R av)⟩

/-- 在背景内取原链的实际严格尾段。索引图保留严格次序，像在 ω 中共尾。 -/
theorem cl_chain_tail_l {ω z E n : M.Domain} (wf : WellFounded M.mem) (hw : M.IsOmega ω)
    (zero : ∀ x, ¬ M.mem x z) (nw : M.mem n ω) (ef : M.IsSetFunction I E) (ed : M.IsDomainOf I ω E) :
    ∃ H D, M.IsSetFunctionFromTo I H ω ω ∧ M.IsIncreasingOrdinalSequence I H ω ∧
      M.IsSetFunction I D ∧ M.IsDomainOf I ω D ∧
      (∀ i j, Rd_entry_d i j H → M.mem n j) ∧
      (∀ i, M.mem i ω → ∃ k j, Rd_entry_d k j H ∧ M.mem i j) ∧
      ∀ i q, Rd_entry_d i q D ↔ ∃ j, Rd_entry_d i j H ∧ Rd_entry_d j q E := by
  let φ : Delta0BinarySchema 0 := {code := closedₛ KP.succ0_m .newest (.bound 1), delta0 := deltaₛ KP.succ0_delta_l ..}
  let ρ : Env M 0 := ⟨Fin.elim0,fun _ => z⟩
  have sr i j : φ.toBinarySchema.denote ρ i j ↔ M.SuccessorOf j i := readₛ KP.succ0_sat_l Z.1 ..
  obtain_dep ⟨S,sf,read⟩ := co_bounded_graph_l K φ ρ (A := ω) (B := ω) (fun i iw => by
    obtain_dep ⟨j,h,jw⟩ := hw.1.2 i iw
    exact ⟨j,jw,(sr i j).mpr h⟩) (fun i _ j k hj hk => ((sr i j).mp hj).eq Z.1 ((sr i k).mp hk))
  obtain_dep ⟨a,an,aw⟩ := hw.1.2 n nw
  obtain_dep ⟨H,hf,za,step⟩ := kp_iterate_l K (ZF.separates_l Z) hw zero aw sf
  let F := fn0_function_l K hf
  have o := hw.isOrdinal K
  have lift {i j x y} (s : M.SuccessorOf j i) (ix : Rd_entry_d i x H) (jy : Rd_entry_d j y H) : M.mem x y :=
    ((sr x y).mp ((read x y).mp (step i j x y s ix jy)).2).predecessor_mem
  have mono : ∀ j, M.mem j ω → ∀ i, M.mem i j → ∀ x y, Rd_entry_d i x H → Rd_entry_d j y H → M.mem x y := by
    intro j
    induction j using wf.induction with
    | h j ih =>
      intro jw i ij x y ix jy
      rcases SetTheory.Internal.omega_cases_l K hw jw with e | ⟨k,kw,sk⟩
      · exact (e i ij).elim
      · obtain_dep ⟨u,_,ku⟩ := hf.2.1 k kw
        have uy := lift sk ku jy
        rcases (sk i).mp ij with ik | eq
        · exact (o.mem (F.output_mem_of_pairMember jy)).transitive u uy x
            (ih k sk.predecessor_mem kw i ik x u ix ku)
        · exact (F.1.2 k u x ku ((Z.1.eq_of_same_members i k eq) ▸ ix)) ▸ uy
  have inc : M.IsIncreasingOrdinalSequence I H ω := ⟨⟨⟨o,F.1,F.2.1⟩,fun _ _ _ h =>
    o.mem (F.output_mem_of_pairMember h)⟩,fun i _ j jw ij x y ix jy => mono j jw i ij x y ix jy⟩
  have zw := F.input_mem_of_pairMember za
  have after i j (ij : Rd_entry_d i j H) : M.mem n j := by
    rcases o.wellOrder.linear.compare z zw i (F.input_mem_of_pairMember ij) with eq | zi | iz
    · exact (F.1.2 z a j za ((Z.1.eq_of_same_members z i eq).symm ▸ ij)) ▸ an.predecessor_mem
    · exact (o.mem (F.output_mem_of_pairMember ij)).transitive a
        (inc.2 z zw i (F.input_mem_of_pairMember ij) zi a j za ij) n an.predecessor_mem
    · exact (zero i iz).elim
  have cofinal i (iw : M.mem i ω) : ∃ k j, Rd_entry_d k j H ∧ M.mem i j := by
    obtain_dep ⟨j,_,ij⟩ := hf.2.1 i iw
    obtain_dep ⟨k,s,kw⟩ := hw.1.2 i iw
    obtain_dep ⟨l,lw,kl⟩ := hf.2.1 k kw
    have jl := lift s ij kl
    refine ⟨k,l,kl,?_⟩
    rcases o.wellOrder.linear.compare i iw j (F.output_mem_of_pairMember ij) with eq | lt | gt
    · exact (Z.1.eq_of_same_members i j eq).symm ▸ jl
    · exact (o.mem lw).transitive j jl i lt
    · exact (co_critical_index_l Z inc ij gt).elim
  obtain_dep ⟨A,rng⟩ := rd_fun_exists_l K .range E E E
  have et : M.IsSetFunctionFromTo I E ω A := ⟨ef,ed,fun i iw => by
    obtain_dep ⟨q,iq⟩ := (ed i).mp iw
    exact ⟨q,(rng q).mpr ⟨i,iq⟩,iq⟩⟩
  obtain_dep ⟨D,df,dr⟩ := ZF.exists_compositionFunction Z I F et
  exact_pack ⟨H,D,F,inc,df.1,df.2.1,after,cofinal,fun i q => (dr i q).trans
    ⟨And.right,fun ⟨j,ij,jq⟩ => ⟨F.input_mem_of_pairMember ij,j,ij,jq⟩⟩⟩

/-- 两个旧条件使用它们的共同严格尾段。末高度与末参数分别由同一个并确定，
    故较早条件的实际极限档案属于较晚条件的末行，原加强的理想迹也保留。 -/
theorem cl_descending_archive_l {ω Ω z p q E i₀ i₁ : M.Domain}
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (zero : ∀ x, ¬ M.mem x z)
    (hΩ : M.IsHartogsNumber I Ω ω) (P : Co_pmax_condition_d Z ω Ω z p)
    (Q : Co_pmax_condition_d Z ω Ω z q)
    (chain : M.IsSetFunction I E) (dom : M.IsDomainOf I ω E)
    (ip : Rd_entry_d i₀ p E) (jq : Rd_entry_d i₁ q E) (ij : M.mem i₀ i₁)
    (step : ∀ {i j r s}, M.SuccessorOf j i → Rd_entry_d i r E → Rd_entry_d j s E →
      ∃ (R : Co_pmax_condition_d Z ω Ω z r) (S : Co_pmax_condition_d Z ω Ω z s), Co_pmax_lt_d Z R S) :
    ∃ δ a α T N G H e Y V j β T' N' G' H' b W U f,
      M.IsLimitOrdinal δ ∧ M.mem δ Ω ∧ M.SuccessorOf α δ ∧ M.SuccessorOf β δ ∧
      Co_trans_history_d Z ω z P.c P.k.val P.J.val α T N G H ∧
      Co_trans_history_d Z ω z Q.c Q.k.val Q.J.val β T' N' G' H' ∧
      Rd_entry_d δ e N ∧ M.TransitiveSet Y ∧ Smem_d I e Y V ∧ It_map_d G z δ j ∧
      Rd_entry_d δ b N' ∧ M.TransitiveSet W ∧ Smem_d I b W U ∧ It_map_d G' z δ f ∧
      Rd_entry_d P.k.val δ j ∧ Rd_entry_d Q.k.val δ f ∧ Rd_entry_d P.a.val a j ∧ Rd_entry_d Q.a.val a f ∧
      (∀ x, M.mem x δ ↔ ∃ i r, Rd_entry_d i r E ∧ ∃ R : Co_pmax_condition_d Z ω Ω z r, M.mem x R.k.val) ∧
      (∀ x, M.mem x a ↔ ∃ i r, Rd_entry_d i r E ∧ ∃ R : Co_pmax_condition_d Z ω Ω z r, M.mem x R.a.val) ∧
      Cl_upper_height_d Y ω δ ∧ Cl_upper_height_d W ω δ ∧
      (∃ h, M.mem h W ∧ M.IsSetInjectionFromTo I h Y δ) ∧
      Kh_counted_in_d W ω p ∧ M.mem α W ∧ M.mem T W ∧ M.mem N W ∧ M.mem G W ∧ M.mem H W ∧
      M.mem e W ∧ M.mem Y W ∧ M.mem V W ∧ M.mem j W ∧
      ∃ J J', Rd_entry_d P.J.val J j ∧ Rd_entry_d Q.J.val J' f ∧ Co_ns_trace0_d J Y J' ∧
        ∃ r, ∃ w : Fin 19 → M.Domain, M.mem r W ∧ Rt_tuple_d w r ∧ Cl_limit_record_d ω z δ a p w ∧
          w 1 = α ∧ w 2 = T ∧ w 3 = N ∧ w 4 = G ∧ w 5 = H ∧ w 12 = Y ∧ w 14 = j ∧ w 15 = J := by
  have adjacent {i j r s} (ij : M.SuccessorOf j i) (ir : Rd_entry_d i r E) (js : Rd_entry_d j s E)
      (R : Co_pmax_condition_d Z ω Ω z r) (S : Co_pmax_condition_d Z ω Ω z s) : Co_pmax_lt_d Z R S := by
    obtain_dep ⟨R',S',rs⟩ := step ij ir js
    exact (cl_strength_code_iff_l Z R' R S' S).mp rs
  have conditions {i r} (ir : Rd_entry_d i r E) : Nonempty (Co_pmax_condition_d Z ω Ω z r) := by
    obtain_dep ⟨j,s,jw⟩ := hw.1.2 i ((dom i).mpr ⟨r,ir⟩)
    obtain_dep ⟨p,jp⟩ := (dom j).mp jw
    obtain_dep ⟨R,_,_⟩ := step s ir jp
    exact ⟨R⟩
  have edge (j : M.Domain) : ∀ {i r s}, M.mem i j → Rd_entry_d i r E → Rd_entry_d j s E →
      ∀ (R : Co_pmax_condition_d Z ω Ω z r) (S : Co_pmax_condition_d Z ω Ω z s), Co_pmax_lt_d Z R S := by
    induction j using wf.induction with
    | h j ih =>
      intro i r s ij ir js R S
      rcases SetTheory.Internal.omega_cases_l K hw ((dom j).mpr ⟨s,js⟩) with e | ⟨k,kw,sk⟩
      · exact (e i ij).elim
      · rcases (sk i).mp ij with ik | eq
        · obtain_dep ⟨q,kq⟩ := (dom k).mp kw
          obtain ⟨Q⟩ := conditions kq
          exact co_pmax_lt_trans_l CM wf hw zero R Q S (ih k sk.predecessor_mem ik ir kq R Q) (adjacent sk kq js Q S)
        · exact adjacent ((Z.1.eq_of_same_members i k eq).symm ▸ sk) ir js R S
  have pq := edge i₁ ij ip jq P Q
  obtain_dep ⟨F,D,ft,inc,df,dd,after,cofinal,dr⟩ := cl_chain_tail_l CM wf hw zero ((dom i₁).mpr ⟨q,jq⟩) chain dom
  have upper i r (ir : Rd_entry_d i r D) : ∃ R : Co_pmax_condition_d Z ω Ω z r, Co_pmax_lt_d Z Q R := by
    obtain_dep ⟨j,if₀,jr⟩ := (dr i r).mp ir
    obtain ⟨R⟩ := conditions jr
    exact ⟨R,edge j (after i j if₀) jq jr Q R⟩
  have upper' i r (ir : Rd_entry_d i r D) : ∃ R : Co_pmax_condition_d Z ω Ω z r, Co_pmax_lt_d Z P R := by
    obtain_dep ⟨R,qr⟩ := upper i r ir
    exact ⟨R,co_pmax_lt_trans_l CM wf hw zero P Q R pq qr⟩
  have desc' {i j r s} (ij : M.mem i j) (ir : Rd_entry_d i r D) (js : Rd_entry_d j s D)
      (R : Co_pmax_condition_d Z ω Ω z r) (S : Co_pmax_condition_d Z ω Ω z s) : Co_pmax_lt_d Z R S := by
    obtain_dep ⟨k,ik,kr⟩ := (dr i r).mp ir
    obtain_dep ⟨l,jl,ls⟩ := (dr j s).mp js
    exact edge l (inc.2 i ((dd i).mpr ⟨r,ir⟩) j ((dd j).mpr ⟨s,js⟩) ij k l ik jl) kr ls R S
  obtain_dep ⟨δ,α,T,N,G,H,e,Y,V,j,a,lim,bound,ha,hist,en,ty,sy,zj,kj,aj,pa,pδ,_⟩ :=
    cl_descending_history_l CM wf hw zero hΩ P df dd upper' desc'
  obtain_dep ⟨δ',β,T',N',G',H',b,W,U,f,a',_,_,hb,next,bn,tw,sw,zf,kf,af,qa,qδ,_⟩ :=
    cl_descending_history_l CM wf hw zero hΩ Q df dd upper desc'
  have he := Z.1.eq_of_same_members δ δ' (fun x => (pδ x).trans (qδ x).symm)
  have ae := Z.1.eq_of_same_members a a' (fun x => (pa x).trans (qa x).symm)
  subst δ' a'
  have later {i r} (ir : Rd_entry_d i r E) (R : Co_pmax_condition_d Z ω Ω z r) :
      ∃ k s, Rd_entry_d k s D ∧ ∃ S : Co_pmax_condition_d Z ω Ω z s, Co_pmax_lt_d Z R S := by
    obtain_dep ⟨k,l,kl,il⟩ := cofinal i ((dom i).mpr ⟨r,ir⟩)
    have lw := ft.output_mem_of_pairMember kl
    obtain_dep ⟨s,ls⟩ := (dom l).mp lw
    obtain ⟨S⟩ := conditions ls
    exact ⟨k,s,(dr k s).mpr ⟨l,kl,ls⟩,S,edge l il ir ls R S⟩
  have fullδ x : M.mem x δ ↔ ∃ i r, Rd_entry_d i r E ∧ ∃ R : Co_pmax_condition_d Z ω Ω z r, M.mem x R.k.val := by
    exact (pδ x).trans ⟨fun ⟨i,r,ir,R,xk⟩ => by
      obtain_dep ⟨l,_,lr⟩ := (dr i r).mp ir
      exact ⟨l,r,lr,R,xk⟩,fun ⟨i,r,ir,R,xk⟩ => by
        obtain_dep ⟨k,s,ks,S,rs⟩ := later ir R
        exact ⟨k,s,ks,S,(cl_condition_height_l Z S).2.2.1.transitive _ (co_strength_height_strict_l Z R S rs) x xk⟩⟩
  have fulla x : M.mem x a ↔ ∃ i r, Rd_entry_d i r E ∧ ∃ R : Co_pmax_condition_d Z ω Ω z r, M.mem x R.a.val := by
    exact (pa x).trans ⟨fun ⟨i,r,ir,R,xa⟩ => by
      obtain_dep ⟨l,_,lr⟩ := (dr i r).mp ir
      exact ⟨l,r,lr,R,xa⟩,fun ⟨i,r,ir,R,xa⟩ => by
        obtain_dep ⟨k,s,ks,S,rs⟩ := later ir R
        exact ⟨k,s,ks,S,(cl_strength_parameter_trace_l CM wf hw zero R S rs x (cl_condition_parameter_subset_l Z R x xa)).mp xa⟩⟩
  have inside := cl_history_archive_end_l CM wf hw zero P Q pq hist next ha en bn ty tw sy sw zj zf kj kf aj af
  exact_pack ⟨δ,a,α,T,N,G,H,e,Y,V,j,β,T',N',G',H',b,W,U,f,
    lim,bound,ha,hb,hist,next,en,ty,sy,zj,bn,tw,sw,zf,kj,kf,aj,af,fullδ,fulla,inside⟩

end YesMetaZFC.SetTheory.Pmax
