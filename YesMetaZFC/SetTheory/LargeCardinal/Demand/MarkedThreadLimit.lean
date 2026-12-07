import YesMetaZFC.SetTheory.LargeCardinal.Demand.MarkedMeasurePool

section _merged_0_MarkedThreadTest
/-! # 共同线程的实际检验树及其根秩界 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal Descriptive
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 一个有限词通过不超过其长度的全部检验。检验集合来自同一张实际序列表。 -/
set_predicate Td_thread_node_d / td_thread_node_m (ω Y C A t) in M using Z.1 :=
  ⟪∃ l ∈ ω, Fn0_d(l,Y,t) ∧
    ∀ k ∈ ω, (k ∈ l ∨ Formula.satisfies_extensionalEq_iff_eq(k,l)) →
      ∀ Q ∈ C, rd_entry0_sat_l(k,Q,A) →
        ∃ p ∈ Q, Fn0_d(k,Y,p) ∧ p ⊆ t⟫

theorem td_thread_node_delta_l {n} (ω Y C A t : Term n) : (td_thread_node_m ω Y C A t).IsDelta0 :=
  .existsMem _ (.conj (fn0_delta_l ..) (.forallMem _ (.imp (.disj (.mem ..) (.atom ..))
    (.forallMem _ (.imp (rd_entry0_delta_l ..) (.existsMem _ (.conj (fn0_delta_l ..) (.atom ..))))))))

/-- 取所有通过有限检验的词。分支恰为对每个内部自然数通过其检验的同一函数。 -/
theorem td_thread_tree_l {ω Y C A H : M.Domain} (hw : M.IsOmega ω)
    (space : Fseq_space_d I ω Y H) (tests : Fn0_d ω C A) :
    ∃ D, Tree_d H D ∧ (∀ t, M.mem t D ↔ Td_thread_node_d ω Y C A t) ∧
      ∀ f, M.IsSetFunctionFromTo I f ω Y →
        (Branch_d H D f ↔ ∀ n Q, Rd_entry_d n Q A →
          ∃ p, M.mem p Q ∧ Fn0_d n Y p ∧ M.MemberSubset p f) := by
  let kp := ZF.modelsKP Z
  let ξ : Env M 4 := ⟨fun i => [A,C,Y,ω].get i,fun _ => ω⟩
  let φ : UnarySchema 4 := {code := closedₛ (td_thread_node_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest)}
  obtain_dep ⟨D,sep⟩ := ZF.separation_exists_d Z φ ξ H
  have sat t : φ.denote ξ t ↔ Td_thread_node_d ω Y C A t := readₛ td_thread_node_sat_l Z ..
  have read t : M.mem t D ↔ Td_thread_node_d ω Y C A t :=
    (sep t).trans ⟨fun h => (sat t).mp h.2,fun h => by
      obtain_dep ⟨l,lw,fn,checks⟩ := h
      exact ⟨(space t).mpr ⟨l,lw,fn0_function_l kp fn⟩,(sat t).mpr ⟨l,lw,fn,checks⟩⟩⟩
  have compare {k l} (kw : M.mem k ω) (lw : M.mem l ω) (sub : M.MemberSubset k l) : M.mem k l ∨ k = l := by
    rcases (hw.isOrdinal kp).wellOrder.linear.compare k kw l lw with eq | lt | gt
    · exact .inr (Z.1.eq_of_same_members _ _ eq)
    · exact .inl lt
    · exact (KP.mem_irrefl_d kp l (sub _ gt)).elim
  have small {k l} (lw : M.mem l ω) (kl : M.mem k l ∨ k = l) : M.MemberSubset k l :=
    kl.elim ((hw.isOrdinal kp).mem lw).transitive.memberSubset (fun e x hx => e ▸ hx)
  have len_sub {k l s t} (fs : M.IsSetFunctionFromTo I s k Y) (ft : M.IsSetFunctionFromTo I t l Y)
      (sub : M.MemberSubset s t) : M.MemberSubset k l := fun n hn => by
    obtain_dep ⟨b,_,nb⟩ := fs.2.2 n hn
    exact ft.input_mem_of_pairMember (nb.elim fun p h => ⟨p,h.1,sub p h.2⟩)
  refine ⟨D,⟨fun t ht => ((sep t).mp ht).1,?_⟩,read,?_⟩
  · intro t ht s hs st
    obtain_dep ⟨l,lw,ft,checks⟩ := (read t).mp ht
    obtain_dep ⟨k,kw,fs⟩ := (space s).mp hs
    have tfn := fn0_function_l kp ft
    have kl := compare kw lw (len_sub fs tfn st)
    refine (read s).mpr ⟨k,kw,fn0_of_function_l kp fs,fun n nw nk Q qC nQ => ?_⟩
    have nl := compare nw lw (fun x hx => small lw kl x (small kw nk x hx))
    obtain_dep ⟨p,pQ,fp,pt⟩ := checks n nw nl Q qC nQ
    let f := fn0_function_l kp fp
    have ps := ds_prefix_mono_l I f fs.1 ((ds_restrict_iff_l I f tfn.1).mpr pt)
      ((ds_restrict_iff_l I fs tfn.1).mpr st) (small kw nk)
    exact ⟨p,pQ,fp,ps⟩
  intro f ff
  rw [tree_branch_l I Z hw space ff]
  refine ⟨?_,?_⟩
  · intro branch n Q nQ
    have bounds := tests.bound_l nQ
    obtain_dep ⟨p,pD,pf⟩ := branch n bounds.1
    obtain_dep ⟨l,lw,fp,checks⟩ := (read p).mp pD
    have nf := pf.isSetFunctionFromTo ff (hw.transitive kp n bounds.1)
    have len := (fn0_function_l kp fp).2.1.eq Z.1 nf.2.1
    subst l
    obtain_dep ⟨q,qQ,fq,qp⟩ := checks n bounds.1 (.inr rfl) Q bounds.2 nQ
    have sub := (ds_restrict_iff_l I (fn0_function_l kp fp) ff.1).mp pf
    exact ⟨q,qQ,fq,fun x hx => sub x (qp x hx)⟩
  · intro all n nw
    obtain_dep ⟨p,fp,pf,_⟩ := ds_prefix_l I Z hw ff nw
    have ps : M.mem p D := (read p).mpr ⟨n,nw,fn0_of_function_l kp fp,fun k kw kn Q _ kQ => by
      obtain_dep ⟨q,qQ,fq,qf⟩ := all k Q kQ
      let qfn := fn0_function_l kp fq
      exact ⟨q,qQ,fq,ds_prefix_mono_l I qfn fp.1 ((ds_restrict_iff_l I qfn ff.1).mpr qf) pf (small nw kn)⟩⟩
    exact ⟨p,ps,pf⟩

/-- 检验序列表、检验树及无共同线程时的秩同在生成种子的根模型。 -/
theorem Td_seed_table_d.thread_tests_l (CM : M.Models ZFC)
    {ω D e F θ S A J P τ η W γ Y H : M.Domain} {μ : Td_mark_context_m M}
    (seeds : Td_seed_table_d Z D e F θ S A J μ) (letters : Td_seed_alphabet_d Z ω J γ W Y H)
    (hw : M.IsOmega ω) (code : M.IsSetInjectionFromTo I e D P)
    (budget : Ic_rank_budget_d Z ω P τ η W) (γη : M.mem γ η) :
    ∀ C B, M.IsPowerSetOf C H → Fn0_d ω C B →
      ∃ T, M.mem C W ∧ M.mem B W ∧ M.mem T W ∧ Tree_d H T ∧
        (∀ t, M.mem t T ↔ Td_thread_node_d ω Y C B t) ∧
        ((¬ ∃ f, M.IsSetFunctionFromTo I f ω Y ∧
            ∀ n Q, Rd_entry_d n Q B → ∃ p, M.mem p Q ∧ Fn0_d n Y p ∧ M.MemberSubset p f) →
          ∃ β r, M.mem β W ∧ M.mem r W ∧ Cg_rank_d ω Y T β r) := by
  intro C B power tests
  have lim := budget.regular.isLimitOrdinal
  have cW := v_power_mem_l I budget.rank lim letters.words_mem power
  have wW := ZF.v_ordinal_mem_l I Z budget.rank budget.omega
  obtain_dep ⟨K,kW,wK,cK⟩ := v_joint_bound_l I budget.rank wW cW
  have bW := v_relation_mem_l I budget.rank lim kW (F := B) (fun p hp => by
    obtain_dep ⟨n,hn,Q,hQ,nQ⟩ := tests.1 p hp
    exact ⟨n,wK n hn,Q,cK Q hQ,nQ⟩)
  obtain_dep ⟨T,tree,read,exactness⟩ := td_thread_tree_l Z hw letters.words tests
  refine_pack ⟨T,cW,bW,v_subset_mem_l I budget.rank letters.words_mem tree.1,tree,read,fun no => ?_⟩
  obtain_dep ⟨β,r,_,bW,rW,rank⟩ := seeds.rank_tests_l Z CM letters hw code budget γη T tree
    (fun f ff fb => no ⟨f,ff,(exactness f ff).mp fb⟩)
  exact ⟨β,r,bW,rW,rank⟩

end YesMetaZFC.SetTheory.LargeCardinal
end _merged_0_MarkedThreadTest

section _merged_1_MarkedThreadLimit
/-! # 同枝极限中实际种子抵触检验树的秩 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal Descriptive
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 原测试表在零维读主超滤，非空维读同一标记的唯一前缀测度。 -/
noncomputable def Td_thread_large_d (o L h M₀ U₀ A : M.Domain) : Prop :=
  ∀ n Q, Rd_entry_d n Q A → (n = o ∧ M.mem Q U₀) ∨
    ∃ s U, Fn0_d n L s ∧ M.MemberSubset s h ∧ Rd_entry_d s U M₀ ∧ M.mem Q U

/-- 整塔的每列实际测度一检验都可以由一个共同线程满足。 -/
noncomputable def Td_thread_complete_d (ω o L Y H h M₀ U₀ : M.Domain) : Prop :=
  ∀ C A, M.IsPowerSetOf C H → Fn0_d ω C A → Td_thread_large_d o L h M₀ U₀ A →
    ∃ f, M.IsSetFunctionFromTo I f ω Y ∧
      ∀ n Q, Rd_entry_d n Q A → ∃ p, M.mem p Q ∧ Fn0_d n Y p ∧ M.MemberSubset p f

/-- 根检验的全部参数与下降秩沿同一嵌入运输。种子表只要求在背景中存在，
    每项属于极限模型并通过同长检验。相容性令它也通过所有较短检验。 -/
theorem td_thread_rank_false_l
    {ω Y C A T β r c W R d N S e Y' B : M.Domain}
    (hw : M.IsOmega ω) (tr : M.TransitiveSet W) (nt : M.TransitiveSet N)
    (src : Smem_d I c W R) (dst : Smem_d I d N S) (map : Smap_d I ω c d W N e)
    (wW : M.mem ω W) (cW : M.mem C W) (aW : M.mem A W) (tW : M.mem T W)
    (bW : M.mem β W) (rW : M.mem r W) (yy : Rd_entry_d Y Y' e)
    (tests : Fn0_d ω C A) (read : ∀ t, M.mem t T ↔ Td_thread_node_d ω Y C A t)
    (rank : Cg_rank_d ω Y T β r) (table : Fn0_d ω N B)
    (rows : ∀ n b, Rd_entry_d n b B → Fn0_d n Y' b ∧
      ∀ Q, Rd_entry_d n Q A → ∃ Q', Rd_entry_d Q Q' e ∧ M.mem b Q')
    (coherent : ∀ n m b a, M.mem n m → Rd_entry_d n b B → Rd_entry_d m a B → M.MemberSubset b a) : False := by
  let kp := ZF.modelsKP Z
  obtain_dep ⟨C',_,cC⟩ := map.1.1.2.2 C cW
  obtain_dep ⟨A',_,aA⟩ := map.1.1.2.2 A aW
  obtain_dep ⟨T',_,tT⟩ := map.1.1.2.2 T tW
  obtain_dep ⟨β',_,bb⟩ := map.1.1.2.2 β bW
  obtain_dep ⟨r',_,rr⟩ := map.1.1.2.2 r rW
  have ww := map.omega_l I Z hw tr nt src dst wW
  have nat := map.natural_l Z hw tr nt src dst wW
  have fn := fn0_function_l kp ((map.function_l Z hw tr nt src dst ww cC aA).mp tests)
  let φ : Formula 1 6 := .imp (td_thread_node_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) .newest)
    (.mem .newest (.bound 1))
  let ρ : Env M 5 := ⟨fun i => [T,A,C,Y,ω].get i,fun _ => T⟩
  let ξ : Env M 5 := ⟨fun i => [T',A',C',Y',ω].get i,fun _ => T'⟩
  have sat (X : Env M 5) (x : M.Domain) :
      Formula.satisfies (X.push x) φ ↔
      (Td_thread_node_d (X.bound 4) (X.bound 3) (X.bound 2) (X.bound 1) x → M.mem x (X.bound 0)) := by
    simp only [schema_read, φ,Formula.satisfies_imp_iff,td_thread_node_sat_l Z,Formula.satisfies_mem_iff]
    rfl
  have move := map.forall_delta_l Z hw tr nt src dst φ (by decide)
    (.imp (td_thread_node_delta_l ..) (.mem ..)) ρ ξ
    (Fin.cases tT (Fin.cases aA (Fin.cases cC (Fin.cases yy (Fin.cases ww (fun i => Fin.elim0 i))))))
  have accept b (bn : M.mem b N) (ok : Td_thread_node_d ω Y' C' A' b) : M.mem b T' :=
    (sat ξ b).mp (move.mp (fun x _ => (sat ρ x).mpr (read x).mpr) b bn) ok
  have domain n b (nb : Rd_entry_d n b B) : M.mem b T' := by
    obtain_dep ⟨nw,bN⟩ := table.bound_l nb
    refine accept b bN ⟨n,nw,(rows n b nb).1,fun k kw kn Q' _ kQ' => ?_⟩
    obtain_dep ⟨Q,_,kQ⟩ := tests.2.1 k kw
    obtain_dep ⟨a,_,ka⟩ := table.2.1 k kw
    obtain_dep ⟨S',qs,aS⟩ := (rows k a ka).2 Q kQ
    have qs' := (map.entry_l Z hw tr nt src dst (nat k kw) qs aA).mp kQ
    have eq := fn.1.2 k S' Q' qs' kQ'
    have sub : M.MemberSubset a b := kn.elim (fun hn => coherent k n a b hn ka nb)
      (fun kn => by
        have eq := (fn0_function_l kp table).1.2 n a b (kn ▸ ka) nb
        exact eq ▸ fun _ h => h)
    exact ⟨a,eq ▸ aS,(rows k a ka).1,sub⟩
  have table' : Fn0_d ω T' B :=
    ⟨fun p hp => by
       obtain_dep ⟨n,nw,b,_,pair⟩ := table.1 p hp
       exact ⟨n,nw,b,domain n b ⟨p,pair,hp⟩,pair⟩,
      fun n nw => by
        obtain_dep ⟨b,_,nb⟩ := table.2.1 n nw
        exact ⟨b,domain n b nb,nb⟩,
      fun n nw b _ a _ nb na => table.2.2 n nw b (table.bound_l nb).2 a (table.bound_l na).2 nb na⟩
  let ψ := cg_rank0_m (.bound (4 : Fin 5)) (.bound 3) (.bound 2) (.bound 1) .newest
  let ζ : Env M 5 := ⟨fun i => [r,β,T,Y,ω].get i,fun _ => r⟩
  let θ : Env M 5 := ⟨fun i => [r',β',T',Y',ω].get i,fun _ => r'⟩
  have rk : Cg_rank_d ω Y' T' β' r' := (cg_rank0_sat_l kp θ ..).mp
    ((smap_delta_l I Z hw tr nt src dst map ψ (by simp -implicitDefEqProofs [ψ]) (cg_rank0_delta_l ..) ζ θ
      (Fin.cases rr (Fin.cases bb (Fin.cases tT (Fin.cases yy (Fin.cases ww (fun i => Fin.elim0 i))))))).mp
      ((cg_rank0_sat_l kp ζ ..).mpr rank))
  apply rk.no_chain_l Z hw table'
  intro n m b a nm nb ma
  exact_pack ⟨n,(table.bound_l nb).1,m,(table.bound_l ma).1,(rows n b nb).1,(rows m a ma).1,nm,
    coherent n m b a nm.predecessor_mem nb ma⟩

section

private set_predicate Td_limit_coord_d / td_limit_coord_m (Y J h K n y) in M using Z.1 :=
  ⟪∃ l s w D f u p i g, KP.succ0_sat_l(l,n) ∧ Fn0_d(l,Y,s) ∧ s ⊆ h ∧
    rd_entry0_sat_l(s,w,J) ∧ kpair0_sat_l(w,D,f) ∧ rd_entry0_sat_l(n,u,s) ∧ kpair0_sat_l(u,p,i) ∧
    rd_entry0_sat_l(i,g,K) ∧ rd_entry0_sat_l(f,y,g)⟫

private set_predicate Td_limit_seed_d / td_limit_seed_m (Y J h K A l b) in M using Z.1 :=
  ⟪Fn0_d(l,A,b) ∧ ∀ n y, rd_entry0_sat_l(n,y,b) → Td_limit_coord_d(Y,J,h,K,n,y)⟫

end

/-- 极限中每个坐标只由原标记的唯一前缀和该点的锥腿决定。 -/
private theorem Td_limit_coord_d.unique_l {Y J S D h K n x y : M.Domain}
    (fh : M.IsSetFunction I h) (tab : M.IsSetFunctionFromTo I J S D)
    (legs : M.IsSetFunction I K) (leg : ∀ i g, Rd_entry_d i g K → M.IsSetFunction I g)
    (a : Td_limit_coord_d Y J h K n x) (b : Td_limit_coord_d Y J h K n y) : x = y := by
  let kp := ZF.modelsKP Z
  obtain_dep ⟨l,s,w,C,f,u,p,i,g,nl,fs,sh,sw,cf,nu,ui,ig,fx⟩ := a
  obtain_dep ⟨l',s',w',C',f',u',p',i',g',nl',fs',sh',sw',cf',nu',ui',ig',fy⟩ := b
  obtain rfl := nl.eq Z.1 nl'
  let sf := fn0_function_l kp fs
  have sr := (ds_restrict_iff_l I sf fh).mpr sh
  have sr' := (ds_restrict_iff_l I (fn0_function_l kp fs') fh).mpr sh'
  obtain rfl := sr.eq Z.1 sr'
  obtain rfl := tab.1.2 _ _ _ sw sw'
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M cf cf'
  obtain rfl := sf.1.2 _ _ _ nu nu'
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M ui ui'
  obtain rfl := legs.2 _ _ _ ig ig'
  exact (leg _ _ ig).2 _ _ _ fx fy

/-- 对实际良基标记分支，任意一列各层测度一集合都有共同线程。
    极限种子表在背景构造，逐项由标记的同一锥腿读取。 -/
theorem Td_seed_table_d.thread_complete_l (CM : M.Models ZFC)
    {ω o c X C V A π z W α t L' D A' F θ e P τ χ η γ S A₀ J Y Y₀
      h f B T Q G E Λ H Q' G' Gₘ U₀ Uₚ : M.Domain} {μ : Td_mark_context_m M}
    (seeds : Td_seed_table_d Z D e F θ S A₀ J μ) (letters : Td_seed_alphabet_d Z ω J γ W Y Y₀)
    (dsc : Td_bad_descents_d Z ω L' D A' F θ μ) (bad : Td_bad_marks_d Z ω L' D μ)
    (p : Td_mark_pool_d Z ω o c X C V μ) (work : Td_work_pool_d Z μ o X A π z W α t L')
    (empty : ∀ x, ¬ M.mem x o) (code : M.IsSetInjectionFromTo I e D P)
    (budget : Ic_rank_budget_d Z ω P τ η W) (succ : M.IsHartogsNumber I χ τ)
    (γη : M.mem γ η) (bound : Td_root_bound_d Z ω o L' F γ X A π z W α μ)
    (pool : Td_measure_pool_d Z ω χ o L' μ.Y J Y γ S Gₘ U₀ Uₚ)
    (tree : It_tree_d Z ω c ω T Q G E) (hist : Ic_history_d Z ω T Q G E Λ ω H T Q' G')
    (root : Ic_at_d H o X A π z W α) (cut : Td_mark_work_d L' h H Q' G' T Q G E)
    (fh : M.IsSetFunction I h) (trace : Td_mark_trace_d Z ω μ.L h f B T Q G E)
    (good : It_wf_branch_d Z ω ω T Q' G' B) :
    Td_thread_complete_d Z ω o μ.Y Y Y₀ h Gₘ U₀ := by
  intro Cₜ Aₜ pt tests large
  classical
  let kp := ZF.modelsKP Z
  let hw := tree.omega
  let diag := hist.diagram
  obtain_dep ⟨_,_,_,_,d,N,R,K,_,_,_,_,_,_,_,_,dst,nt,cone,_⟩ :=
    (hist.branch_limit_l Z tree empty root good).2
  obtain_dep ⟨_,_,oz,row⟩ := hist.row_l Z root
  obtain_dep ⟨_,_,R₀,_,_,_,_,_,src,_,base,_,_,_,_⟩ := row
  have tr := base.source.transitive
  have wW := base.source.omega_mem
  obtain_dep ⟨b,bz,bw⟩ := hw.1.1
  have ow := (Z.1.eq_of_same_members b o fun x => iff_of_false (bz x) (empty x)) ▸ bw
  obtain_dep ⟨i,ib,_⟩ := trace.branch.cofinal o ow
  have ob := trace.branch.down o i (tree.diagram.order.root_l Z empty i (trace.branch.subset i ib)) ib
  obtain_dep ⟨j,oj⟩ := (cone.domain o).mp ob
  have jmap := cone.elementary o j z W R₀ oj oz src.1
  obtain_dep ⟨Y',yN,yy⟩ := jmap.1.1.2.2 Y letters.carrier
  have nat := jmap.natural_l Z hw tr nt src dst wW
  have oN := jmap.1.1.output_mem_of_pairMember (nat o ow)
  obtain_dep ⟨Tₜ,cW,aW,tW,_,read,rank⟩ := seeds.thread_tests_l Z CM letters hw code budget γη Cₜ Aₜ pt tests
  obtain_dep ⟨_,_,_,_,_,_,tab⟩ := work.pool
  have mark {m v q k} (mv : Rd_entry_d m v h) (vq : KPair_d M v q k) (kw : M.mem k ω) :
      M.mem k B :=
    (trace.closure k).mpr ⟨m,v,q,k,mv,vq,tree.diagram.order.refl k kw⟩
  have legs i g (ig : Rd_entry_d i g K) : M.IsSetFunction I g := by
    have iw := trace.branch.subset i ((cone.domain i).mpr ⟨g,ig⟩)
    obtain_dep ⟨v,U,S,iv,m⟩ := diag.model_l Z iw
    exact (cone.elementary i g v U S ig iv m).1.1.1
  have qW {n Q} (nQ : Rd_entry_d n Q Aₜ) : M.mem Q W := tr Cₜ cW Q (tests.bound_l nQ).2
  have total n Q (nQ : Rd_entry_d n Q Aₜ) :
      ∃ b, M.mem b N ∧ Td_limit_seed_d μ.Y J h K Y' n b ∧
        ∃ Q', Rd_entry_d Q Q' j ∧ M.mem b Q' := by
    have nw := (tests.bound_l nQ).1
    rcases large n Q nQ with ⟨he,qU⟩ | ⟨s,U,fs,sh,sU,qU⟩
    · subst n
      obtain_dep ⟨D,space,ultra,_⟩ := pool.zero
      obtain_dep ⟨a,aq⟩ := ultra.2.1 Q qU
      have fn := (space a).mp (ultra.1.1 Q qU a aq)
      have eq : a = o := Z.1.eq_of_same_members a o fun x =>
        iff_of_false (fun xa => by
          obtain_dep ⟨k,b,kb⟩ := fn.1.1 x xa
          exact empty k (fn.input_mem_of_pairMember ⟨x,kb,xa⟩)) (empty x)
      obtain_dep ⟨Q',_,im⟩ := jmap.1.1.2.2 Q (qW nQ)
      have oq := (Smap_d.member_l I Z hw src dst jmap (nat o ow) im).mp (eq ▸ aq)
      exact_pack ⟨o,oN,⟨fn0_of_function_l kp (ds_empty_fun_l I empty),fun _ _ e => e.elim fun x hx => (empty x hx.2).elim⟩,
        Q',im,oq⟩
    · have sS := pool.function.input_mem_of_pairMember sU
      obtain_dep ⟨w,_,sw⟩ := seeds.function.2.2 s sS
      obtain_dep ⟨m,l,v,q,i,X₁,A₁,π₁,z₁,W₁,α₁,g,Y₁,a,_,_,R₁,D₀,D₁,U₁,ml,fs₁,mv,vq,last,iz,hg,gy,aV,_,_,
        seq,_,meas,_⟩ := seeds.marked_measure_l Z CM letters dsc bad p work empty code budget.power budget.cardinal
          succ budget.closed γη budget.rank budget.regular.isLimitOrdinal budget.omega bound
          tree hist root cut fh sh sw
      have ln := (fn0_function_l kp fs₁).2.1.eq Z.1 (fn0_function_l kp fs).2.1
      subst l
      have mvh : Rd_entry_d m v h := mv.elim fun r hr => ⟨r,hr.1,sh r hr.2⟩
      have iw := (diag.model_domain i).mpr ⟨z₁,iz⟩
      obtain_dep ⟨k,ik⟩ := (cone.domain i).mp (mark mvh vq iw)
      obtain_dep ⟨_,_,_,r⟩ := hist.row_l Z last
      obtain_dep ⟨_,_,S₁,_,_,_,_,_,m₁,_,b₁,_,_,_,_⟩ := r
      have tV := b₁.source.transitive
      have kmap := cone.elementary i k z₁ W₁ S₁ ik iz m₁.1
      have gmap := diag.elementary o i g z W R₀ z₁ W₁ S₁ hg oz iz src.1 m₁.1
      obtain_dep ⟨b,bN,ab⟩ := kmap.1.1.2.2 a aV
      obtain_dep ⟨Y₂,_,yy₂⟩ := kmap.1.1.2.2 Y₁ (gmap.1.1.output_mem_of_pairMember gy)
      have yEq := jmap.1.1.1.2 Y Y₂ Y' (cone.commute o i g j k hg oj ik Y Y₁ Y₂ gy yy₂) yy
      have yk : Rd_entry_d Y₁ Y' k := yEq ▸ yy₂
      have kn := kmap.natural_l Z hw tV nt m₁ dst b₁.source.omega_mem
      have fb := (kmap.function_l Z hw tV nt m₁ dst (kn n nw) yk ab).mp seq.function
      have row₁ := meas.row_l Z hw nw cut fh sh ml fs mv vq hg seq
      have eqU := row₁.eq_l Z hw nw tab.function.1 diag cut sh ml fs mv vq (pool.row s U sU)
      have hit : M.mem Q U₁ := eqU.symm ▸ qU
      obtain_dep ⟨_,Q₁,qq,aq⟩ := (meas.decisions Q).mp hit
      obtain_dep ⟨Q',_,qi⟩ := kmap.1.1.2.2 Q₁ (gmap.1.1.output_mem_of_pairMember qq)
      have im := cone.commute o i g j k hg oj ik Q Q₁ Q' qq qi
      have bq := (Smap_d.member_l I Z hw m₁ dst kmap ab qi).mp aq
      refine_pack ⟨b,bN,⟨fb,?_⟩,Q',im,bq⟩
      intro n₀ y ny
      have nn := (fb.bound_l ny).1
      obtain_dep ⟨x,xY,nx⟩ := seq.function.2.1 n₀ nn
      obtain_dep ⟨y',_,xy⟩ := kmap.1.1.2.2 x (tV Y₁ (gmap.1.1.output_mem_of_pairMember gy) x xY)
      have jn := kn n₀ (hw.transitive kp n nw n₀ nn)
      have ny' := (kmap.entry_l Z hw tV nt m₁ dst jn xy ab).mp nx
      have ey := (fn0_function_l kp fb).1.2 n₀ y' y ny' ny
      obtain_dep ⟨l,s,w,D₀,f₀,u,p₀,i₀,g₀,nl,fs,sh,sw,wf,nu,ui,ig,fx⟩ := ((seq.coordinate n₀ x).mp nx).2
      have nw₀ : Rd_entry_d n₀ u h := nu.elim fun r hr => ⟨r,hr.1,sh r hr.2⟩
      have iω := (diag.order.bound i₀ i (diag.map_bound_l Z ig)).1
      obtain ⟨k₀,ik₀⟩ := (cone.domain i₀).mp (mark nw₀ ui iω)
      exact_pack ⟨l,s,w,D₀,f₀,u,p₀,i₀,k₀,nl,fs,sh,sw,wf,nu,ui,ik₀,
        cone.commute i₀ i g₀ k₀ k ig ik₀ ik f₀ x y fx (ey ▸ xy)⟩
  let ξ : Env M 5 := ⟨fun k => [Y',K,h,J,μ.Y].get k,fun _ => Y'⟩
  let φ : BinarySchema 5 := {code := closedₛ (td_limit_seed_m (.bound 6) (.bound 5) (.bound 4) (.bound 3)
    (.bound 2) (.bound 1) .newest)}
  have sat n b : φ.denote ξ n b ↔ Td_limit_seed_d μ.Y J h K Y' n b := readₛ td_limit_seed_sat_l Z Z ..
  have value {n x y} (a : Td_limit_seed_d μ.Y J h K Y' n x) (b : Td_limit_seed_d μ.Y J h K Y' n y) :
      x = y :=
    a.1.ext_l Z.1 b.1 (fun k kn => by
      obtain_dep ⟨v,_,kv⟩ := a.1.2.1 k kn
      obtain_dep ⟨w,_,kw⟩ := b.1.2.1 k kn
      have eq := Td_limit_coord_d.unique_l Z fh seeds.function cone.function legs (a.2 k v kv) (b.2 k w kw)
      exact ⟨v,kv,eq.symm ▸ kw⟩)
  obtain_dep ⟨B₀,fn,entries⟩ := ZF.exists_setFunctionFromTo_of_denote Z I φ ξ (source := ω) (target := N)
    (fun n nw => by
      obtain_dep ⟨Q,_,nQ⟩ := tests.2.1 n nw
      obtain_dep ⟨b,_,h,_⟩ := total n Q nQ
      exact ⟨b,(sat n b).mpr h⟩)
    (fun n _ x y hx hy => value ((sat n x).mp hx) ((sat n y).mp hy))
    (fun n b nw hb => by
      obtain_dep ⟨Q,_,nQ⟩ := tests.2.1 n nw
      obtain_dep ⟨a,aN,h,_⟩ := total n Q nQ
      exact value h ((sat n b).mp hb) ▸ aN)
  have seed n b (nb : Rd_entry_d n b B₀) := (sat n b).mp ((entries n b).mp nb).2
  have coherent n m b a (nm : M.mem n m) (nb : Rd_entry_d n b B₀) (ma : Rd_entry_d m a B₀) :
      M.MemberSubset b a := by
    have mω := fn.input_mem_of_pairMember ma
    intro p hp
    obtain_dep ⟨k,kn,x,_,pair⟩ := (seed n b nb).1.1 p hp
    have km := ((hw.isOrdinal kp).mem mω).transitive n nm k kn
    obtain_dep ⟨y,_,ky⟩ := (seed m a ma).1.2.1 k km
    have eq := Td_limit_coord_d.unique_l Z fh seeds.function cone.function legs
      ((seed n b nb).2 k x ⟨p,pair,hp⟩) ((seed m a ma).2 k y ky)
    obtain_dep ⟨q,pair',hq⟩ := ky
    exact (kpair_unique_l M Z.1 (eq ▸ pair) pair').symm ▸ hq
  apply Classical.byContradiction
  intro no
  obtain_dep ⟨β,r,bW,rW,rk⟩ := rank no
  apply td_thread_rank_false_l Z hw tr nt src dst jmap wW cW aW tW bW rW yy tests read rk
    (fn0_of_function_l kp fn) ?_ coherent
  intro n b nb
  refine ⟨(seed n b nb).1,fun Q nQ => ?_⟩
  obtain_dep ⟨a,_,h,Q',im,aq⟩ := total n Q nQ
  exact ⟨Q',im,value h (seed n b nb) ▸ aq⟩

end YesMetaZFC.SetTheory.LargeCardinal
end _merged_1_MarkedThreadLimit
