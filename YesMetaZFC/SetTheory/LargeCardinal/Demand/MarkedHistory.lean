import YesMetaZFC.SetTheory.LargeCardinal.Demand.HistoryPool
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.BranchVectorRank
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.BranchPrefixCode

/-! # 同一响应表的共尾标记历史 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal Descriptive
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 字母保存一个实际输入初段及其标记。状态由共用响应表唯一确定。 -/
set_predicate Td_mark_row_d / td_mark_row_m (L n u) in M using Z, Z.1, I :=
  ⟪∃ p i s h, kpair0_sat_l(u,p,i) ∧ n ∈ i ∧ Formula.satisfies_isDomain_iff(i,p) ∧
    rd_entry0_sat_l(p,s,L) ∧ rt_coord_sat_l[(65 : Nat), (6 : Fin 66)] (s,h) ∧ i ∈ h⟫

/-- 在较晚的实际状态内读出树边，同时检查两个输入初段的相容性。 -/
set_predicate Td_mark_link_d / td_mark_link_m (L u v) in M using Z.1 :=
  ⟪∃ p i q j s T, kpair0_sat_l(u,p,i) ∧ kpair0_sat_l(v,q,j) ∧ p ⊆ q ∧ i ∈ j ∧
    rd_entry0_sat_l(q,s,L) ∧ rt_coord_sat_l[(65 : Nat), (7 : Fin 66)] (s,T) ∧ rd_entry0_sat_l(i,j,T)⟫

set_predicate Td_mark_word_d / td_mark_word_m (L f) in M using Z, Z.1, I :=
  ⟪(∀ n u, rd_entry0_sat_l(n,u,f) → td_mark_row_sat_l(L,n,u)) ∧
    (∀ n m u v, n ∈ m → rd_entry0_sat_l(n,u,f) → rd_entry0_sat_l(m,v,f) → td_mark_link_sat_l(L,u,v))⟫

structure Td_mark_tree_d (ω F L Y B D : M.Domain) : Prop where
  alphabet : M.IsCartesianProduct I Y F ω
  words : Fseq_space_d I ω Y B
  tree : Tree_d B D
  nodes : ∀ f, M.mem f D ↔ M.mem f B ∧ Td_mark_word_d Z L f

/-- 所有有限检查都在一棵实际树内，取前缀只删除检查。 -/
theorem td_mark_tree_l {ω F L : M.Domain} (hw : M.IsOmega ω) :
    ∃ Y B D, Td_mark_tree_d Z ω F L Y B D := by
  obtain_dep ⟨Y,product⟩ := ZF.exists_cartesianProduct Z I F ω
  obtain_dep ⟨B,words⟩ := ZF.fseq_space_exists_l I Z hw Y
  let ρ : Env M 1 := ⟨fun _ => L,fun _ => L⟩
  let φ : UnarySchema 1 := { code := closedₛ td_mark_word_m (.bound 1) .newest }
  obtain_dep ⟨D,sep⟩ := ZF.separation_exists_d Z φ ρ B
  have nodes f : M.mem f D ↔ M.mem f B ∧ Td_mark_word_d Z L f :=
    (sep f).trans (and_congr_right fun _ => readₛ td_mark_word_sat_l Z ..)
  have push {f t n u : M.Domain} (sub : M.MemberSubset t f) : Rd_entry_d n u t → Rd_entry_d n u f :=
    fun ⟨p,pair,h⟩ => ⟨p,pair,sub p h⟩
  refine_pack ⟨Y,B,D,product,words,⟨fun f hf => ((nodes f).mp hf).1,?_⟩,nodes⟩
  intro f hf t ht sub
  have check := ((nodes f).mp hf).2
  exact (nodes t).mpr ⟨ht,fun n u nu => check.1 n u (push sub nu),
    fun n m u v nm nu mv => check.2 n m u v nm (push sub nu) (push sub mv)⟩

/-- 整枝等价于在实际无限列上逐行逐边检查。 -/
theorem Td_mark_tree_d.branch_iff_l {ω F L Y B D f : M.Domain}
    (t : Td_mark_tree_d Z ω F L Y B D) (hw : M.IsOmega ω) (ff : M.IsSetFunctionFromTo I f ω Y) :
    Branch_d B D f ↔ Td_mark_word_d Z L f := by
  constructor
  · intro branch
    have front {n m : M.Domain} (mw : M.mem m ω) (nm : M.mem n m) :
        ∃ p k, M.SuccessorOf k m ∧ M.mem p D ∧ M.IsRestrictionOf I p f k ∧ M.mem n k := by
      obtain_dep ⟨k,su,kw⟩ := hw.1.2 m mw
      obtain_dep ⟨p,hp,cut⟩ := (tree_branch_l I Z hw t.words ff).mp branch k kw
      exact_pack ⟨p,k,su,hp,cut,(su n).mpr (.inl nm)⟩
    refine ⟨?_,?_⟩
    · intro n u nu
      obtain_dep ⟨k,su,kw⟩ := hw.1.2 n (ff.input_mem_of_pairMember nu)
      obtain_dep ⟨p,hp,cut⟩ := (tree_branch_l I Z hw t.words ff).mp branch k kw
      exact (((t.nodes p).mp hp).2).1 n u ((cut.2 n u).mpr ⟨su.predecessor_mem,nu⟩)
    · intro n m u v nm nu mv
      obtain_dep ⟨p,k,su,hp,cut,nk⟩ := front (ff.input_mem_of_pairMember mv) nm
      exact (((t.nodes p).mp hp).2).2 n m u v nm
        ((cut.2 n u).mpr ⟨nk,nu⟩) ((cut.2 m v).mpr ⟨su.predecessor_mem,mv⟩)
  · intro all p hp sub
    have push {n u} (nu : Rd_entry_d n u p) : Rd_entry_d n u f :=
      nu.elim fun q h => ⟨q,h.1,sub q h.2⟩
    exact (t.nodes p).mpr ⟨hp,fun n u nu => all.1 n u (push nu),
      fun n m u v nm nu mv => all.2 n m u v nm (push nu) (push mv)⟩

private set_predicate Td_mark_input_d / td_mark_input_m (h k x) in M using Z.1 :=
  ⟪∃ n u p i, rd_entry0_sat_l(n,u,h) ∧ kpair0_sat_l(u,p,i) ∧ rd_entry0_sat_l(k,x,p)⟫

/-- 对每行读出实际输入初段，取精确的函数图并；每个内部坐标至迟在本行出现。 -/
private theorem td_mark_input_l {ω A F L Y h : M.Domain} (hw : M.IsOmega ω)
    (space : Fseq_space_d I ω A F) (pair : M.IsCartesianProduct I Y F ω)
    (hh : M.IsSetFunctionFromTo I h ω Y) (valid : Td_mark_word_d Z L h) :
    ∃ f, M.IsSetFunctionFromTo I f ω A ∧
      ∀ n u p i, Rd_entry_d n u h → KPair_d M u p i → M.IsRestrictionOf I p f i := by
  have length {n u p i} (nu : Rd_entry_d n u h) (pu : KPair_d M u p i) :
      M.mem n i ∧ M.IsSetFunctionFromTo I p i A := by
    obtain_dep ⟨a,ha,b,_,ab⟩ := (pair u).mp (hh.output_mem_of_pairMember nu)
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M ab pu
    obtain_dep ⟨p,j,s,d,up,ni,dom,_⟩ := valid.1 n u nu
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M up pu
    obtain_dep ⟨k,_,fn⟩ := (space p).mp ha
    exact ⟨ni,(fn.2.1.eq Z.1 dom) ▸ fn⟩
  have mono {n m u v p q i j} (nm : M.mem n m) (nu : Rd_entry_d n u h) (mv : Rd_entry_d m v h)
      (pu : KPair_d M u p i) (qv : KPair_d M v q j) : M.MemberSubset p q := by
    obtain_dep ⟨a,b,c,d,_,_,ua,vc,sub,_⟩ := valid.2 n m u v nm nu mv
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M ua pu
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M vc qv
    exact sub
  let ρ : Env M 1 := ⟨fun _ => h,fun _ => h⟩
  let φ : BinarySchema 1 := { code := closedₛ td_mark_input_m (.bound 2) (.bound 1) .newest }
  have sat k x : φ.denote ρ k x ↔ Td_mark_input_d h k x := readₛ td_mark_input_sat_l Z ..
  have push {p q k x : M.Domain} (sub : M.MemberSubset p q) (kx : Rd_entry_d k x p) : Rd_entry_d k x q :=
    kx.elim fun a h => ⟨a,h.1,sub a h.2⟩
  obtain_dep ⟨f,ff,read⟩ := ZF.exists_setFunctionFromTo_of_denote Z I φ ρ (source := ω) (target := A)
    (fun n hn => by
      obtain_dep ⟨u,hu,nu⟩ := hh.2.2 n hn
      obtain_dep ⟨p,_,i,_,pu⟩ := (pair u).mp hu
      obtain_dep ⟨ni,fp⟩ := length nu pu
      obtain_dep ⟨x,_,nx⟩ := fp.2.2 n ni
      exact ⟨x,(sat n x).mpr ⟨n,u,p,i,nu,pu,nx⟩⟩)
    (fun k _ x y hx hy => by
      obtain_dep ⟨n,u,p,i,nu,pu,kx⟩ := (sat k x).mp hx
      obtain_dep ⟨m,v,q,j,mv,qv,ky⟩ := (sat k y).mp hy
      rcases (hw.isOrdinal (ZF.modelsKP Z)).wellOrder.linear.compare n (hh.input_mem_of_pairMember nu)
        m (hh.input_mem_of_pairMember mv) with eq | nm | mn
      · obtain rfl := Z.1.eq_of_same_members n m eq
        obtain rfl := hh.1.2 n u v nu mv
        obtain ⟨rfl,rfl⟩ := kpair_injective_l M pu qv
        exact (length nu pu).2.1.2 k x y kx ky
      · exact (length mv qv).2.1.2 k x y (push (mono nm nu mv pu qv) kx) ky
      · exact (length nu pu).2.1.2 k x y kx (push (mono mn mv nu qv pu) ky))
    (fun k x _ hx => by
      obtain_dep ⟨_,_,_,_,nu,pu,kx⟩ := (sat k x).mp hx
      exact (length nu pu).2.output_mem_of_pairMember kx)
  refine ⟨f,ff,fun n u p i nu pu => (ds_restrict_iff_l I (length nu pu).2 ff.1).mpr ?_⟩
  intro z hz
  obtain_dep ⟨k,x,kx⟩ := (length nu pu).2.1.1 z hz
  have kw := hw.transitive (ZF.modelsKP Z) i
    (by obtain_dep ⟨a,_,b,bw,pr⟩ := (pair u).mp (hh.output_mem_of_pairMember nu)
        exact (kpair_injective_l M pr pu).2 ▸ bw)
    k ((length nu pu).2.input_mem_of_pairMember ⟨z,kx,hz⟩)
  obtain_dep ⟨z',pr,zf⟩ := (read k x).mpr ⟨kw,(sat k x).mpr ⟨n,u,p,i,nu,pu,⟨z,kx,hz⟩⟩⟩
  exact kpair_unique_l M Z.1 pr kx ▸ zf

/-- 恢复的迭代枝恰为标记的树序下闭包，每一行仍读取原表的精确限制。 -/
structure Td_mark_trace_d (ω L h f B T Q G E : M.Domain) : Prop where
  branch : It_branch_d ω T B
  closure : ∀ k, M.mem k B ↔ ∃ n u p i, Rd_entry_d n u h ∧ KPair_d M u p i ∧ Rd_entry_d k i T
  records : ∀ n u p i s, Rd_entry_d n u h → KPair_d M u p i → Rd_entry_d p s L →
    M.mem i B ∧ M.IsRestrictionOf I p f i ∧
    ∃ v : Fin 66 → M.Domain, Rt_tuple_d v s ∧ M.mem i (v 6) ∧ Td_history_cut_d T Q G E v

/-- 整枝的相容输入合成原运行。每个标记处都读回同一张表的精确有限历史。 -/
theorem Td_mark_tree_d.run_l {g : Fin 10 → M.Domain} {A X D K r a F S L Y C V h : M.Domain}
    (t : Td_mark_tree_d Z (g 0) F L Y C V) (table : Td_history_table_d Z (g 0) X K r a A F S L)
    (choice : Td_choice_d Z g A r X D K) (zero : Rt_coord_d (12 : Fin 66) r (g 2))
    (empty : ∀ x, ¬ M.mem x (g 2)) (ha : M.mem a A)
    (hh : M.IsSetFunctionFromTo I h (g 0) Y) (path : Branch_d C V h) :
    ∃ f H B, ∃ U : Fin 6 → M.Domain, M.IsSetFunctionFromTo I f (g 0) A ∧
      Td_run_d Z g X K r a f H ∧ Td_union_d Z g H U ∧
      Td_mark_trace_d Z (g 0) L h f B (U 0) (U 1) (U 2) (U 3) := by
  have hw := choice.initial.elim fun _ h => h.2.tree.omega
  have valid := (t.branch_iff_l Z hw hh).mp path
  obtain_dep ⟨f,ff,restrict⟩ := td_mark_input_l Z hw table.space t.alphabet hh valid
  obtain_dep ⟨H,run⟩ := choice.run_l Z zero empty ha ff.1 (fun _ _ e => ff.output_mem_of_pairMember e)
  obtain_dep ⟨U,union⟩ := run.union_l Z
  obtain_dep ⟨_,v,_,fv,read⟩ := cl_pair_maps_l Z t.alphabet
  obtain_dep ⟨j,fj,proj⟩ := ZF.fseq_compose_l I Z fv hh
  have mark {n u p i} (nu : Rd_entry_d n u h) (pu : KPair_d M u p i) : Rd_entry_d n i j :=
    (proj.2 n i).mpr ⟨u,nu,(read u p i (hh.output_mem_of_pairMember nu) pu).2⟩
  have decode {n i} (ni : Rd_entry_d n i j) : ∃ u p, Rd_entry_d n u h ∧ KPair_d M u p i := by
    obtain_dep ⟨u,nu,ui⟩ := (proj.2 n i).mp ni
    obtain_dep ⟨p,_,k,_,pu⟩ := (t.alphabet u).mp (hh.output_mem_of_pairMember nu)
    have eq := fv.1.2 u k i (read u p k (hh.output_mem_of_pairMember nu) pu).2 ui
    exact ⟨u,p,nu,eq ▸ pu⟩
  have record {n u p i s} (nu : Rd_entry_d n u h) (pu : KPair_d M u p i) (ps : Rd_entry_d p s L) :
      ∃ v : Fin 66 → M.Domain, Rt_tuple_d v s ∧ M.mem i (v 6) ∧ Td_history_cut_d (U 0) (U 1) (U 2) (U 3) v := by
    have iw := fj.output_mem_of_pairMember (mark nu pu)
    obtain_dep ⟨p',s',v,cut,entry,tuple,inside,exactness⟩ := table.stage_l Z
      (fn0_function_l (ZF.modelsKP Z) choice.function).1 ff run union iw
    obtain rfl := (restrict n u p i nu pu).eq Z.1 cut
    obtain rfl := table.function.1.2 p s s' ps entry
    exact ⟨v,tuple,inside,exactness⟩
  have step n m i k (su : M.SuccessorOf m n) (ni : Rd_entry_d n i j) (mk : Rd_entry_d m k j) :
      M.mem i k ∧ Rd_entry_d i k (U 0) := by
    obtain_dep ⟨u,p,nu,pu⟩ := decode ni
    obtain_dep ⟨v,q,mv,qv⟩ := decode mk
    obtain_dep ⟨p',i',q',k',s,T,up,vq,_,lt,qs,coord,edge⟩ := valid.2 n m u v su.predecessor_mem nu mv
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M pu up
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M qv vq
    obtain_dep ⟨w,tuple,inside,cut⟩ := record mv vq qs
    have ie := (cut.order i k inside).mpr ((coord.read_l w tuple).symm ▸ edge)
    exact ⟨lt,ie⟩
  obtain_dep ⟨above,B,branch,include₀⟩ := it_cofinal_trace_l Z hw union.tree.diagram.order fj step
  refine_pack ⟨f,H,B,U,ff,run,union,branch,?_,fun n u p i s nu pu ps =>
    ⟨include₀ n i (mark nu pu),restrict n u p i nu pu,record nu pu ps⟩⟩
  intro k
  refine ⟨fun kb => ?_,fun ⟨n,u,p,i,nu,pu,ki⟩ => branch.down k i ki (include₀ n i (mark nu pu))⟩
  obtain_dep ⟨n,i,ni,ki⟩ := above k (branch.subset k kb)
  obtain_dep ⟨u,p,nu,pu⟩ := decode ni
  exact_pack ⟨n,u,p,i,nu,pu,branch.forward_l union.tree.diagram.order kb (include₀ n i ni) (.inr ki)⟩

set_predicate Td_mark_splice_d / td_mark_splice_m (f J n u) in M using Z.1, I :=
  ⟪∃ v p i k, rd_entry0_sat_l(n,v,J) ∧ kpair0_sat_l(v,i,k) ∧ kpair0_sat_l(u,p,i) ∧
    Formula.satisfies_isRestriction_iff(p,f,i)⟫

/-- 同一代表编号列给出标记历史树的实际分支，标记恰在代表所在的原阶段。 -/
theorem Td_mark_tree_d.prefix_codes_l {g : Fin 10 → M.Domain}
    {A X K r a F S L Y C V f H B A₀ S₀ x ν N J : M.Domain} {U : Fin 6 → M.Domain}
    (t : Td_mark_tree_d Z (g 0) F L Y C V) (table : Td_history_table_d Z (g 0) X K r a A F S L)
    (kf : M.IsSetFunction I K) (ff : M.IsSetFunctionFromTo I f (g 0) A)
    (run : Td_run_d Z g X K r a f H) (union : Td_union_d Z g H U)
    (branch : It_branch_d (g 0) (U 0) B)
    (code : It_prefix_codes_d Z (g 0) (g 2) (U 1) (U 2) B A₀ S₀ x ν N J) :
    ∃ h, M.IsSetFunctionFromTo I h (g 0) Y ∧ Branch_d C V h ∧
      (∀ n u, Rd_entry_d n u h ↔ Td_mark_splice_d Z f J n u) ∧
      Td_mark_trace_d Z (g 0) L h f B (U 0) (U 1) (U 2) (U 3) := by
  have hw := run.omega_l Z
  let ρ : Env M 2 := ⟨Fin.cases f (fun _ => J),fun _ => f⟩
  let φ : BinarySchema 2 := { code := closedₛ td_mark_splice_m (.bound 2) (.bound 3) (.bound 1) .newest }
  have sat n u : φ.denote ρ n u ↔ Td_mark_splice_d Z f J n u := readₛ td_mark_splice_sat_l Z ..
  have letter {v i k} (h : M.mem v N) (pair : KPair_d M v i k) : M.mem i (g 0) ∧ M.mem k (g 0) := by
    obtain_dep ⟨i',hi,k',hk,pair'⟩ := (code.pair v).mp h
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M pair' pair
    exact ⟨hi,hk⟩
  obtain_dep ⟨h,fh,entry⟩ := ZF.exists_setFunctionFromTo_of_denote Z I φ ρ (source := g 0) (target := Y)
    (fun n nw => by
      obtain_dep ⟨v,vN,nv⟩ := code.function.2.2 n nw
      obtain_dep ⟨i,iw,k,_,vk⟩ := (code.pair v).mp vN
      obtain_dep ⟨p,_,rp,_⟩ := ds_prefix_l I Z hw ff iw
      obtain_dep ⟨u,up⟩ := (I).total p i
      exact ⟨u,(sat n u).mpr ⟨v,p,i,k,nv,vk,up,rp⟩⟩)
    (fun n _ u u' hu hu' => by
      obtain_dep ⟨v,p,i,k,nv,vk,up,rp⟩ := (sat n u).mp hu
      obtain_dep ⟨w,q,j,l,nw,wl,uq,rq⟩ := (sat n u').mp hu'
      obtain rfl := code.function.1.2 n v w nv nw
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M vk wl
      obtain rfl := rp.eq Z.1 rq
      exact kpair_unique_l M Z.1 up uq)
    (fun n u _ hu => by
      obtain_dep ⟨v,p,i,k,nv,vk,up,rp⟩ := (sat n u).mp hu
      have iw := (letter (code.function.output_mem_of_pairMember nv) vk).1
      exact (t.alphabet u).mpr ⟨p,(table.space p).mpr ⟨i,iw,
        rp.isSetFunctionFromTo ff (hw.transitive (ZF.modelsKP Z) i iw)⟩,i,iw,up⟩)
  have read n u : Rd_entry_d n u h ↔ Td_mark_splice_d Z f J n u :=
    (entry n u).trans ((and_congr_right fun _ => sat n u).trans
      ⟨And.right,fun v => ⟨by
        obtain_dep ⟨_,_,_,_,nv,_⟩ := v
        exact code.function.input_mem_of_pairMember nv,v⟩⟩)
  have record {p i : M.Domain} (iw : M.mem i (g 0)) (rp : M.IsRestrictionOf I p f i) :
      ∃ s, ∃ w : Fin 66 → M.Domain, Rd_entry_d p s L ∧ Rt_tuple_d w s ∧ M.mem i (w 6) ∧
        Td_history_cut_d (U 0) (U 1) (U 2) (U 3) w := by
    obtain_dep ⟨q,s,w,rq,qs,tuple,inside,cut⟩ := table.stage_l Z kf ff run union iw
    exact_pack ⟨s,w,(rq.eq Z.1 rp) ▸ qs,tuple,inside,cut⟩
  have tests {n v i k} (nv : Rd_entry_d n v J) (vk : KPair_d M v i k) :
      ∃ u b, It_prefix_decode_d ν v u ∧ KPair_d M u i b ∧ M.mem i B ∧ M.mem n i := by
    obtain_dep ⟨u,dec,test⟩ := code.row n v nv
    obtain_dep ⟨j,l,b',vl,uj,b'l⟩ := dec
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M vk vl
    obtain_dep ⟨j,b,m,c,X',R,w,z,d,A',S',e,ub,ib,ni,_⟩ := test
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M uj ub
    exact_pack ⟨u,b',⟨i,k,b',vk,uj,b'l⟩,uj,ib,ni⟩
  refine_pack ⟨h,fh,(t.branch_iff_l Z hw fh).mpr ⟨?_,?_⟩,read,branch,?_,?_⟩
  · intro n u nu
    obtain_dep ⟨v,p,i,k,nv,vk,up,rp⟩ := (read n u).mp nu
    obtain_dep ⟨_,_,_,_,ib,ni⟩ := tests nv vk
    obtain_dep ⟨s,w,ps,tuple,inside,_⟩ := record (branch.subset i ib) rp
    have dom := (rp.isSetFunctionFromTo ff (hw.transitive (ZF.modelsKP Z) i (branch.subset i ib))).2.1
    exact_pack ⟨p,i,s,w 6,up,ni,dom,ps,⟨w,tuple,rfl⟩,inside⟩
  · intro n m u v nm nu mv
    obtain_dep ⟨b,p,i,k,nb,bk,up,rp⟩ := (read n u).mp nu
    obtain_dep ⟨c,q,j,l,mc,cl,vq,rq⟩ := (read m v).mp mv
    obtain_dep ⟨s₀,a₀,ds₀,sa₀,ib,_⟩ := tests nb bk
    obtain_dep ⟨s₁,a₁,ds₁,sa₁,jb,_⟩ := tests mc cl
    obtain_dep ⟨i',j',a',b',_,_,_,_,_,sa',sb',ij,_⟩ := code.link n m b c s₀ s₁ nm nb mc ds₀ ds₁
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M sa₀ sa'
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M sa₁ sb'
    have iw := branch.subset i ib
    have jw := branch.subset j jb
    have ip := rp.isSetFunctionFromTo ff (hw.transitive (ZF.modelsKP Z) i iw)
    have jq := rq.isSetFunctionFromTo ff (hw.transitive (ZF.modelsKP Z) j jw)
    have sub := ds_prefix_mono_l I ip jq.1 rp rq
      ((hw.isOrdinal (ZF.modelsKP Z)).mem jw |>.transitive.memberSubset ij)
    obtain_dep ⟨s,w,qs,tuple,inside,cut⟩ := record jw rq
    have edge := branch.forward_l union.tree.diagram.order ib jb (.inr ij)
    exact_pack ⟨p,i,q,j,s,w 7,up,vq,sub,ij,qs,⟨w,tuple,rfl⟩,(cut.order i j inside).mp edge⟩

  · intro k
    refine ⟨fun kb => ?_,fun ⟨n,u,p,i,nu,up,ki⟩ => ?_⟩
    · obtain_dep ⟨u,_,ku⟩ := fh.2.2 k (branch.subset k kb)
      obtain_dep ⟨v,p,i,l,kv,vl,up,_⟩ := (read k u).mp ku
      obtain_dep ⟨_,_,_,_,ib,ki⟩ := tests kv vl
      exact_pack ⟨k,u,p,i,ku,up,branch.forward_l union.tree.diagram.order kb ib (.inr ki)⟩
    · obtain_dep ⟨v,q,j,l,nv,vl,uq,_⟩ := (read n u).mp nu
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M up uq
      obtain_dep ⟨_,_,_,_,ib,_⟩ := tests nv vl
      exact branch.down k i ki ib
  · intro n u p i s nu up ps
    obtain_dep ⟨v,q,j,l,nv,vl,uq,rq⟩ := (read n u).mp nu
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M up uq
    obtain_dep ⟨_,_,_,_,ib,_⟩ := tests nv vl
    obtain_dep ⟨s',w,ps',tuple,inside,cut⟩ := record (branch.subset i ib) rq
    obtain rfl := table.function.1.2 p s s' ps ps'
    exact_pack ⟨ib,rq,w,tuple,inside,cut⟩

set_option genCtorIdx false in set_option genInjectivity false in set_option genSizeOf false in
/-- 固定策略的原运行参数、响应表以及由该表分离出的实际标记历史树。 -/
structure Td_mark_context_m (M : Structure.{u}) where
  g : Fin 10 → M.Domain
  A : M.Domain
  X : M.Domain
  D : M.Domain
  K : M.Domain
  r : M.Domain
  a : M.Domain
  F : M.Domain
  L : M.Domain
  Y : M.Domain
  B : M.Domain
  T : M.Domain

structure Td_mark_pool_d (ω o c X C V : M.Domain) (p : Td_mark_context_m M) : Prop where
  history : Td_history_pool_d Z ω X C V
  time : p.g 0 = ω
  root : p.g 1 = c
  zero : p.g 2 = o
  root_carrier : p.g 3 = X
  root_cut : ∃ w B, Tg_root_cut_d I c X (p.g 4) w (p.g 5) B (p.g 8) (p.g 6) p.A
  initial : Rt_coord_d (12 : Fin 66) p.r (p.g 2)
  copy_base : ∃ v : Fin 66 → M.Domain, Rt_tuple_d v p.r ∧ (∀ x, ¬ M.mem x (v 5)) ∧
    (∀ x, M.mem x (v 0) → ¬ Rd_entry_d x (v 13) (v 1)) ∧ v 0 = X ∧ v 2 = c ∧ v 5 = o
  letter : M.mem p.a p.A
  choice : Td_choice_d Z p.g p.A p.r p.X p.D p.K
  table : Td_history_table_d Z (p.g 0) p.X p.K p.r p.a p.A p.F C p.L
  tree : Td_mark_tree_d Z (p.g 0) p.F p.L p.Y p.B p.T
  countable : M.CardinalLessOrEqual I X ω → M.CardinalLessOrEqual I p.Y ω

/-- 跨收缩和去标签保留精确的原运行，仍使用固定策略的同一个参数组。 -/
structure Td_mark_history_d (ω C T Q G E : M.Domain) (p : Td_mark_context_m M) : Prop where
  finite : Td_finite_history_d ω C T Q G E
  origin : ∃ f H, ∃ U : Fin 6 → M.Domain, M.IsSetFunctionFromTo I f (p.g 0) p.A ∧
    Td_run_d Z p.g p.X p.K p.r p.a f H ∧ Td_union_d Z p.g H U ∧
    U 0 = T ∧ U 1 = Q ∧ U 2 = G ∧ U 3 = E

/-- 从指定原运行和原枝读取投影代表的相容标记，不改变原运行。 -/
theorem Td_mark_pool_d.run_trace_l {ω o c X C V B A₀ S₀ x ν N J f H : M.Domain}
    {p : Td_mark_context_m M} {U : Fin 6 → M.Domain}
    (pool : Td_mark_pool_d Z ω o c X C V p)
    (ff : M.IsSetFunctionFromTo I f (p.g 0) p.A)
    (run : Td_run_d Z p.g p.X p.K p.r p.a f H) (union : Td_union_d Z p.g H U)
    (branch : It_branch_d ω (U 0) B) (code : It_prefix_codes_d Z ω o (U 1) (U 2) B A₀ S₀ x ν N J) :
    ∃ h, M.IsSetFunctionFromTo I h ω p.Y ∧ Branch_d p.B p.T h ∧
      Td_mark_trace_d Z ω p.L h f B (U 0) (U 1) (U 2) (U 3) ∧
      ∀ n u v q i j k, Rd_entry_d n u h → Rd_entry_d n v J → KPair_d M u q i → KPair_d M v j k → i = j := by
  have b : It_branch_d (p.g 0) (U 0) B := pool.time.symm ▸ branch
  have code' : It_prefix_codes_d Z (p.g 0) (p.g 2) (U 1) (U 2) B A₀ S₀ x ν N J := by
    simpa only [pool.time,pool.zero] using code
  obtain_dep ⟨h,fh,path,read,exactness⟩ := pool.tree.prefix_codes_l Z pool.table
    (fn0_function_l (ZF.modelsKP Z) pool.choice.function).1 ff run union b code'
  refine ⟨h,pool.time ▸ fh,path,pool.time ▸ exactness,fun n u v q i j k nu nv up vk => ?_⟩
  obtain_dep ⟨v',q',i',k',nv',vk',uq',_⟩ := (read n u).mp nu
  obtain rfl := code.function.1.2 n v v' nv nv'
  exact (kpair_injective_l M up uq').2.trans (kpair_injective_l M vk vk').1.symm

end YesMetaZFC.SetTheory.LargeCardinal
