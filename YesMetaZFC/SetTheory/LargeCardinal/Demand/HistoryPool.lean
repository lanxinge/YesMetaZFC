import YesMetaZFC.SetTheory.LargeCardinal.Demand.BranchDepth
import YesMetaZFC.SetTheory.Card.FiniteSequenceCountable
import YesMetaZFC.SetTheory.Card.CountableUnion

/-! # 共用响应表的实际可数有限历史族 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal Descriptive
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

set_predicate Td_history_eval_d / td_history_eval_m (ω X K r a f s) in M using Z, Z.1, I :=
  ⟪∃ n H, n ∈ ω ∧ Formula.satisfies_isDomain_iff(n,f) ∧
    Gi_d[true] (ω,X,K,r,a,f,H) ∧ rd_entry0_sat_l(n,s,H)⟫

/-- 一张实际函数表把每个有限输入送到它唯一的终点状态。 -/
structure Td_history_table_d (ω X K r a A F S L : M.Domain) : Prop where
  space : Fseq_space_d I ω A F
  function : M.IsSetFunctionFromTo I L F S
  values : ∀ f s, Rd_entry_d f s L ↔ M.mem f F ∧ Td_history_eval_d Z ω X K r a f s
  onto : M.IsSetSurjectiveOnto I L F S
  countable : M.CardinalLessOrEqual I A ω → M.CardinalLessOrEqual I S ω

theorem td_history_table_l (CM : M.Models ZFC) {ω A r X D K a F : M.Domain}
    (hw : M.IsOmega ω) (prod : M.IsCartesianProduct I D X A) (response : Fn0_d D X K)
    (root : M.mem r X) (ha : M.mem a A) (space : Fseq_space_d I ω A F) :
    ∃ S L, Td_history_table_d Z ω X K r a A F S L := by
  let ρ : Env M 5 := ⟨fun i => [ω,X,K,r,a].get i,fun _ => r⟩
  let φ : BinarySchema 5 := { code := closedₛ (td_history_eval_m (.bound 2) (.bound 3) (.bound 4) (.bound 5)
    (.bound 6) (.bound 1) .newest) }
  have sat f s : φ.denote ρ f s ↔ Td_history_eval_d Z (ω) X K r a f s := readₛ td_history_eval_sat_l Z ..
  have total f (hf : M.mem f F) : ∃ s, φ.denote ρ f s := by
    obtain_dep ⟨n,hn,fn⟩ := (space f).mp hf
    obtain_dep ⟨H,run⟩ := gi_exists_l Z (b := true) hw prod response root ha fn.1
      (fun _ _ e => fn.output_mem_of_pairMember e)
    obtain_dep ⟨s,_,ns⟩ := run.1.2.1 n hn
    exact ⟨s,(sat f s).mpr ⟨n,H,hn,fn.2.1,run,ns⟩⟩
  have unique f (hf : M.mem f F) s t (hs : φ.denote ρ f s) (ht : φ.denote ρ f t) : s = t := by
    obtain_dep ⟨_,_,fn⟩ := (space f).mp hf
    obtain_dep ⟨n,H,hn,dom,run,ns⟩ := (sat f s).mp hs
    obtain_dep ⟨m,J,_,dom',run',mt⟩ := (sat f t).mp ht
    have eq := dom.eq Z.1 dom'
    subst m
    exact run.agree_l Z hw (fn0_function_l (ZF.modelsKP Z) response).1 fn.1 run' hn
      (fun _ _ _ => Iff.rfl) s t ns mt
  obtain_dep ⟨S,range⟩ := ZF.exists_functionalImageOn Z φ ρ F total unique
  obtain_dep ⟨L,fn,values⟩ := ZF.exists_setFunctionFromTo_of_denote Z I φ ρ total unique
    (fun f s hf hs => (range s).mpr ⟨f,hf,hs⟩)
  have onto : M.IsSetSurjectiveOnto I L F S := fun s hs => by
    obtain_dep ⟨f,hf,fs⟩ := (range s).mp hs
    exact ⟨f,hf,(values f s).mpr ⟨hf,fs⟩⟩
  refine_pack ⟨S,L,space,fn,fun f s => (values f s).trans (and_congr_right fun _ => sat f s),onto,fun count => ?_⟩
  obtain_dep ⟨i,hi⟩ := ZFC.surjection_bound_l I CM fn onto
  obtain_dep ⟨j,hj⟩ := ZF.countable_fseq_l I Z hw count space
  exact ZF.exists_compositionInjection Z I hi hj

/-- 延长输入时，原轮号对应的状态逐字等于有限输入表中的值。 -/
theorem Td_history_table_d.prefix_l {ω X K r a A F S L f H n s p : M.Domain}
    (table : Td_history_table_d Z ω X K r a A F S L)
    (hw : M.IsOmega ω) (kf : M.IsSetFunction I K) (ff : M.IsSetFunctionFromTo I f ω A)
    (run : Gi_d Z true ω X K r a f H) (ns : Rd_entry_d n s H) (cut : M.IsRestrictionOf I p f n) :
    Rd_entry_d p s L := by
  have hn := (run.1.bound_l ns).1
  have fn := cut.isSetFunctionFromTo ff (hw.transitive (ZF.modelsKP Z) n hn)
  obtain_dep ⟨t,_,pt⟩ := table.function.2.2 p ((table.space p).mpr ⟨n,hn,fn⟩)
  obtain_dep ⟨m,J,_,dom,run',mt⟩ := ((table.values p t).mp pt).2
  have eq := dom.eq Z.1 fn.2.1
  subst m
  exact (run.prefix_l Z hw kf ff.1 run' hn cut s t ns mt).symm ▸ pt

structure Td_history_cut_d (T Q G E : M.Domain) (v : Fin 66 → M.Domain) : Prop where
  order : ∀ i j, M.mem j (v 6) → (Rd_entry_d i j T ↔ Rd_entry_d i j (v 7))
  models : ∀ i c, M.mem i (v 6) → (Rd_entry_d i c Q ↔ Rd_entry_d i c (v 8))
  maps : ∀ i j h, M.mem j (v 6) → (It_map_d G i j h ↔ It_map_d (v 9) i j h)
  moves : ∀ i j p, M.mem j (v 6) → M.SuccessorOf j i → (Rd_entry_d i p E ↔ Rd_entry_d i p (v 10))

noncomputable def Td_finite_history_d (ω S T Q G E : M.Domain) : Prop :=
  ∀ n, M.mem n ω → ∃ s, ∃ v : Fin 66 → M.Domain,
    M.mem s S ∧ Rt_tuple_d v s ∧ M.mem n (v 6) ∧ Td_history_cut_d T Q G E v

/-- 有限输入表读出的状态是原并树的精确有界历史。两个运行在早期输入相同，
    就共同使用此状态里的树边、模型码、嵌入图与已实施操作。 -/
theorem Td_history_table_d.stage_l {g : Fin 10 → M.Domain} {X K r a A F S L f H n : M.Domain}
    {U : Fin 6 → M.Domain} (table : Td_history_table_d Z (g 0) X K r a A F S L)
    (kf : M.IsSetFunction I K) (ff : M.IsSetFunctionFromTo I f (g 0) A)
    (run : Td_run_d Z g X K r a f H) (u : Td_union_d Z g H U) (nw : M.mem n (g 0)) :
    ∃ p s, ∃ v : Fin 66 → M.Domain, M.IsRestrictionOf I p f n ∧ Rd_entry_d p s L ∧ Rt_tuple_d v s ∧
      M.mem n (v 6) ∧ Td_history_cut_d (U 0) (U 1) (U 2) (U 3) v := by
  have hw := run.omega_l Z
  obtain_dep ⟨p,_,cut,_⟩ := ds_prefix_l I Z hw ff nw
  obtain_dep ⟨s,_,ns⟩ := run.recursion.1.2.1 n nw
  obtain_dep ⟨v,tuple,st⟩ := (run.rows n s ns).1
  have h := table.prefix_l Z hw kf ff run.recursion ns cut
  have entry {i a} (k : Fin 6) (e : Rd_entry_d i a (v (td_frame_idx_d ⟨8+k.val,by omega⟩))) :=
    u.entry_l Z ns tuple k e
  refine_pack ⟨p,s,v,cut,h,tuple,run.span_l Z ns ⟨v,tuple,rfl⟩,⟨u.restriction n s v ns tuple,?_,?_,?_⟩⟩
  · intro i c hi
    refine ⟨fun ic => ?_,fun ic => entry 1 ic⟩
    obtain_dep ⟨b,ib⟩ := (st.tree.diagram.model_domain i).mp hi
    exact u.tree.diagram.model_function.2 i b c (entry 1 ib) ic ▸ ib
  · intro i j a hj
    have lift {b} : It_map_d (v 9) i j b → It_map_d (U 2) i j b := fun ⟨p,pair,pa⟩ => ⟨p,pair,entry 2 pa⟩
    refine ⟨fun ha => ?_,lift⟩
    have ij := u.tree.diagram.map_bound_l Z ha
    obtain_dep ⟨b,hb⟩ := st.tree.diagram.map_l Z ((u.restriction n s v ns tuple i j hj).mp ij)
    exact u.tree.diagram.map_unique_l Z (lift hb) ha ▸ hb
  · intro i j b hj succ
    refine ⟨fun ib => ?_,fun ib => entry 3 ib⟩
    obtain_dep ⟨c,ic⟩ := (st.tree.move_domain i).mpr ⟨j,hj,succ⟩
    exact u.tree.move_function.2 i c b (entry 3 ic) ib ▸ ic

private theorem td_tuple_member_l {V p : M.Domain} (tr : M.TransitiveSet V) (hp : M.mem p V)
    {n} {a : Fin (n+1) → M.Domain} (h : Rt_tuple_d a p) : ∀ i, M.mem (a i) V := by
  induction n generalizing p with
  | zero =>
    intro i
    have eq : i = 0 := by omega
    exact eq.symm ▸ (show M.mem (a 0) V from (show p = a 0 from h) ▸ hp)
  | succ n ih =>
    obtain_dep ⟨q,pair,tail⟩ := h
    have inside x (hx : x = a 0 ∨ x = q) : M.mem x V := by
      obtain_dep ⟨u,up,xu⟩ := (kpair_union_l M pair x).mpr hx
      exact tr u (tr p hp u up) x xu
    exact Fin.cases (inside _ (.inl rfl)) (ih (inside _ (.inr rfl)) tail)

set_predicate Td_state_model_d / td_state_model_m (s i x) in M using Z.1 :=
  ⟪∃ Q, rt_coord_sat_l[(65 : Nat), (8 : Fin 66)] (s,Q) ∧ ep_at_sat_l(Q,i,x)⟫

private set_predicate Td_pool_entry_d / td_pool_entry_m (p x) in M using Z, Z.1 :=
  ⟪∃ s i, kpair0_sat_l(p,s,i) ∧ td_state_model_sat_l(s,i,x)⟫

private set_predicate Td_pool_member_d / td_pool_member_m (S x) in M using Z, Z.1 :=
  ⟪∃ s ∈ S, ∃ i, td_state_model_sat_l(s,i,x)⟫

structure Td_history_pool_d (ω X S V : M.Domain) : Prop where
  countable : M.CardinalLessOrEqual I X ω → M.CardinalLessOrEqual I S ω ∧ M.CardinalLessOrEqual I V ω
  objects : ∀ x, M.mem x V ↔ ∃ s, M.mem s S ∧ ∃ i, Td_state_model_d s i x

/-- 共用历史池覆盖每次实际运行的全部原阶段对象。 -/
theorem Td_history_pool_d.cover_l {ω S V X c T Q G E : M.Domain}
    (pool : Td_history_pool_d Z ω X S V) (tree : It_tree_d Z ω c ω T Q G E)
    (hist : Td_finite_history_d ω S T Q G E) :
    ∀ i a Y R, Rd_entry_d i a Q → KPair_d M a Y R → M.MemberSubset Y V := by
  intro i a Y R ia pair x hx
  obtain_dep ⟨s,v,hs,tp,iv,cut⟩ := hist i ((tree.diagram.model_domain i).mpr ⟨a,ia⟩)
  exact (pool.objects x).mpr ⟨s,hs,i,v 8,⟨v,tp,rfl⟩,a,Y,R,(cut.models i a iv).mp ia,pair,hx⟩

/-- 所有有限运行中出现的源对象合成一个实际集合。根可数时它统一可数。 -/
theorem Td_choice_d.history_models_l (CM : M.Models ZFC) {g : Fin 10 → M.Domain} {A r X D K a F S L : M.Domain}
    (h : Td_choice_d Z g A r X D K) (zero : Rt_coord_d (12 : Fin 66) r (g 2))
    (empty : ∀ x, ¬ M.mem x (g 2)) (table : Td_history_table_d Z (g 0) X K r a A F S L)
    (root : Smdl_d I (g 1) (g 3) (g 4)) :
    ∃ V, (∀ x, M.mem x V ↔ ∃ s, M.mem s S ∧ ∃ i, Td_state_model_d s i x) ∧
      (M.CardinalLessOrEqual I A (g 0) → M.CardinalLessOrEqual I (g 3) (g 0) → M.CardinalLessOrEqual I V (g 0)) := by
  have hw := h.initial.elim fun _ h => h.2.tree.omega
  have state s (hs : M.mem s S) : Td_state_code_d Z g s := by
    obtain_dep ⟨f,_,fs⟩ := table.onto s hs
    obtain_dep ⟨n,H,_,_,run,ns⟩ := ((table.values f s).mp fs).2
    exact ((h.validate_l Z zero empty run).rows n s ns).1
  obtain_dep ⟨U,tr,sU⟩ := KPi.transitive_cover_l (ZF.models_kpi_l Z) S
  have inside s i x (hs : M.mem s S) (hx : Td_state_model_d s i x) : M.mem x U := by
    obtain_dep ⟨Q,⟨v,t,eq⟩,c,Y,R,ic,pair,xy⟩ := hx
    have qU := eq ▸ td_tuple_member_l tr (tr S sU s hs) t (8 : Fin 66)
    have cU := (rd_entry_transitive_l tr qU ic).2
    obtain_dep ⟨p,pc,yp⟩ := (kpair_union_l M pair Y).mpr (.inl rfl)
    exact tr Y (tr p (tr c cU p pc) Y yp) x xy
  let ρ : Env M 1 := ⟨fun _ => S,fun _ => S⟩
  let φ : UnarySchema 1 := { code := closedₛ td_pool_member_m (.bound 1) .newest }
  have sat x : φ.denote ρ x ↔ Td_pool_member_d S x := readₛ td_pool_member_sat_l Z ..
  obtain_dep ⟨V,sep⟩ := ZF.separation_exists_d Z φ ρ U
  have mem x : M.mem x V ↔ ∃ s, M.mem s S ∧ ∃ i, Td_state_model_d s i x :=
    (sep x).trans ⟨fun h => (sat x).mp h.2,fun ⟨s,hs,i,h⟩ => ⟨inside s i x hs h,(sat x).mpr ⟨s,hs,i,h⟩⟩⟩
  refine ⟨V,mem,fun aω xω => ?_⟩
  obtain_dep ⟨J,prod⟩ := ZF.exists_cartesianProduct Z I S (g 0)
  obtain_dep ⟨id,ident⟩ := ZF.exists_identityBijection Z I (g 0)
  have countJ := ZF.countable_product_l I Z hw (table.countable aω) ⟨id,ident.1⟩ prod
  let η : Env M 0 := ⟨Fin.elim0,fun _ => S⟩
  let ψ : BinarySchema 0 := { code := closedₛ td_pool_entry_m (.bound 1) .newest }
  have read p x : ψ.denote η p x ↔ Td_pool_entry_d p x := readₛ td_pool_entry_sat_l Z ..
  apply ZFC.countable_cover_l I CM hw ψ η countJ (X := V)
  · intro p hp C fibers
    obtain_dep ⟨s,hs,i,iw,pair⟩ := (prod p).mp hp
    obtain_dep ⟨v,t,valid⟩ := state s hs
    have desc x : ψ.denote η p x ↔ Ep_at_d (v 8) i x := by
      refine (read p x).trans ⟨?_,fun h => ⟨s,i,pair,v 8,⟨v,t,rfl⟩,h⟩⟩
      rintro ⟨s',i',pair',Q,coord,h⟩
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M pair pair'
      exact (coord.read_l v t).symm ▸ h
    by_cases hi : M.mem i (v 6)
    · obtain_dep ⟨c,Y,R,ic,mdl⟩ := valid.tree.diagram.model_l Z hi
      obtain_dep ⟨U,fQ⟩ := valid.tree.diagram.family_l Z
      have eq : C = Y := Z.1.eq_of_same_members C Y fun x => (fibers x).trans ⟨fun h =>
        (ep_at_read_l fQ ic mdl.1).mp ((desc x).mp h.2),fun xy => by
          have hx := (ep_at_read_l fQ ic mdl.1).mpr xy
          exact ⟨(mem x).mpr ⟨s,hs,i,v 8,⟨v,t,rfl⟩,hx⟩,(desc x).mpr hx⟩⟩
      have short : M.MemberSubset (v 6) (g 0) := fun _ h => (hw.isOrdinal (ZF.modelsKP Z)).transitive
        (v 6) (by obtain_dep ⟨m,hm,mw⟩ := hw.1.2 (v 5) valid.finite; exact hm.eq Z.1 valid.successor ▸ mw) _ h
      exact eq.symm ▸ it_countable_l Z valid.tree short root xω i c Y R ic mdl.1
    · exact ZF.exists_inclusionInjection Z I (source := C) (target := g 0) (fun x hx => by
        obtain_dep ⟨c,_,_,ic,_,_⟩ := (desc x).mp ((fibers x).mp hx).2
        exact (hi ((valid.tree.diagram.model_domain i).mpr ⟨c,ic⟩)).elim)
  · intro x hx
    obtain_dep ⟨s,hs,i,Q,coord,here⟩ := (mem x).mp hx
    obtain_dep ⟨v,t,valid⟩ := state s hs
    have ei := coord.read_l v t
    obtain_dep ⟨c,_,_,ic,_,_⟩ := ei.symm ▸ here
    have iω := (hw.isOrdinal (ZF.modelsKP Z)).transitive (v 6)
      (by obtain_dep ⟨m,hm,mw⟩ := hw.1.2 (v 5) valid.finite; exact hm.eq Z.1 valid.successor ▸ mw) i
      ((valid.tree.diagram.model_domain i).mpr ⟨c,ic⟩)
    obtain_dep ⟨p,pair⟩ := (I).total s i
    exact ⟨p,(prod p).mpr ⟨s,hs,i,iω,pair⟩,(read p x).mpr ⟨s,i,pair,Q,coord,here⟩⟩

end YesMetaZFC.SetTheory.LargeCardinal
