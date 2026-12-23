import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.InternalTable
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.StepSyntax

/-! # 不依赖所选分支的低段测试
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X c e R S j d d' g P i x y a b r δ A V n h D : M.Domain}
variable {u w α μ Q s T U W G V' W' ν O m : M.Domain}

variable (k₀ : M.Models KP) in
/-- d 的测试域与此后一切更高的命中站相符。这个条件只读树和 d，
与选取两条枝及待反射的参数无关。 -/
set_predicate Itv_stable_d / itv_stable_m (ω T O G R δ d V) in M using k₀,k₀.1 :=
  ⟪d ∈ δ ∧ Itv_station_d(ω,T,O,G,R,d,V) ∧ ω ∈ d ∧ Ra_card_d(d,V) ∧
    ∀ μ ∈ δ, d ∈ μ → ∀ W, Itv_station_d(ω,T,O,G,R,μ,W) → ea_agree_sat_l(ω,d,V,W)⟫

section
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

theoremₛ Itv_adjacent_d.agree_l (adj : Itv_adjacent_d k ω O A d μ V U h) :
    Ea_agree_d ω d V U := by
  haveₛ⟨_,_,_,_,_,_,_,_,_,dm,ml,edge,_,_,_,_,_,_,owner⟩ := adj
  haveₛ⟨_,_,_,_,_,_,_,_,_,_,one,two,_⟩ := owner
  have next := two.mono_l Z ((edge.length.mem ml).transitive _ dm)
  exact fun n D X nw sp sub => (one _ _ _ nw sp sub).symm.trans (next _ _ _ nw sp sub)

end

private set_predicate Itv_keep_d / itv_keep_m (ω T O G R g n d V m) in M using (Extensional M) :=
  ⟪n ∈ m → ∀ μ W, rd_entry0_sat_l(m,μ,g) → Itv_station_d(ω,T,O,G,R,μ,W) →
    ea_agree_sat_l(ω,d,V,W)⟫

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (tree : It_tree_d Z ω c α T O G R)
    (models : ∀ i e, Rd_entry_d i e O → It_mem_d I e)
include tree models
variable (sel : Itp_selected_parent_d ω α T O G R)
include sel
variable (ordered : Itp_length_order_d O R)
include ordered

/-- 较高坐标的最早命中站也不会更早。沿操作顺序向前取回较低的测试。 -/
theoremₛ Itv_station_d.backward_l (sv : Itv_station_d ω T O G R d V)
    (sw : Itv_station_d ω T O G R μ W) (dm : M.mem d μ) : Ea_subset_d ω d W V := by
  haveₛ⟨i,b,S,first,ib,key⟩ := sv
  haveₛ⟨j,e,Q,second,je,tag⟩ := sw
  have order := tree.diagram.order
  have ja := second.1.index_l Z tree
  have le := (order.ordinal.compare_eq_l Z.1 ja (first.1.index_l Z tree)).imp_right fun h =>
    h.resolve_left fun ji => first.2 _ ji (second.1.lower_l CM tree models dm)
  haveₛ⟨_,family⟩ := tree.diagram.family_l Z
  intro n D X nw sp sub xw
  exact (ep_at_read_l family ib key).mp (first.1.return_l CM tree models sel ordered
    (.inl rfl) le ja ((ep_at_read_l family je tag).mpr xw) nw fun _ y => (sp _).mp (sub _ y))

omit sel ordered in
theoremₛ Itv_stable_d.source_l (stable : Itv_stable_d ω T O G R δ d V) :
    ∃ K S, Ep_source_d I ω d K V S := by
  haveₛ⟨_,⟨i,b,S,first,ib,key⟩,wd,card,_⟩ := stable
  haveₛ⟨V',S',_,mv,src⟩ := (tree.sources _ _ ib).mem_l Z (models _ _ ib)
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M key mv.1.1
  haveₛ⟨K,full⟩ := src.rebase_l card.1 (card.2.1.transitive _ wd)
    (sc_ordinal_small_l Z tree.omega src.transitive mv src.theory card.1 card.2.1)
  exact ⟨K,S,full⟩

variable (cf : M.IsCofinalOrdinalSequence I g ω δ)
    (links : ∀ ⦃n m d d'⦄, M.SuccessorOf m n → Rd_entry_d n d g → Rd_entry_d m d' g →
      Itv_link_d k ω T O G R P A d d')
include cf links

private theoremₛ Itv_station_d.keep_l (nd : Rd_entry_d n d g)
    (sv : Itv_station_d ω T O G R d V) :
    ∀ m, M.mem m ω → Itv_keep_d ω T O G R g n d V m := by
  have hw := tree.omega
  have dom := cf.2.1.1.1.2.2
  have nw := (dom n).mpr ⟨d,nd⟩
  apply hw.induction (Itv_keep_d ω T O G R g n d V)
  · obtainₛ D,read := ⟪m ∈ ω | Itv_keep_d(ω,T,O,G,R,g,n,d,V,m)⟫
    exact ⟨D,read⟩
  · exact fun _ zero nz => (zero _ nz).elim
  intro r rw ih m rm nm μ W mm sw
  haveₛ⟨u,ru⟩ := (dom _).mp rw
  haveₛ⟨U,W',h,su,sw',adj⟩ := (links rm ru mm).sources_l CM tree models sel ordered
  obtain rfl := sw.unique_l Z tree sw'
  have step := adj.agree_l Z
  rcases (rm n).mp nm with nr | eq
  · have du := cf.2.1.2 _ nw _ rw nr _ _ nd ru
    have low := step.mono_l Z ((cf.1.1.mem (cf.2.2.2 _ rw _ ru)).transitive _ du)
    have prev := ih nr u U ru su
    exact fun _ _ _ w s b => (prev _ _ _ w s b).trans (low _ _ _ w s b)
  obtain rfl := Z.1.eq_of_same_members _ _ eq
  obtain rfl := cf.2.1.1.1.2.1.2 _ _ _ nd ru
  obtain rfl := sv.unique_l Z tree su
  exact step

/-- 任给更高的站，先沿交错列越过它，再向前回收。
这样得到的是与整棵树有关的稳定性，而非只在所选列上成立。 -/
theoremₛ Itv_station_d.stable_l (nd : Rd_entry_d n d g)
    (sv : Itv_station_d ω T O G R d V) : Itv_stable_d ω T O G R δ d V := by
  have dom := cf.2.1.1.1.2.2
  have nw := (dom _).mpr ⟨d,nd⟩
  haveₛ⟨m,nm,mw⟩ := tree.omega.1.2 _ nw
  haveₛ⟨e,me⟩ := (dom _).mp mw
  haveₛ⟨V',_,_,sv',_,adj⟩ := (links nm nd me).sources_l CM tree models sel ordered
  obtain rfl := sv.unique_l Z tree sv'
  obtain ⟨wd,card,_⟩ := adj.critical_l Z
  refine ⟨cf.2.2.2 _ nw _ nd,sv,wd,card,?_⟩
  intro μ md dm W sw
  haveₛ⟨Q,range,join⟩ := cf.2.2.1.2.2
  haveₛ⟨ν,vq,mv⟩ := (join _).mp md
  haveₛ⟨r,rv⟩ := (range _).mp vq
  have rw := (dom _).mpr ⟨ν,rv⟩
  have ov := cf.1.1.mem (cf.2.2.2 _ rw _ rv)
  have dv := ov.transitive _ mv _ dm
  have nr : M.mem n r := by
    rcases (tree.omega.isOrdinal k).compare_eq_l Z.1 nw rw with eq | lt | gt
    · subst r
      exact (KP.mem_irrefl_d k _ (cf.2.1.1.1.2.1.2 _ _ _ nd rv ▸ dv)).elim
    · exact lt
    exact (KP.mem_irrefl_d k _ (ov.transitive _ dv _ (cf.2.1.2 _ rw _ nw gt _ _ rv nd))).elim
  haveₛ⟨l,rl,lw⟩ := tree.omega.1.2 _ rw
  haveₛ⟨a,la⟩ := (dom _).mp lw
  haveₛ⟨U,_,_,su,_⟩ := (links rl rv la).sources_l CM tree models sel ordered
  have keep := sv.keep_l CM tree models sel ordered cf links nd _ rw nr ν U rv su
  have back := sv.backward_l CM tree models sel ordered sw dm
  have down := (sw.backward_l CM tree models sel ordered su mv).mono_l Z ((ov.mem mv).transitive _ dm)
  exact fun _ _ _ w s b => ⟨fun x => down _ _ _ w s b ((keep _ _ _ w s b).mp x),back _ _ _ w s b⟩

end YesMetaZFC.SetTheory.LargeCardinal
