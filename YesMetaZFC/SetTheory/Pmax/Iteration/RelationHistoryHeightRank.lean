import YesMetaZFC.SetTheory.Pmax.Iteration.RelationOrdinalHistory
import YesMetaZFC.SetTheory.Pmax.Condition.OrderCountable
import YesMetaZFC.Model.SetTheory.Relations.BoundedInterpretation
import YesMetaZFC.SetTheory.Collapse.RelationSequence
import YesMetaZFC.SetTheory.Pmax.Iteration.RelationHistoryNumericRank
import YesMetaZFC.SetTheory.Pmax.Iteration.RelationHistoryRankBound
import YesMetaZFC.SetTheory.Pmax.Condition.HistoryIterability
import YesMetaZFC.Model.SetTheory.Relations.NumericFormula

section _merged_0_RelationHistoryHeight
/-! # 原迭代末行的实际序数关系 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}

private noncomputable def il_height_ord0_m {n} (X R x : Term n) : Formula 1 n :=
  rr_rel0_m (KP.ord0_m (.newest : Term 1)) X R (fun _ => x)

@[simp] private theorem il_height_ord0_closed_l {n} (X R x : Term n)
    (hX : X.freeSupport = []) (hR : R.freeSupport = []) (hx : x.freeSupport = []) :
    (il_height_ord0_m X R x).FreeClosed :=
  rr_rel0_closed_l _ (KP.ord0_m_freeClosed _ rfl) X R _ hX hR (fun _ => hx)

private theorem il_height_ord0_sat_l (K : M.Models KP) {n} (ρ : Env M n) (X R x : Term n) :
    Formula.satisfies ρ (il_height_ord0_m X R x) ↔
      Rr_denote_d (kp_pair_l K) (X.eval ρ) (R.eval ρ) (KP.ord0_m .newest)
        (fun _ : Fin 1 => x.eval ρ) :=
  rr_rel0_sat_l K.1 (kp_pair_l K) _ (KP.ord0_m_freeClosed _ rfl) ρ X R _

variable (K : M.Models KP) in
set_predicate Il_height_edge0_d / il_height_edge0_m (X R g a b) in M using K, K.1 :=
  ⟪∃ x ∈ X, ∃ y ∈ X, rd_entry0_sat_l(x,a,g) ∧ rd_entry0_sat_l(y,b,g) ∧ rd_entry0_sat_l(x,y,R) ∧
    il_height_ord0_sat_l(X,R,x) ∧ il_height_ord0_sat_l(X,R,y)⟫

theorem il_height_edge0_delta_l {n} (X R g a b : Term n) : (il_height_edge0_m X R g a b).IsDelta0 :=
  .existsMem _ (.existsMem _ (.conj (rd_entry0_delta_l ..) (.conj (rd_entry0_delta_l ..)
    (.conj (rd_entry0_delta_l ..) (.conj (rr_rel0_delta_l ..) (rr_rel0_delta_l ..))))))

variable (K : M.Models KP) in
/-- ω 上的边表精确记录末行内部序数间的成员关系。未使用的编号没有边。 -/
set_predicate Il_height_edges0_d / il_height_edges0_m (ω X R g O) in M using K, K.1 :=
  ⟪Co_inj0_d(X,ω,g) ∧ (∀ p ∈ O, ∃ a ∈ ω, ∃ b ∈ ω, kpair0_sat_l(p,a,b)) ∧
    ∀ a ∈ ω, ∀ b ∈ ω, rd_entry0_sat_l(a,b,O) ↔ Il_height_edge0_d(X,R,g,a,b)⟫

theorem il_height_edges0_delta_l {n} (ω X R g O : Term n) :
    (il_height_edges0_m ω X R g O).IsDelta0 :=
  .conj (co_inj0_delta_l ..) (.conj (.forallMem _ (.existsMem _ (.existsMem _ (kpair0_delta_l ..))))
    (.forallMem _ (.forallMem _ (.iff (rd_entry0_delta_l ..) (il_height_edge0_delta_l ..)))))

variable (K : M.Models KP)
local_alias "I" => kp_pair_l K

theorem il_height_edges_exists_l {ω X R g : M.Domain} (inj : M.IsSetInjectionFromTo I g X ω) :
    ∃ O, Il_height_edges0_d K ω X R g O := by
  let φ : Delta0BinarySchema 3 := {
    code := closedₛ[il_height_edge0_m_freeClosed _ _ _ _ _ rfl rfl rfl rfl rfl] il_height_edge0_m (.bound 2) (.bound 3) (.bound 4) (.bound 1) .newest
    delta0 := deltaₛ il_height_edge0_delta_l .. }
  let ρ : Env M 3 := ⟨fun i => [X,R,g].get i,fun _ => X⟩
  obtain_dep ⟨O,read⟩ := rw_rel_exists_l K φ ρ ω
  refine ⟨O,(co_inj0_iff_l K).mpr inj,read.bounded_l,fun a aω b bω => ?_⟩
  have sat : φ.toBinarySchema.denote ρ a b ↔ Il_height_edge0_d K X R g a b :=
    readₛ il_height_edge0_sat_l K _ (.bound 2) (.bound 3) (.bound 4) (.bound 1) .newest
  exact (read.entry_l K).trans ((and_iff_right aω).trans ((and_iff_right bω).trans sat))

/-- 编号单射把数值边的下降还原为原生行的成员下降。 -/
theorem Il_height_edges0_d.wf_l {ω c X R g O : M.Domain}
    (h : Il_height_edges0_d K ω X R g O) (m : Smdl_d I c X R)
    (wf : WellFounded (smdl_structure_l I (R := R) m.2.1).mem) : Wf_rel_d ω O := by
  classical
  have inj := (co_inj0_iff_l K).mp h.1
  intro A sub ne
  obtain_dep ⟨a,aA⟩ := ne
  let N := smdl_structure_l I (R := R) m.2.1
  have minimum (x : N.Domain) : ∀ a, M.mem a A → Rd_entry_d x.val a g →
      ∃ b, M.mem b A ∧ ∀ t, M.mem t A → ¬ Rd_entry_d t b O := by
    induction x using wf.induction with
    | h x ih =>
      intro a aA xa
      by_cases e : ∃ t, M.mem t A ∧ Rd_entry_d t a O
      · obtain_dep ⟨t,tA,ta⟩ := e
        obtain_dep ⟨u,uX,v,vX,ut,va,uv,_,_⟩ := (h.2.2 t (sub t tA) a (sub a aA)).mp ta
        have eq := inj.2 v x.val a va xa
        have ux : Rd_entry_d u x.val R := eq ▸ uv
        exact ih ⟨u,uX⟩ ux t tA ut
      · exact ⟨a,aA,fun t tA ta => e ⟨t,tA,ta⟩⟩
  by_cases e : ∃ x, M.mem x X ∧ Rd_entry_d x a g
  · obtain_dep ⟨x,xX,xa⟩ := e
    exact minimum ⟨x,xX⟩ a aA xa
  · refine ⟨a,aA,fun t tA ta => ?_⟩
    obtain_dep ⟨_,_,x,xX,_,xa,_,_,_⟩ := (h.2.2 t (sub t tA) a (sub a aA)).mp ta
    exact e ⟨x,xX,xa⟩

/-- 在真实载体点上，有界序数读法与原行的内部序数公式一致。 -/
theorem il_height_ordinal_l {X R x : M.Domain} (hx : M.mem x X) :
    Rr_denote_d I X R (KP.ord0_m .newest) (fun _ : Fin 1 => x) ↔
    Rr_truth_d I X R (KP.ord0_m .newest) (fun _ : Fin 1 => x) := by
  let φ : Formula 1 1 := KP.ord0_m .newest
  have closed : φ.FreeClosed := KP.ord0_m_freeClosed _ rfl
  let nx : ∃ y, M.mem y X := ⟨x,hx⟩
  let N := smdl_structure_l I (R := R) nx
  let v : Fin 1 → N.Domain := fun _ => ⟨x,hx⟩
  let ρ : Env M 3 := ⟨fun i => [X,R,x].get i,fun _ => x⟩
  exact (rr_rel_anchor_sat_l I ⟨φ,closed⟩ ρ (.bound 0) (.bound 1) (fun _ => .bound 2)).symm.trans
    ((rr_rel_sat_l I nx φ closed ⟨v,fun _ => v 0⟩ ρ (.bound 0) (.bound 1) (fun _ => .bound 2)
      rfl rfl (fun _ => rfl)).trans (rr_truth_native_l I nx φ closed v).symm)

/-- 编号读取保持并反映指定传递行中的真实序数边。 -/
theorem Il_height_edges0_d.transport_l (Z : M.Models ZF) {ω c d X R Y S π g O β : M.Domain}
    (hw : M.IsOmega ω) (tr : M.TransitiveSet X) (src : Smem_d I c X R) (dst : Smdl_d I d Y S)
    (map : Smap_d I ω c d X Y π) (edges : Il_height_edges0_d K ω Y S g O)
    (oβ : M.IsOrdinal β) (sub : M.MemberSubset β X) :
    ∃ h, Fn0_d β ω h ∧ ∀ a b u v,
      Rd_entry_d a u h → Rd_entry_d b v h → (Rd_entry_d u v O ↔ M.mem a b) := by
  let φ : Formula 1 1 := KP.ord0_m .newest
  have closed : φ.FreeClosed := KP.ord0_m_freeClosed _ rfl
  obtain_dep ⟨f,ff,read⟩ := ZF.exists_compositionFunction Z I map.1.1 (fn0_function_l K edges.1.1)
  obtain_dep ⟨h,hR,hRead⟩ := ZF.exists_restriction Z I f β
  have hFn : M.IsSetFunctionFromTo I h β ω := by
    refine ⟨⟨hR,fun a u v au av => ff.1.2 a u v ((hRead a u).mp au).2 ((hRead a v).mp av).2⟩,?_,?_⟩
    · intro a
      exact ⟨fun aβ => (ff.2.2 a (sub a aβ)).elim fun u hu => ⟨u,(hRead a u).mpr ⟨aβ,hu.2⟩⟩,
        fun ⟨u,au⟩ => ((hRead a u).mp au).1⟩
    · intro a aβ
      obtain_dep ⟨u,uω,au⟩ := ff.2.2 a (sub a aβ)
      exact ⟨u,uω,(hRead a u).mpr ⟨aβ,au⟩⟩
  have rel {a u} (au : Rd_entry_d a u h) : ∃ x, Rd_entry_d a x π ∧ Rd_entry_d x u g := by
    exact ((read a u).mp ((hRead a u).mp au).2).2
  refine ⟨h,fn0_of_function_l K hFn,fun a b u v au bv => ?_⟩
  obtain_dep ⟨x,ax,xu⟩ := rel au
  obtain_dep ⟨y,by',yv⟩ := rel bv
  have xY := map.1.1.output_mem_of_pairMember ax
  have yY := map.1.1.output_mem_of_pairMember by'
  have read' := edges.2.2 u (hFn.output_mem_of_pairMember au) v (hFn.output_mem_of_pairMember bv)
  have xy := map.relation_l I Z hw src.1 dst ax by'
  have aX := sub a (hFn.input_mem_of_pairMember au)
  have bX := sub b (hFn.input_mem_of_pairMember bv)
  have mem := (src.2 a b).trans ((and_iff_right aX).trans (and_iff_right bX))
  constructor
  · intro uv
    obtain_dep ⟨x',_,y',_,xu',yv',xy',_,_⟩ := read'.mp uv
    have inj := (co_inj0_iff_l K).mp edges.1
    have ex := inj.2 x' x u xu' xu
    have ey := inj.2 y' y v yv' yv
    exact mem.mp (xy.mpr (ex ▸ ey ▸ xy'))
  · intro ab
    have ord a (aβ : M.mem a β) : Rr_truth_d I X R φ (fun _ : Fin 1 => a) :=
      (rr_truth_mem_l I tr src φ (KP.ord0_delta_l _) _).mpr
        ⟨fun _ => sub a aβ,(KP.ord0_sat_l K _ .newest).mpr (oβ.mem aβ)⟩
    have ox := (ord a (hFn.input_mem_of_pairMember au)).map_l I Z hw src.1 dst map closed (fun _ => ax)
    have oy := (ord b (hFn.input_mem_of_pairMember bv)).map_l I Z hw src.1 dst map closed (fun _ => by')
    exact read'.mpr ⟨x,xY,y,yY,xu,yv,xy.mp (mem.mpr ab),
      (il_height_ordinal_l K xY).mpr ox,(il_height_ordinal_l K yY).mpr oy⟩

end YesMetaZFC.SetTheory.Pmax
end _merged_0_RelationHistoryHeight

section _merged_1_RelationHistoryHeightRank
/-! # 固定根和阶段长的完整序数档案 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal
universe u v
variable {M : Structure.{u}}

noncomputable def il_height_slots_m {A : Type v} (ω L C α z κ J i c : A) : List (Fin 22 × A) :=
  [(1,ω),(2,L),(3,C),(4,α),(8,z),(9,κ),(10,J),(17,i),(21,c)]

variable (K : M.Models KP) in
set_predicate Il_height_cols_d / il_height_cols_m (v:22) in M using K, K.1 :=
  ⟪v[8] ∈ v[4] ∧ (∀ x ∈ v[8] , ⊥) ∧ rd_entry0_sat_l(v[8] ,v[21] ,v[6]) ∧ KP.succ0_sat_l(v[4] ,v[17]) ∧
    Il_history0_d(v[0] ,v[1] ,v[2] ,v[3] ,v[4] ,v[5] ,v[6] ,v[7] ,v[8] ,v[9] ,v[10] ,v[11] ,
      v[12] ,v[13] ,v[14] ,v[15] ,v[16]) ∧
    rd_entry0_sat_l(v[17] ,v[18] ,v[6]) ∧ ∃ Y ∈ v[0] , ∃ R ∈ v[0] ,
      Smdl0_d(v[18] ,Y,R) ∧ Il_height_edges0_d(v[1] ,Y,R,v[19] ,v[20])⟫

theorem il_height_cols_delta_l {n} (v : Fin 22 → Term n) : (il_height_cols_m v).IsDelta0 :=
  .conj (.mem _ _) (.conj (.forallMem _ .falsum) (.conj (rd_entry0_delta_l ..)
    (.conj (KP.succ0_delta_l ..) (.conj (il_history0_delta_l ..) (.conj (rd_entry0_delta_l ..)
      (.existsMem _ (.existsMem _ (.conj (smdl0_delta_l ..) (il_height_edges0_delta_l ..)))))))))

noncomputable def il_height_root_m : Formula 1 23 :=
  .conj (rt_tuple0_m (fun i : Fin 22 => .bound i.castSucc) (.bound (Fin.last 22)))
    (il_height_cols_m (fun i => .bound i.castSucc))

theorem il_height_root_closed_l : il_height_root_m.FreeClosed :=
  ⟨rt_tuple0_closed_l _ _ (fun _ => rfl) rfl,il_height_cols_m_freeClosed _ (fun _ => rfl)⟩

theorem il_height_root_delta_l : il_height_root_m.IsDelta0 :=
  .conj (rt_tuple0_delta_l ..) (il_height_cols_delta_l _)

noncomputable def il_height_query_m : Nr_formula 23 := nr_compile_m il_height_root_m il_height_root_closed_l

theorem il_height_query_l (I : kpair_convention_l.Interpretation M)
    {ω D R o : M.Domain} {v : Fin 22 → M.Domain} (sub : M.MemberSubset D ω) :
    il_height_query_m.denote (fun x => M.mem x ω) (fun x => M.mem x D)
      (fun x y => M.PairMember I x y R) (Fin.lastCases o v) ↔
      Rr_denote_d I D R il_height_root_m (Fin.lastCases o v) :=
  nr_compile_sat_l I sub il_height_root_m il_height_root_closed_l _

theorem il_height_root_sat_l (K : M.Models KP) (ρ : Env M 23) :
    Formula.satisfies ρ il_height_root_m ↔
      Rt_tuple_d (fun i : Fin 22 => ρ.bound i.castSucc) (ρ.bound (Fin.last 22)) ∧
      Il_height_cols_d K (fun i => ρ.bound i.castSucc) := by
  simp only [il_height_root_m,Formula.satisfies_conj_iff,rt_tuple0_sat_l K.1,il_height_cols_sat_l K]
  rfl

variable (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

theorem Il_height_cols_d.edge_bound_l (kp : M.Models KP) {v : Fin 22 → M.Domain}
    (h : Il_height_cols_d kp v) : Rw_bound_d (v 1) (v 20) := by
  obtain_dep ⟨_,_,_,_,_,_,Y,_,R,_,_,edges⟩ := h
  exact edges.2.1

/-- 接受的档案逐一回读原后继滤子、极限覆盖和末行。普通可迭代性排除其数字边下降。 -/
theorem Il_height_cols_d.wf_l {P Ω X R : M.Domain} {v : Fin 22 → M.Domain}
    (hw : M.IsOmega (v 1)) (root : Smdl_d I (v 21) X R)
    (kx : (smdl_structure_l I (R := R) root.2.1).Models KP)
    (prod : M.IsCartesianProduct I P (v 1) (v 1)) (ops : M.IsCartesianProduct I (v 2) (v 1) P)
    (codes : Scode_d I (v 1) (v 3)) (h : Il_height_cols_d K v)
    (bound : ∀ j, M.mem j (v 4) → j = Ω ∨ M.mem j Ω)
    (iterable : Co_iterable_d Z (v 1) Ω (v 8) (v 21) (v 9) (v 10)) : Wf_rel_d (v 1) (v 20) := by
  obtain_dep ⟨_,_,zc,_,hist,last,Y,_,S,_,m,edges⟩ := h
  obtain_dep ⟨diag,lin,steps,limits⟩ := hist.read_l Z hw zc root kx prod ops codes
  have dst := (smdl0_iff_l K).mp m
  exact edges.wf_l K dst (iterable _ _ _ _ _ bound diag lin zc steps limits _ _ _ _ last dst)

/-- 固定的地面根、语法表及阶段长足以把任何接受档案送进同一个普通可迭代性定理。 -/
theorem Il_height_cols_d.fixed_wf_l {ω L C α z κ J i c P Ω X R : M.Domain} {v : Fin 22 → M.Domain}
    (hw : M.IsOmega ω) (root : Smdl_d I c X R) (kx : (smdl_structure_l I (R := R) root.2.1).Models KP)
    (prod : M.IsCartesianProduct I P ω ω) (ops : M.IsCartesianProduct I L ω P) (codes : Scode_d I ω C)
    (h : Il_height_cols_d K v) (agree : ∀ q ∈ il_height_slots_m ω L C α z κ J i c, v q.1 = q.2)
    (bound : ∀ j, M.mem j α → j = Ω ∨ M.mem j Ω) (iterable : Co_iterable_d Z ω Ω z c κ J) :
    Wf_rel_d ω (v 20) := by
  have eq : v 1 = ω ∧ v 2 = L ∧ v 3 = C ∧ v 4 = α ∧ v 8 = z ∧ v 9 = κ ∧ v 10 = J ∧ v 17 = i ∧ v 21 = c := by
    simpa only [il_height_slots_m,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true] using agree
  obtain_dep ⟨h₁,h₂,h₃,h₄,h₈,h₉,h₁₀,_,h₂₁⟩ := eq
  have root' : Smdl_d I (v 21) X R := h₂₁.symm ▸ root
  have kx' : (smdl_structure_l I (R := R) root'.2.1).Models KP := kx
  have prod' : M.IsCartesianProduct I P (v 1) (v 1) := by simpa only [h₁] using prod
  have ops' : M.IsCartesianProduct I (v 2) (v 1) P := by simpa only [h₁,h₂] using ops
  have cc' : Scode_d I (v 1) (v 3) := by simpa only [h₁,h₃] using codes
  have it' : Co_iterable_d Z (v 1) Ω (v 8) (v 21) (v 9) (v 10) := by
    simpa only [h₁,h₈,h₂₁,h₉,h₁₀] using iterable
  exact h₁ ▸ h.wf_l Z (h₁.symm ▸ hw) root' kx' prod' ops' cc' (h₄.symm ▸ bound) it'

variable (ZC : M.Models ZFC)
local_alias "Z'" => ZFC.models_zf_l ZC
local_alias "K'" => ZF.modelsKP (ZFC.models_zf_l ZC)
local_alias "I'" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))

/-- 实际历史换码后进入固定秩预算。旧末行到新末行的初等双射保留为原始图。 -/
theorem il_height_cols_rank_l {ω L C P α T Q G z c X R κ J H i d Y S ν μ θ V U₀ V₁ : M.Domain}
    (hw : M.IsOmega ω) (diag : It_diagram_d I' ω α T Q G)
    (lin : ∀ k i, M.mem i α → M.mem k i → Rd_entry_d k i T)
    (zα : M.mem z α) (empty : ∀ x, ¬ M.mem x z) (root : Rd_entry_d z c Q) (src : Smdl_d I' c X R)
    (κX : M.mem κ X) (JX : M.mem J X) (kx : (smdl_structure_l I' (R := R) src.2.1).Models KP)
    (th : Sc_theory_d I' ω X R) (un : Sc_uniform_d I' ω X R κ)
    (steps : Il_input_successors_d Z' ω α Q G z κ J H) (limits : Il_input_limits_d Z' α Q G)
    (sizeα : M.CardinalLessOrEqual I' α ω) (sizeX : M.CardinalLessOrEqual I' X ω)
    (prod : M.IsCartesianProduct I' P ω ω) (ops : M.IsCartesianProduct I' L ω P) (codes : Scode_d I' ω C)
    (end' : M.SuccessorOf α i) (last : Rd_entry_d i d Q) (dst : Smdl_d I' d Y S)
    (lim : M.IsLimitOrdinal ν) (rank : V_d I' ν V)
    (wV : M.mem ω V) (lV : M.mem L V) (cV : M.mem C V) (aV : M.mem α V) (rV : M.mem c V)
    (νμ : M.mem ν μ) (lim₀ : M.IsLimitOrdinal μ) (rank₀ : V_d I' μ U₀)
    (μθ : M.mem μ θ) (lim₁ : M.IsLimitOrdinal θ) (rank₁ : V_d I' θ V₁) :
    ∃ (E N p d' Y' S' π : M.Domain) (v : Fin 22 → M.Domain),
      Il_recode_node_d I' ω Q E N i d Y S p d' Y' S' π ∧ Il_height_cols_d K' v ∧
      (∀ j, M.mem (v j) V₁) ∧ (∀ q ∈ il_height_slots_m ω L C α z κ J i c, v q.1 = q.2) ∧
      v 18 = d' ∧ Il_height_edges0_d K' ω Y' S' (v 19) (v 20) := by
  obtain_dep ⟨E,N,G',H',C',rows,_,new,root',steps',limits',TV,NV,GV,HV,CV,cap⟩ :=
    il_history_numeric_rank_l ZC hw diag lin zα empty root src κX JX kx th un steps limits sizeα sizeX lim rank wV aV rV
  obtain_dep ⟨b,Y₀,S₀,p,d',Y',S',π,row⟩ := rows.toIl_recode_rows_d.node_l Z' diag end'.predecessor_mem
  have eq := diag.model_function.2 i b d row.old_entry last
  subst b
  obtain_dep ⟨ey,es⟩ := smdl_unique_l I' row.old_model dst
  subst Y₀ S₀
  obtain ⟨g,inj⟩ : M.CardinalLessOrEqual I' Y' ω := by
    obtain_dep ⟨atRoot,small⟩ := rows.bounds i p d Y S d' Y' S' π row.archive last dst row.code row.new_model
    by_cases e : i = z
    · have cd : c = d := diag.model_function.2 z c d root (e ▸ last)
      have xd : c = d' := cd.trans (atRoot e).1
      obtain_dep ⟨ex,_⟩ := smdl_unique_l I' src (xd ▸ row.new_model)
      exact ex ▸ sizeX
    · exact ZF.exists_inclusionInjection Z' I' (small e)
  obtain_dep ⟨O,edges⟩ := il_height_edges_exists_l K' (R := S') inj
  have tr := v_transitive_l I' rank
  have dV := (rd_entry_transitive_l tr NV row.new_entry).2
  obtain_dep ⟨C₀,C₀V,cc,ww⟩ := v_joint_bound_l I' rank CV wV
  have gV := v_relation_mem_l I' rank lim C₀V (fun q hq => by
    obtain_dep ⟨a,b,tag⟩ := inj.1.1.1 q hq
    have ab : Rd_entry_d a b g := ⟨q,tag,hq⟩
    exact ⟨a,cc a (cap i d' Y' S' row.new_entry row.new_model a (inj.1.input_mem_of_pairMember ab)),
      b,ww b (inj.1.output_mem_of_pairMember ab),tag⟩)
  have OV := v_relation_mem_l I' rank lim wV edges.2.1
  obtain_dep ⟨D,W,A,U,B,hist,dU,wU,aU,uU,bU⟩ := il_history0_rank_l ZC hw new lin zα empty root' src
    κX JX kx th un steps' limits' sizeα sizeX prod ops codes lim rank wV cV aV TV NV GV HV νμ lim₀ rank₀
  have low := ZF.v_mono_l I' Z' rank rank₀ (lim₀.1.transitive.memberSubset νμ)
  obtain_dep ⟨yU,sU⟩ := row.new_model.1.mem_l M (v_transitive_l I' rank₀) (low d' dV)
  let v : Fin 22 → M.Domain := fun j => [U₀,ω,L,C,α,T,N,G',z,κ,J,H',D,W,A,U,B,i,d',g,O,c].get j
  have cols : Il_height_cols_d K' v :=
    ⟨zα,empty,root',end',hist,row.new_entry,Y',yU,S',sU,(smdl0_iff_l K').mpr row.new_model,edges⟩
  have up := ZF.v_mono_l I' Z' rank₀ rank₁ (lim₁.1.transitive.memberSubset μθ)
  have up₀ a ha := up a (low a ha)
  have xV := (src.1.mem_l M tr rV).1
  have vV : ∀ j, M.mem (v j) V₁ := by
    refine Fin.cases (ZF.v_mem_l I' Z' rank₀ rank₁ μθ) (Fin.cases (up₀ ω wV) (Fin.cases (up₀ L lV) ?_))
    refine Fin.cases (up₀ C cV) (Fin.cases (up₀ α aV) (Fin.cases (up₀ T TV) ?_))
    refine Fin.cases (up₀ N NV) (Fin.cases (up₀ G' GV) (Fin.cases (up₀ z (tr α aV z zα)) ?_))
    refine Fin.cases (up₀ κ (tr X xV κ κX)) (Fin.cases (up₀ J (tr X xV J JX)) (Fin.cases (up₀ H' HV) ?_))
    refine Fin.cases (up D dU) (Fin.cases (up W wU) (Fin.cases (up A aU) ?_))
    refine Fin.cases (up U uU) (Fin.cases (up B bU) (Fin.cases (up₀ i (tr α aV i end'.predecessor_mem)) ?_))
    refine Fin.cases (up₀ d' dV) (Fin.cases (up₀ g gV) (Fin.cases (up₀ O OV) (Fin.cases (up₀ c rV) ?_)))
    exact fun j : Fin 0 => Fin.elim0 j
  refine_pack ⟨E,N,p,d',Y',S',π,v,row,cols,vV,?_,rfl,edges⟩
  simp only [il_height_slots_m,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  exact_pack ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end YesMetaZFC.SetTheory.Pmax
end _merged_1_RelationHistoryHeightRank
