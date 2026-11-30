import YesMetaZFC.SetTheory.Pmax.Iteration.RelationOrdinalHistory
import YesMetaZFC.SetTheory.Pmax.Condition.OrderCountable
import YesMetaZFC.Model.SetTheory.Relations.BoundedInterpretation
import YesMetaZFC.SetTheory.Collapse.RelationSequence

/-! # 原迭代末行的实际序数关系 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}

private def il_height_ord0_m {n} (X R x : Term n) : Formula 1 n :=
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
local notation "I" => kp_pair_l K

theorem il_height_edges_exists_l {ω X R g : M.Domain} (inj : M.IsSetInjectionFromTo I g X ω) :
    ∃ O, Il_height_edges0_d K ω X R g O := by
  let φ : Delta0BinarySchema 3 := {
    code := closedₛ[il_height_edge0_m_freeClosed _ _ _ _ _ rfl rfl rfl rfl rfl] il_height_edge0_m (.bound 2) (.bound 3) (.bound 4) (.bound 1) .newest
    delta0 := deltaₛ il_height_edge0_delta_l .. }
  let ρ : Env M 3 := ⟨fun i => [X,R,g].get i,fun _ => X⟩
  obtain ⟨O,read⟩ := rw_rel_exists_l K φ ρ ω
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
  obtain ⟨a,aA⟩ := ne
  let N := smdl_structure_l I (R := R) m.2.1
  have minimum (x : N.Domain) : ∀ a, M.mem a A → Rd_entry_d x.val a g →
      ∃ b, M.mem b A ∧ ∀ t, M.mem t A → ¬ Rd_entry_d t b O := by
    induction x using wf.induction with
    | h x ih =>
      intro a aA xa
      by_cases e : ∃ t, M.mem t A ∧ Rd_entry_d t a O
      · obtain ⟨t,tA,ta⟩ := e
        obtain ⟨u,uX,v,vX,ut,va,uv,_,_⟩ := (h.2.2 t (sub t tA) a (sub a aA)).mp ta
        have eq := inj.2 v x.val a va xa
        have ux : Rd_entry_d u x.val R := eq ▸ uv
        exact ih ⟨u,uX⟩ ux t tA ut
      · exact ⟨a,aA,fun t tA ta => e ⟨t,tA,ta⟩⟩
  by_cases e : ∃ x, M.mem x X ∧ Rd_entry_d x a g
  · obtain ⟨x,xX,xa⟩ := e
    exact minimum ⟨x,xX⟩ a aA xa
  · refine ⟨a,aA,fun t tA ta => ?_⟩
    obtain ⟨_,_,x,xX,_,xa,_,_,_⟩ := (h.2.2 t (sub t tA) a (sub a aA)).mp ta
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
  obtain ⟨f,ff,read⟩ := ZF.exists_compositionFunction Z I map.1.1 (fn0_function_l K edges.1.1)
  obtain ⟨h,hR,hRead⟩ := ZF.exists_restriction Z I f β
  have hFn : M.IsSetFunctionFromTo I h β ω := by
    refine ⟨⟨hR,fun a u v au av => ff.1.2 a u v ((hRead a u).mp au).2 ((hRead a v).mp av).2⟩,?_,?_⟩
    · intro a
      exact ⟨fun aβ => (ff.2.2 a (sub a aβ)).elim fun u hu => ⟨u,(hRead a u).mpr ⟨aβ,hu.2⟩⟩,
        fun ⟨u,au⟩ => ((hRead a u).mp au).1⟩
    · intro a aβ
      obtain ⟨u,uω,au⟩ := ff.2.2 a (sub a aβ)
      exact ⟨u,uω,(hRead a u).mpr ⟨aβ,au⟩⟩
  have rel {a u} (au : Rd_entry_d a u h) : ∃ x, Rd_entry_d a x π ∧ Rd_entry_d x u g := by
    exact ((read a u).mp ((hRead a u).mp au).2).2
  refine ⟨h,fn0_of_function_l K hFn,fun a b u v au bv => ?_⟩
  obtain ⟨x,ax,xu⟩ := rel au
  obtain ⟨y,by',yv⟩ := rel bv
  have xY := map.1.1.output_mem_of_pairMember ax
  have yY := map.1.1.output_mem_of_pairMember by'
  have read' := edges.2.2 u (hFn.output_mem_of_pairMember au) v (hFn.output_mem_of_pairMember bv)
  have xy := map.relation_l I Z hw src.1 dst ax by'
  have aX := sub a (hFn.input_mem_of_pairMember au)
  have bX := sub b (hFn.input_mem_of_pairMember bv)
  have mem := (src.2 a b).trans ((and_iff_right aX).trans (and_iff_right bX))
  constructor
  · intro uv
    obtain ⟨x',_,y',_,xu',yv',xy',_,_⟩ := read'.mp uv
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
