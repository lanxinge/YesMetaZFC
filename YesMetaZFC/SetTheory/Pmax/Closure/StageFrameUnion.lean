import YesMetaZFC.SetTheory.Pmax.Closure.StageRun

section _merged_0_StageFrameTables
/-! # 实际阶段前段列及其逐图并 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- 七元组依次记录长度、序、模型列、初等箭头列、高度、参数和共同箭头。 -/
structure Cl_stage_frame_chain_d (ω Ω z α E ξ D : M.Domain) : Prop where
  index : M.IsOrdinal ξ
  frames : M.IsSetFunction I D ∧ M.IsDomainOf I ξ D
  rows : ∀ i r, Rd_entry_d i r D → ∃ v : Fin 7 → M.Domain,
    Rt_tuple_d v r ∧ M.MemberSubset (v 0) α ∧ Cl_stage_run_d CM ω Ω z (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) E
  grows : ∀ i j r s, M.mem i j → Rd_entry_d i r D → Rd_entry_d j s D →
    ∀ v w : Fin 7 → M.Domain, Rt_tuple_d v r → Rt_tuple_d w s → M.MemberSubset (v 0) (w 0) ∧
      Cl_stage_prefix_d (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (w 1) (w 2) (w 3) (w 4) (w 5) (w 6)
  cover : ∀ t, M.mem t α → ∃ i r, ∃ v : Fin 7 → M.Domain,
     Rd_entry_d i r D ∧ Rt_tuple_d v r ∧ M.mem t (v 0)

variable (k : Fin 7) in
private set_predicate Cl_frame_object_d / cl_frame_object_m (D x) in M using (Extensional M) :=
  ⟪∃ i r, ∃ v : 7, rd_entry0_sat_l(i,r,D) ∧ rt_tuple_sat_l(v,r) ∧ x ∈ v[k] ⟫

variable (k : Fin 7) in
private set_predicate Cl_frame_fiber_d / cl_frame_fiber_m (D j x) in M using (Extensional M) :=
  ⟪∃ i r F, ∃ v : 7, rd_entry0_sat_l(i,r,D) ∧ rt_tuple_sat_l(v,r) ∧ rd_entry0_sat_l(j,F,v[k] ) ∧ x ∈ F⟫

variable (k : Fin 7) in
private set_predicate Cl_frame_fiber_union_d / cl_frame_fiber_union_m (D j F) in M using (Extensional M) :=
  ⟪∀ x, x ∈ F ↔ Cl_frame_fiber_d[k] (D,j,x)⟫

/-- 取同一坐标上全部前段图的实际并。 -/
theorem cl_frame_union_graph_l (kp : M.Models KP) (sep : Sep_schema_d M)
    {D V : M.Domain} (tr : M.TransitiveSet V) (vd : M.mem D V) (k : Fin 7) :
    ∃ B, ∀ x, M.mem x B ↔ ∃ i r, ∃ v : Fin 7 → M.Domain,
      Rd_entry_d i r D ∧ Rt_tuple_d v r ∧ M.mem x (v k) := by
  let ψ : UnarySchema 1 := {code := closedₛ cl_frame_object_m k (.bound 1) .newest}
  let ρ : Env M 1 := ⟨fun _ => D,fun _ => D⟩
  have sat x : ψ.denote ρ x ↔ Cl_frame_object_d k D x := readₛ cl_frame_object_sat_l k kp.1 ..
  obtain_dep ⟨B,cut⟩ := sep ψ ρ V
  have owned x (hx : Cl_frame_object_d k D x) : M.mem x V := by
    obtain_dep ⟨i,r,v,ir,tag,hx⟩ := hx
    have rV := (rd_entry_transitive_l tr vd ir).2
    exact tr (v k) (Rt_tuple_d.members_l tag tr rV k) x hx
  exact ⟨B,fun x => (cut x).trans ⟨fun h => (sat x).mp h.2,fun h => ⟨owned x h,(sat x).mpr h⟩⟩⟩

/-- 对所有行号一次收集逐列的前段并。 -/
theorem cl_frame_union_columns_l (kp : M.Models KP) (sep : Sep_schema_d M) {ω D V : M.Domain}
    (tr : M.TransitiveSet V) (vd : M.mem D V) (uniform : Sc_uniform_schema_d M ω) (k : Fin 7) :
    ∃ B, M.IsSetFunction (kp_pair_l kp) B ∧ M.IsDomainOf (kp_pair_l kp) ω B ∧
      ∀ j F, Rd_entry_d j F B →
        ∀ x, M.mem x F ↔ ∃ i r A, ∃ v : Fin 7 → M.Domain,
          Rd_entry_d i r D ∧ Rt_tuple_d v r ∧ Rd_entry_d j A (v k) ∧ M.mem x A := by
  let φ : BinarySchema 1 := {code := closedₛ cl_frame_fiber_union_m k (.bound 2) (.bound 1) .newest}
  let ρ : Env M 1 := ⟨fun _ => D,fun _ => D⟩
  have sat j F : φ.denote ρ j F ↔ Cl_frame_fiber_union_d k D j F := readₛ cl_frame_fiber_union_sat_l k kp.1 ..
  obtain_dep ⟨B,_,bf₀,cert⟩ := uniform φ ρ ω (fun _ h => h) (fun j _ => by
    let ψ : UnarySchema 2 := {code := closedₛ cl_frame_fiber_m k (.bound 1) (.bound 2) .newest}
    let η : Env M 2 := ⟨fun i => [D,j].get i,fun _ => j⟩
    have sat' x : ψ.denote η x ↔ Cl_frame_fiber_d k D j x := readₛ cl_frame_fiber_sat_l k kp.1 ..
    obtain_dep ⟨F,cut⟩ := sep ψ η V
    refine ⟨F,(sat j F).mpr fun x => (cut x).trans ⟨fun h => (sat' x).mp h.2,?_⟩⟩
    intro hx
    obtain_dep ⟨i,r,A,v,ir,tag,jA,xA⟩ := hx
    have rV := (rd_entry_transitive_l tr vd ir).2
    have av := (rd_entry_transitive_l tr (Rt_tuple_d.members_l tag tr rV k) jA).2
    exact ⟨tr A av x xA,(sat' x).mpr ⟨i,r,A,v,ir,tag,jA,xA⟩⟩)
  have bf := fn0_function_l kp bf₀
  exact ⟨B,bf.1,bf.2.1,fun j F jF => (sat j F).mp (cert j F jF)⟩

end YesMetaZFC.SetTheory.Pmax
end _merged_0_StageFrameTables

section _merged_1_StageFrameUnion
/-! # 相容同时运行前段的实际并及全部局部图的保留 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}}

section View
variable (K : M.Models KP)
local_alias "I" => kp_pair_l K

/-- 前段取并只读取每个阶段已经有的行表证书。 -/
structure Cl_stage_column_view_d (Row : M.Domain → M.Domain → M.Domain → M.Domain → M.Domain → M.Domain → Prop)
    (ω α T Qs Gs H As L : M.Domain) : Prop where
  models : M.IsSetFunction I Qs ∧ M.IsDomainOf I ω Qs
  arrows : M.IsSetFunction I Gs ∧ M.IsDomainOf I ω Gs
  parameters : M.IsSetFunction I As ∧ M.IsDomainOf I α As
  diagram : ∀ i Q G, Rd_entry_d i Q Qs → Rd_entry_d i G Gs → It_diagram_d I ω α T Q G
  stage : ∀ t, M.mem t α → ∃ δ a F N J X, Row δ a F N J X ∧
    Rd_entry_d t δ H ∧ Rd_entry_d t a As ∧ ∀ i Q, Rd_entry_d i Q Qs →
      ∃ c Y R, Rd_entry_d i Y N ∧ Rd_entry_d t c Q ∧ Smem_d I c Y R
  common : ∀ i l Q G Q' G', Rd_entry_d i Q Qs → Rd_entry_d i G Gs → Rd_entry_d l Q' Qs →
    Rd_entry_d l G' Gs → ∀ t s f g, It_map_d G t s f → It_map_d G' t s g → ∃ j, It_map_d L t s j ∧
    ∀ c X R d Y S, Rd_entry_d t c Q → Rd_entry_d t d Q' → Smdl_d I c X R → Smdl_d I d Y S →
      (∀ x y, Rd_entry_d x y f ↔ M.mem x X ∧ Rd_entry_d x y j) ∧
      (∀ x y, Rd_entry_d x y g ↔ M.mem x Y ∧ Rd_entry_d x y j)
  carrier : ∀ i Q t s j c X R d Y S, Rd_entry_d i Q Qs → It_map_d L t s j →
    Rd_entry_d t c Q → Rd_entry_d s d Q → Smdl_d I c X R → Smdl_d I d Y S → Rd_entry_d X Y j
  move : ∀ i G t s g k h, Rd_entry_d i G Gs → It_map_d G t s g →
    Rd_entry_d t k H → Rd_entry_d s h H → Rd_entry_d k h g
  fix : ∀ i G t s g k, Rd_entry_d i G Gs → It_map_d G t s g → Rd_entry_d t k H →
    ∀ x, M.mem x k → Rd_entry_d x x g
  parameter : ∀ i G t s g a b, Rd_entry_d i G Gs → It_map_d G t s g →
    Rd_entry_d t a As → Rd_entry_d s b As → Rd_entry_d a b g

structure Cl_stage_view_d (Row : M.Domain → M.Domain → M.Domain → M.Domain → M.Domain → M.Domain → Prop)
    (ω Ω α T Qs Gs H As L : M.Domain) : Prop
    extends Cl_stage_column_view_d K Row ω α T Qs Gs H As L where
  linear : ∀ t s, M.mem s α → M.mem t s → Rd_entry_d t s T
  heights : M.IsSetFunction I H ∧ M.IsDomainOf I α H
  common_keys : M.IsSetFunction I L ∧ M.IsDomainOf I T L
  diagonal : ∀ t f, It_map_d L t t f → ∀ x y, Rd_entry_d x y f → x = y
  small : ∀ t k, Rd_entry_d t k H → M.mem k Ω
  strict : ∀ t s k l, M.mem t s → Rd_entry_d t k H → Rd_entry_d s l H → M.mem k l

structure Cl_stage_frame_view_d (Row : M.Domain → M.Domain → M.Domain → M.Domain → M.Domain → M.Domain → Prop)
    (ω Ω α ξ D : M.Domain) : Prop where
  index : M.IsOrdinal ξ
  frames : M.IsSetFunction I D ∧ M.IsDomainOf I ξ D
  rows : ∀ i r, Rd_entry_d i r D → ∃ v : Fin 7 → M.Domain,
    Rt_tuple_d v r ∧ M.MemberSubset (v 0) α ∧ Cl_stage_view_d K Row ω Ω (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)
  grows : ∀ i j r s, M.mem i j → Rd_entry_d i r D → Rd_entry_d j s D →
    ∀ v w : Fin 7 → M.Domain, Rt_tuple_d v r → Rt_tuple_d w s → M.MemberSubset (v 0) (w 0) ∧
      Cl_stage_prefix_d (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (w 1) (w 2) (w 3) (w 4) (w 5) (w 6)
  cover : ∀ t, M.mem t α → ∃ i r, ∃ v : Fin 7 → M.Domain,
     Rd_entry_d i r D ∧ Rt_tuple_d v r ∧ M.mem t (v 0)

end View

section Union
variable (K : M.Models KP)
local_alias "I" => kp_pair_l K

/-- 在同一 KP 模型内沿共尾相容前段取实际并，逐行保留全部旧图。 -/
theorem cl_frame_view_union_l
    {Row : M.Domain → M.Domain → M.Domain → M.Domain → M.Domain → M.Domain → Prop}
    {ω Ω α ξ D V : M.Domain} (h : Cl_stage_frame_view_d K Row ω Ω α ξ D)
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (sep : Sep_schema_d M)
    (uniform : Sc_uniform_schema_d M ω) (trV : M.TransitiveSet V) (dV : M.mem D V) :
    ∃ T Qs Gs H As L, Cl_stage_view_d K Row ω Ω α T Qs Gs H As L ∧
      ∀ i r, Rd_entry_d i r D → ∀ v : Fin 7 → M.Domain, Rt_tuple_d v r →
        Cl_stage_prefix_d (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) T Qs Gs H As L := by
  let A := {i : M.Domain // M.mem i ξ}
  let B := {j : M.Domain // M.mem j ω}
  obtain_dep ⟨r,ir⟩ := Classical.axiomOfChoice (fun i : A => (h.frames.2 i.val).mp i.property)
  obtain_dep ⟨v,hv⟩ := Classical.axiomOfChoice (fun i : A => h.rows i.val (r i) (ir i))
  have load {i p : M.Domain} {w : Fin 7 → M.Domain} (ip : Rd_entry_d i p D) (tag : Rt_tuple_d w p) :
      ∃ j : A, w = v j := by
    let j : A := ⟨i,(h.frames.2 i).mpr ⟨p,ip⟩⟩
    exact ⟨j,rt_tuple_inj_l (h.frames.1.2 i p (r j) ip (ir j) ▸ tag) (hv j).1⟩
  have cover {t : M.Domain} (ht : M.mem t α) : ∃ i : A, M.mem t (v i 0) := by
    obtain_dep ⟨i,p,w,ip,tag,tw⟩ := h.cover t ht
    obtain_dep ⟨j,eq⟩ := load ip tag
    exact ⟨j,eq ▸ tw⟩
  let old (i : A) := (hv i).2.2
  have before (i l : A) (il : i = l ∨ M.mem i.val l.val) : M.MemberSubset (v i 0) (v l 0) ∧
      Cl_stage_prefix_d (v i 0) (v i 1) (v i 2) (v i 3) (v i 4) (v i 5) (v i 6)
        (v l 1) (v l 2) (v l 3) (v l 4) (v l 5) (v l 6) := by
    rcases il with rfl | il
    · refine ⟨fun _ ht => ht,⟨fun _ _ _ => Iff.rfl,fun _ _ _ => Iff.rfl,fun _ _ _ => Iff.rfl,
        fun _ _ _ _ => Iff.rfl,?_⟩⟩
      intro j Q G Q' G' jq jg jq' jg'
      have e := (old i).models.1.2 j Q Q' jq jq'
      have e' := (old i).arrows.1.2 j G G' jg jg'
      subst Q' G'
      exact ⟨fun _ _ _ => Iff.rfl,fun _ _ _ _ => Iff.rfl⟩
    · exact h.grows i.val l.val (r i) (r l) il (ir i) (ir l) (v i) (v l) (hv i).1 (hv l).1
  have compare (i l : A) : (i = l ∨ M.mem i.val l.val) ∨ M.mem l.val i.val := by
    rcases h.index.wellOrder.linear.compare i.val i.property l.val l.property with eq | il | li
    · exact .inl (.inl (Subtype.ext (K.1.eq_of_same_members _ _ eq)))
    · exact .inl (.inr il)
    · exact .inr li
  obtain_dep ⟨T,ord,tr,_⟩ := it_linear_order_l K oa
  have lin t s (hs : M.mem s α) (ts : M.mem t s) := (tr t s).mpr ⟨oa.transitive s hs t ts,hs,.inr ts⟩
  obtain_dep ⟨H,Hmem⟩ := cl_frame_union_graph_l K sep trV dV 4
  obtain_dep ⟨As,Amem⟩ := cl_frame_union_graph_l K sep trV dV 5
  obtain_dep ⟨L,Lmem⟩ := cl_frame_union_graph_l K sep trV dV 6
  obtain_dep ⟨Qs,qf,qd,qread⟩ := cl_frame_union_columns_l K sep trV dV uniform 2
  obtain_dep ⟨Gs,gf,gd,gread⟩ := cl_frame_union_columns_l K sep trV dV uniform 3
  -- 在证明中为条件内已经构造的列选取逐行记号。
  obtain_dep ⟨Q,iq⟩ := Classical.axiomOfChoice (fun j : B => (qd j.val).mp j.property)
  obtain_dep ⟨G,ig⟩ := Classical.axiomOfChoice (fun j : B => (gd j.val).mp j.property)
  have picksQ (i : A) : ∃ f : B → M.Domain, ∀ j, Rd_entry_d j.val (f j) (v i 2) :=
    Classical.axiomOfChoice (fun j : B => ((old i).models.2 j.val).mp j.property)
  have picksG (i : A) : ∃ f : B → M.Domain, ∀ j, Rd_entry_d j.val (f j) (v i 3) :=
    Classical.axiomOfChoice (fun j : B => ((old i).arrows.2 j.val).mp j.property)
  obtain ⟨Q₀,iq₀⟩ := Classical.axiomOfChoice picksQ
  obtain ⟨G₀,ig₀⟩ := Classical.axiomOfChoice picksG
  have d (i : A) (j : B) := (old i).diagram j.val (Q₀ i j) (G₀ i j) (iq₀ i j) (ig₀ i j)
  obtain_dep ⟨o,_,ow⟩ := hw.1.1
  let o₀ : B := ⟨o,ow⟩
  have tt (i : A) := (d i o₀).order
  have in_order (i : A) t s : Rd_entry_d t s (v i 1) → Rd_entry_d t s T := by
    intro ts
    have hts := (tt i).bound t s ts
    exact (tr t s).mpr ⟨(hv i).2.1 t hts.1,(hv i).2.1 s hts.2,(tt i).forward t s ts⟩
  have order_at (i : A) t s (hs : M.mem s (v i 0)) : Rd_entry_d t s T ↔ Rd_entry_d t s (v i 1) := by
    refine ⟨fun ts => ?_,in_order i t s⟩
    rcases ((tr t s).mp ts).2.2 with eq | e
    · exact eq.symm ▸ (tt i).refl s hs
    · exact (old i).linear t s hs e
  have ord_mem p : M.mem p T ↔ ∃ i : A, M.mem p (v i 1) := by
    constructor
    · intro hp
      obtain_dep ⟨t,s,tag⟩ := ord.relation p hp
      obtain_dep ⟨i,hi⟩ := cover (ord.bound t s ⟨p,tag,hp⟩).2
      obtain_dep ⟨q,hq,qp⟩ := (order_at i t s hi).mp ⟨p,tag,hp⟩
      exact ⟨i,kpair_unique_l M K.1 hq tag ▸ qp⟩
    · rintro ⟨i,hi⟩
      obtain_dep ⟨t,s,tag⟩ := (tt i).relation p hi
      obtain_dep ⟨q,hq,qp⟩ := in_order i t s ⟨p,tag,hi⟩
      exact kpair_unique_l M K.1 hq tag ▸ qp
  have norm (k : Fin 7) (F : M.Domain)
      (read : ∀ x, M.mem x F ↔ ∃ i p, ∃ w : Fin 7 → M.Domain, Rd_entry_d i p D ∧ Rt_tuple_d w p ∧ M.mem x (w k)) :
      ∀ x, M.mem x F ↔ ∃ i : A, M.mem x (v i k) := by
    intro x
    refine (read x).trans ⟨?_,fun ⟨i,hx⟩ => ⟨i.val,r i,v i,ir i,(hv i).1,hx⟩⟩
    rintro ⟨i,p,w,ip,tag,hx⟩
    obtain_dep ⟨j,eq⟩ := load ip tag
    exact ⟨j,eq ▸ hx⟩
  have fiber (k : Fin 7) (j : B) (F : M.Domain) (W : A → M.Domain)
      (fn : ∀ i, M.IsSetFunction I (v i k)) (names : ∀ i, Rd_entry_d j.val (W i) (v i k))
      (read : ∀ x, M.mem x F ↔ ∃ i p A₀, ∃ w : Fin 7 → M.Domain,
        Rd_entry_d i p D ∧ Rt_tuple_d w p ∧ Rd_entry_d j.val A₀ (w k) ∧ M.mem x A₀) :
      ∀ x, M.mem x F ↔ ∃ i : A, M.mem x (W i) := by
    intro x
    refine (read x).trans ⟨?_,fun ⟨i,hx⟩ => ⟨i.val,r i,W i,v i,ir i,(hv i).1,names i,hx⟩⟩
    rintro ⟨i,p,A₀,w,ip,tag,jA,hx⟩
    obtain_dep ⟨l,eq⟩ := load ip tag
    exact ⟨l,(fn l).2 j.val A₀ (W l) (eq ▸ jA) (names l) ▸ hx⟩
  have qmem (j : B) := fiber 2 j (Q j) (fun i => Q₀ i j) (fun i => (old i).models.1)
    (fun i => iq₀ i j) (qread j.val (Q j) (iq j))
  have gmem (j : B) := fiber 3 j (G j) (fun i => G₀ i j) (fun i => (old i).arrows.1)
    (fun i => ig₀ i j) (gread j.val (G j) (ig j))
  have entries {F : M.Domain} {W : A → M.Domain} (read : ∀ x, M.mem x F ↔ ∃ i : A, M.mem x (W i))
      (x y : M.Domain) : Rd_entry_d x y F ↔ ∃ i : A, Rd_entry_d x y (W i) := by
    constructor
    · rintro ⟨p,tag,hp⟩
      obtain_dep ⟨i,hi⟩ := (read p).mp hp
      exact ⟨i,p,tag,hi⟩
    · rintro ⟨i,p,tag,hi⟩
      exact ⟨p,tag,(read p).mpr ⟨i,hi⟩⟩
  have at_stage {F : M.Domain} {W : A → M.Domain} (read : ∀ x, M.mem x F ↔ ∃ i : A, M.mem x (W i))
      (pres : ∀ i l, i = l ∨ M.mem i.val l.val → ∀ t a, M.mem t (v i 0) →
        (Rd_entry_d t a (W l) ↔ Rd_entry_d t a (W i)))
      (bound : ∀ i t a, Rd_entry_d t a (W i) → M.mem t (v i 0)) i t a (ht : M.mem t (v i 0)) :
      Rd_entry_d t a F ↔ Rd_entry_d t a (W i) := by
    refine (entries read t a).trans ⟨?_,fun x => ⟨i,x⟩⟩
    rintro ⟨l,x⟩
    rcases compare i l with il | li
    · exact (pres i l il t a ht).mp x
    · exact (pres l i (.inr li) t a (bound l t a x)).mpr x
  have hmem := norm 4 H Hmem
  have amem := norm 5 As Amem
  have lmem := norm 6 L Lmem
  have height_at := at_stage hmem (fun i l il => (before i l il).2.heights)
    (fun i t a ht => ((old i).heights.2 t).mpr ⟨a,ht⟩)
  have param_at := at_stage amem (fun i l il => (before i l il).2.parameters)
    (fun i t a ht => ((old i).parameters.2 t).mpr ⟨a,ht⟩)
  have q_at (j : B) := at_stage (qmem j)
    (fun i l il => ((before i l il).2.columns j.val _ _ _ _ (iq₀ i j) (ig₀ i j) (iq₀ l j) (ig₀ l j)).1)
    (fun i t a ht => ((d i j).model_domain t).mpr ⟨a,ht⟩)
  have at_arrow {F : M.Domain} {W : A → M.Domain} (read : ∀ x, M.mem x F ↔ ∃ i : A, M.mem x (W i))
      (pres : ∀ i l, i = l ∨ M.mem i.val l.val → ∀ t s a, M.mem s (v i 0) →
        (It_map_d (W l) t s a ↔ It_map_d (W i) t s a))
      (domain : ∀ i, M.IsDomainOf I (v i 1) (W i)) :
      (∀ i t s f, M.mem s (v i 0) → (It_map_d F t s f ↔ It_map_d (W i) t s f)) ∧
      M.IsDomainOf I T F := by
    have value t s f : It_map_d F t s f ↔ ∃ i : A, It_map_d (W i) t s f := by
      constructor
      · rintro ⟨p,tag,pf⟩
        obtain_dep ⟨i,hi⟩ := (entries read p f).mp pf
        exact ⟨i,p,tag,hi⟩
      · rintro ⟨i,p,tag,pf⟩
        exact ⟨p,tag,(entries read p f).mpr ⟨i,pf⟩⟩
    refine ⟨fun i t s f hs => (value t s f).trans ⟨?_,fun tf => ⟨i,tf⟩⟩,?_⟩
    · rintro ⟨l,tf⟩
      rcases compare i l with il | li
      · exact (pres i l il t s f hs).mp tf
      · obtain_dep ⟨p,tag,pf⟩ := tf
        exact (pres l i (.inr li) t s f ((tt l).bound t s ⟨p,tag,(domain l p).mpr ⟨f,pf⟩⟩).2).mpr ⟨p,tag,pf⟩
    · intro p
      refine (ord_mem p).trans ⟨?_,?_⟩
      · rintro ⟨i,ip⟩
        obtain_dep ⟨f,pf⟩ := (domain i p).mp ip
        exact ⟨f,(entries read p f).mpr ⟨i,pf⟩⟩
      · rintro ⟨f,pf⟩
        obtain_dep ⟨i,ip⟩ := (entries read p f).mp pf
        exact ⟨i,(domain i p).mpr ⟨f,ip⟩⟩
  obtain_dep ⟨l_at,ld⟩ := at_arrow lmem (fun i l il => (before i l il).2.common) (fun i => (old i).common_keys.2)
  have garrow (j : B) := at_arrow (gmem j)
    (fun i l il => ((before i l il).2.columns j.val _ _ _ _ (iq₀ i j) (ig₀ i j) (iq₀ l j) (ig₀ l j)).2)
    (fun i => (d i j).map_domain)
  have graph_fn {F : M.Domain} {W : A → M.Domain} (read : ∀ x, M.mem x F ↔ ∃ i : A, M.mem x (W i))
      (fn : ∀ i, M.IsSetFunction I (W i))
      (push : ∀ i l, i = l ∨ M.mem i.val l.val → ∀ x y, Rd_entry_d x y (W i) → Rd_entry_d x y (W l)) :
      M.IsSetFunction I F := by
    refine ⟨fun p hp => ?_,fun x y z xy xz => ?_⟩
    · obtain_dep ⟨i,ip⟩ := (read p).mp hp
      exact (fn i).1 p ip
    · obtain_dep ⟨i,iy⟩ := (entries read x y).mp xy
      obtain_dep ⟨l,lz⟩ := (entries read x z).mp xz
      rcases compare i l with il | li
      · exact (fn l).2 x y z (push i l il x y iy) lz
      · exact (fn i).2 x y z iy (push l i (.inr li) x z lz)
  have hf := graph_fn hmem (fun i => (old i).heights.1) (fun i l il t a x =>
    ((before i l il).2.heights t a (((old i).heights.2 t).mpr ⟨a,x⟩)).mpr x)
  have af := graph_fn amem (fun i => (old i).parameters.1) (fun i l il t a x =>
    ((before i l il).2.parameters t a (((old i).parameters.2 t).mpr ⟨a,x⟩)).mpr x)
  have in_dom {F : M.Domain} {W : A → M.Domain} (read : ∀ x, M.mem x F ↔ ∃ i : A, M.mem x (W i))
      (dom : ∀ i, M.IsDomainOf I (v i 0) (W i)) : M.IsDomainOf I α F := by
    intro t
    constructor
    · intro ht
      obtain_dep ⟨i,hi⟩ := cover ht
      obtain_dep ⟨a,ia⟩ := (dom i t).mp hi
      exact ⟨a,(entries read t a).mpr ⟨i,ia⟩⟩
    · rintro ⟨a,ta⟩
      obtain_dep ⟨i,ia⟩ := (entries read t a).mp ta
      exact (hv i).2.1 t ((dom i t).mpr ⟨a,ia⟩)
  have hd := in_dom hmem (fun i => (old i).heights.2)
  have ad := in_dom amem (fun i => (old i).parameters.2)
  have fn_arrow {F : M.Domain} {W : A → M.Domain} (read : ∀ x, M.mem x F ↔ ∃ i : A, M.mem x (W i))
      (fn : ∀ i, M.IsSetFunction I (W i)) (dom : ∀ i, M.IsDomainOf I (v i 1) (W i))
      (pres : ∀ i l, i = l ∨ M.mem i.val l.val → ∀ t s a, M.mem s (v i 0) →
        (It_map_d (W l) t s a ↔ It_map_d (W i) t s a)) : M.IsSetFunction I F := by
    apply graph_fn read fn
    intro i l il p f pf
    have ip := (dom i p).mpr ⟨f,pf⟩
    obtain_dep ⟨t,s,tag⟩ := (tt i).relation p ip
    obtain_dep ⟨q,hq,qf⟩ := (pres i l il t s f ((tt i).bound t s ⟨p,tag,ip⟩).2).mpr ⟨p,tag,pf⟩
    exact kpair_unique_l M K.1 hq tag ▸ qf
  have lf := fn_arrow lmem (fun i => (old i).common_keys.1) (fun i => (old i).common_keys.2)
    (fun i l il => (before i l il).2.common)
  have qfn (j : B) := graph_fn (qmem j) (fun i => (d i j).model_function) (fun i l il t a x =>
    (((before i l il).2.columns j.val _ _ _ _ (iq₀ i j) (ig₀ i j) (iq₀ l j) (ig₀ l j)).1
      t a (((d i j).model_domain t).mpr ⟨a,x⟩)).mpr x)
  have gfn (j : B) := fn_arrow (gmem j) (fun i => (d i j).map_function) (fun i => (d i j).map_domain)
    (fun i l il => ((before i l il).2.columns j.val _ _ _ _ (iq₀ i j) (ig₀ i j) (iq₀ l j) (ig₀ l j)).2)
  have arrow_bound {F t s f : M.Domain} (dom : M.IsDomainOf I T F) (ts : It_map_d F t s f) :
      M.mem t α ∧ M.mem s α := by
    obtain_dep ⟨p,tag,pf⟩ := ts
    exact ord.bound t s ⟨p,tag,(dom p).mpr ⟨f,pf⟩⟩
  have inside {F t s f : M.Domain} (dom : M.IsDomainOf I T F) (ts : It_map_d F t s f)
      (i : A) (hs : M.mem s (v i 0)) : M.mem t (v i 0) := by
    obtain_dep ⟨p,tag,pf⟩ := ts
    exact ((tt i).bound t s ((order_at i t s hs).mp ⟨p,tag,(dom p).mpr ⟨f,pf⟩⟩)).1
  have diag (j : B) : It_diagram_d I ω α T (Q j) (G j) := by
    have qd' := in_dom (qmem j) (fun i => (d i j).model_domain)
    have gd' := (garrow j).2
    refine_pack ⟨ord,qfn j,qd',?_,gfn j,gd',?_,?_,?_⟩
    · intro t c tc
      obtain_dep ⟨i,ht⟩ := cover ((qd' t).mpr ⟨c,tc⟩)
      exact (d i j).models t c ((q_at j i t c ht).mp tc)
    · intro t s f c X R b Y S ts tc sb sx sy
      obtain_dep ⟨i,hs⟩ := cover (arrow_bound gd' ts).2
      exact (d i j).elementary t s f c X R b Y S (((garrow j).1 i t s f hs).mp ts)
        ((q_at j i t c (inside gd' ts i hs)).mp tc) ((q_at j i s b hs).mp sb) sx sy
    · intro t f tf x y xy
      obtain_dep ⟨i,ht⟩ := cover (arrow_bound gd' tf).2
      exact (d i j).identity t f (((garrow j).1 i t t f ht).mp tf) x y xy
    · intro t s u f g p tf sg tp x y z xy yz
      obtain_dep ⟨i,hu⟩ := cover (arrow_bound gd' tp).2
      exact (d i j).comp t s u f g p (((garrow j).1 i t s f (inside gd' sg i hu)).mp tf)
        (((garrow j).1 i s u g hu).mp sg) (((garrow j).1 i t u p hu).mp tp) x y z xy yz
  have col_names {j Q' G' : M.Domain} (q : Rd_entry_d j Q' Qs) (g : Rd_entry_d j G' Gs) :
      ∃ k : B, k.val = j ∧ Q k = Q' ∧ G k = G' := by
    let k : B := ⟨j,(qd j).mpr ⟨Q',q⟩⟩
    exact ⟨k,rfl,qf.2 j (Q k) Q' (iq k) q,gf.2 j (G k) G' (ig k) g⟩
  have hrun : Cl_stage_column_view_d K Row ω α T Qs Gs H As L := by
    refine_pack ⟨⟨qf,qd⟩,⟨gf,gd⟩,⟨af,ad⟩,?_,?_,?_,?_,?_,?_,?_⟩
    · intro j Q' G' q g
      obtain_dep ⟨k,_,eq,eq'⟩ := col_names q g
      exact eq ▸ eq' ▸ diag k
    · intro t ht
      obtain_dep ⟨i,ti⟩ := cover ht
      obtain_dep ⟨δ,a,F,N,J,X,row,tk,ta,stage⟩ := (old i).stage t ti
      refine_pack ⟨δ,a,F,N,J,X,row,(height_at i t δ ti).mpr tk,(param_at i t a ti).mpr ta,?_⟩
      intro j Q' q
      let j₀ : B := ⟨j,(qd j).mpr ⟨Q',q⟩⟩
      obtain_dep ⟨c,Y,R,jY,tc,src⟩ := stage j (Q₀ i j₀) (iq₀ i j₀)
      exact_pack ⟨c,Y,R,jY,qf.2 j (Q j₀) Q' (iq j₀) q ▸ (q_at j₀ i t c ti).mpr tc,src⟩
    · intro j l Q' G' Q'' G'' q g q' g' t s f u tf tu
      obtain_dep ⟨j₀,hj,eq,eg⟩ := col_names q g
      obtain_dep ⟨l₀,hl,eq',eg'⟩ := col_names q' g'
      subst j l Q' G' Q'' G''
      obtain_dep ⟨i,hs⟩ := cover (arrow_bound (garrow j₀).2 tf).2
      have ht := inside (garrow j₀).2 tf i hs
      obtain_dep ⟨p,tp,read⟩ := (old i).common j₀.val l₀.val _ _ _ _ (iq₀ i j₀) (ig₀ i j₀) (iq₀ i l₀) (ig₀ i l₀)
        t s f u (((garrow j₀).1 i t s f hs).mp tf) (((garrow l₀).1 i t s u hs).mp tu)
      exact ⟨p,(l_at i t s p hs).mpr tp,fun c X R a Y S tc ta mx my =>
        read c X R a Y S ((q_at j₀ i t c ht).mp tc) ((q_at l₀ i t a ht).mp ta) mx my⟩
    · intro j Q' t s f c X R b Y S q ts tc sb sx sy
      let j₀ : B := ⟨j,(qd j).mpr ⟨Q',q⟩⟩
      have eq := qf.2 j (Q j₀) Q' (iq j₀) q
      obtain_dep ⟨i,hs⟩ := cover (arrow_bound ld ts).2
      exact (old i).carrier j (Q₀ i j₀) t s f c X R b Y S (iq₀ i j₀) ((l_at i t s f hs).mp ts)
        ((q_at j₀ i t c (inside ld ts i hs)).mp (eq.symm ▸ tc)) ((q_at j₀ i s b hs).mp (eq.symm ▸ sb)) sx sy
    · intro j G' t s f k l g ts tk sl
      let j₀ : B := ⟨j,(gd j).mpr ⟨G',g⟩⟩
      have ts : It_map_d (G j₀) t s f := (gf.2 j (G j₀) G' (ig j₀) g).symm ▸ ts
      obtain_dep ⟨i,hs⟩ := cover (arrow_bound (garrow j₀).2 ts).2
      exact (old i).move j (G₀ i j₀) t s f k l (ig₀ i j₀) (((garrow j₀).1 i t s f hs).mp ts)
        ((height_at i t k (inside (garrow j₀).2 ts i hs)).mp tk) ((height_at i s l hs).mp sl)
    · intro j G' t s f k g ts tk x xk
      let j₀ : B := ⟨j,(gd j).mpr ⟨G',g⟩⟩
      have ts : It_map_d (G j₀) t s f := (gf.2 j (G j₀) G' (ig j₀) g).symm ▸ ts
      obtain_dep ⟨i,hs⟩ := cover (arrow_bound (garrow j₀).2 ts).2
      exact (old i).fix j (G₀ i j₀) t s f k (ig₀ i j₀) (((garrow j₀).1 i t s f hs).mp ts)
        ((height_at i t k (inside (garrow j₀).2 ts i hs)).mp tk) x xk
    · intro j G' t s f a b g ts ta sb
      let j₀ : B := ⟨j,(gd j).mpr ⟨G',g⟩⟩
      have ts : It_map_d (G j₀) t s f := (gf.2 j (G j₀) G' (ig j₀) g).symm ▸ ts
      obtain_dep ⟨i,hs⟩ := cover (arrow_bound (garrow j₀).2 ts).2
      exact (old i).parameter j (G₀ i j₀) t s f a b (ig₀ i j₀) (((garrow j₀).1 i t s f hs).mp ts)
        ((param_at i t a (inside (garrow j₀).2 ts i hs)).mp ta) ((param_at i s b hs).mp sb)
  refine_pack ⟨T,Qs,Gs,H,As,L,⟨hrun,lin,⟨hf,hd⟩,⟨lf,ld⟩,?_,?_,?_⟩,?_⟩
  · intro t f tf x y xy
    obtain_dep ⟨i,ht⟩ := cover (arrow_bound ld tf).2
    exact (old i).diagonal t f ((l_at i t t f ht).mp tf) x y xy
  · intro t k tk
    obtain_dep ⟨i,ik⟩ := (entries hmem t k).mp tk
    exact (old i).small t k ik
  · intro t s k l ts tk sl
    obtain_dep ⟨i,hs⟩ := cover ((hd s).mpr ⟨l,sl⟩)
    exact (old i).strict t s k l ts ((height_at i t k ((tt i).ordinal.transitive s hs t ts)).mp tk) ((height_at i s l hs).mp sl)
  · intro i p ip w tag
    obtain_dep ⟨k,eq⟩ := load ip tag
    subst w
    refine ⟨order_at k,height_at k,param_at k,l_at k,?_⟩
    intro j q g q' g' jq jg jq' jg'
    obtain_dep ⟨j₀,hj,eqQ,eqG⟩ := col_names jq' jg'
    subst j
    exact ((old k).models.1.2 j₀.val (Q₀ k j₀) q (iq₀ k j₀) jq) ▸
      ((old k).arrows.1.2 j₀.val (G₀ k j₀) g (ig₀ k j₀) jg) ▸ eqQ ▸ eqG ▸
      ⟨q_at j₀ k,(garrow j₀).1 k⟩

end Union

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- 背景版本与条件内版本使用同一个实际前段并。 -/
theorem Cl_stage_frame_chain_d.union_l {ω Ω z α E ξ D : M.Domain}
    (h : Cl_stage_frame_chain_d CM ω Ω z α E ξ D) (hw : M.IsOmega ω) (oa : M.IsOrdinal α) :
    ∃ T Qs Gs H As L, Cl_stage_run_d CM ω Ω z α T Qs Gs H As L E ∧
      ∀ i r, Rd_entry_d i r D → ∀ v : Fin 7 → M.Domain, Rt_tuple_d v r →
        Cl_stage_prefix_d (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) T Qs Gs H As L := by
  let Row := fun δ a F N J X => Cl_limit_row_table_d CM ω Ω z δ a E F N J X
  have frames : Cl_stage_frame_view_d K Row ω Ω α ξ D := by
    refine ⟨h.index,h.frames,?_,h.grows,h.cover⟩
    intro i r ir
    obtain_dep ⟨v,tag,sub,run⟩ := h.rows i r ir
    exact ⟨v,tag,sub,⟨⟨run.models,run.arrows,run.parameters,run.diagram,run.stage,run.common,run.carrier,
      run.move,run.fix,run.parameter⟩,run.linear,run.heights,run.common_keys,run.diagonal,run.small,run.strict⟩⟩
  obtain_dep ⟨V,tr,vd,_⟩ := ZF.tc_exists_l I Z D
  have uniform : Sc_uniform_schema_d M ω := by
    intro n φ ρ A _ total
    obtain_dep ⟨Y,F,ff,read⟩ := ZFC.collect_choice_l I CM φ ρ A total
    exact ⟨F,Y,fn0_of_function_l K ff,read⟩
  obtain_dep ⟨T,Q,G,H,As,L,run,keep⟩ := cl_frame_view_union_l K frames hw oa (ZF.separates_l Z) uniform tr vd
  exact_pack ⟨T,Q,G,H,As,L,⟨⟨run.models,run.arrows,run.parameters,run.diagram,run.stage,run.common,run.carrier,
    run.move,run.fix,run.parameter⟩,run.linear,run.heights,run.common_keys,run.diagonal,run.small,run.strict⟩,keep⟩

end YesMetaZFC.SetTheory.Pmax
end _merged_1_StageFrameUnion
