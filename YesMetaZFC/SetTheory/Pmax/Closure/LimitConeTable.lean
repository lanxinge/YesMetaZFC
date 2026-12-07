import YesMetaZFC.SetTheory.Pmax.Closure.LimitPairedArchive
import YesMetaZFC.SetTheory.Pmax.Closure.LimitConeAgreement
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.WeakAnswerTreeSyntax

/-! # 收集同时迭代全部行的实际传递极限 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- 阶段史按行分列。两列的阶段箭头是同一张共同过渡图的限制。 -/
structure Cl_stage_columns_d (ω Ω z α T Qs Gs H As L E : M.Domain) : Prop where
  models : M.IsSetFunction I Qs ∧ M.IsDomainOf I ω Qs
  arrows : M.IsSetFunction I Gs ∧ M.IsDomainOf I ω Gs
  parameters : M.IsSetFunction I As ∧ M.IsDomainOf I α As
  diagram : ∀ i Q G, Rd_entry_d i Q Qs → Rd_entry_d i G Gs → It_diagram_d I ω α T Q G
  stage : ∀ t, M.mem t α → ∃ δ a F N J X, Cl_limit_row_table_d CM ω Ω z δ a E F N J X ∧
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

/-- 从同一实际阶段表恢复任意一列的内部模型和原理想。 -/
theorem Cl_stage_columns_d.stage_row_l {ω Ω z α T Qs Gs H As L E t i Q c X R δ a F N J W : M.Domain}
    (h : Cl_stage_columns_d CM ω Ω z α T Qs Gs H As L E)
    (table : Cl_limit_row_table_d CM ω Ω z δ a E F N J W)
    (stage : ∀ i Q, Rd_entry_d i Q Qs → ∃ c Y R, Rd_entry_d i Y N ∧ Rd_entry_d t c Q ∧ Smem_d I c Y R)
    (iq : Rd_entry_d i Q Qs) (tc : Rd_entry_d t c Q) (src : Smdl_d I c X R) :
    ∃ U, Rd_entry_d i X N ∧ Rd_entry_d i U J ∧ M.TransitiveSet X ∧ Smem_d I c X R ∧
      M.IsOrdinal δ ∧ M.mem δ X := by
  obtain_dep ⟨d,Y,S,iy,td,sm⟩ := stage i Q iq
  obtain_dep ⟨G,ig⟩ := (h.arrows.2 i).mp ((h.models.2 i).mpr ⟨Q,iq⟩)
  have eq := (h.diagram i Q G iq ig).model_function.2 t d c td tc
  subst d
  obtain_dep ⟨eqY,eqS⟩ := smdl_unique_l I sm.1 src
  subst Y S
  obtain_dep ⟨U,iu⟩ := (table.ideals.2 i).mp ((table.models.2 i).mpr ⟨X,iy⟩)
  obtain_dep ⟨_,_,_,work,_⟩ := table.theory i X U iy iu
  exact_pack ⟨U,iy,iu,work.transitive,sm,work.limit.1,work.kappa_mem⟩

/-- 普通根腿把条件参数送到当前行中的实际末参数，仍为当前高度的子集。 -/
theorem Cl_row_core_d.parameter_l {ω Ω z δ a E F N J X i Y L : M.Domain}
    (h : Cl_row_core_d CM ω Ω z δ a E F N J X) (wf : WellFounded M.mem) (hw : M.IsOmega ω)
    (iy : Rd_entry_d i Y N) (il : Rd_entry_d i L J) : M.mem a Y ∧ M.MemberSubset a δ := by
  obtain_dep ⟨p,P,_,w,_,_,_,record,y,_⟩ := h.row i Y L iy il
  obtain_dep ⟨_,root⟩ := P.row_l Z wf hw
  obtain_dep ⟨hist,_,tip,tr,src,j,κ,aImg,_,_⟩ := cl_limit_record_read_l Z hw P root record
  have em := hist.diagram.elementary z δ (w 14) P.c P.D P.R (w 11) (w 12) (w 13)
    j hist.first tip P.src.1 src.1
  have move := smap_delta_l I Z hw P.transitive tr P.src src em (n := 2)
    (Formula.subset (.bound 0) (.bound 1)) (by simp -implicitDefEqProofs) (.atom ..)
    ⟨fun i => [P.a.val,P.k.val].get i,fun _ => a⟩ ⟨fun i => [a,δ].get i,fun _ => a⟩
    (Fin.cases aImg (Fin.cases κ fun i => i.elim0))
  simp only [Formula.satisfies_subset_iff] at move
  exact ⟨y ▸ em.1.1.output_mem_of_pairMember aImg,move.mp (cl_condition_parameter_subset_l Z P)⟩

private set_predicate Cl_cone_column_d / cl_cone_column_m (ω α Qs Gs i r) in M using Z, Z.1, K, I :=
  ⟪∃ Q G, ∃ v : 4, rd_entry0_sat_l(i,Q,Qs) ∧ rd_entry0_sat_l(i,G,Gs) ∧
    rt_tuple_sat_l(v,r) ∧ Formula.satisfies_isTransitive_iff(v[1] ) ∧ Smem_d(v[0] ,v[1] ,v[2] ) ∧
    it_cone_sat_l(ω,α,Q,G,v[0] ,v[1] ,v[2] ,v[3] )⟫

/-- 按原模型列编号的传递极限表。后续档案和共同箭头消费这一张图。 -/
structure Cl_limit_cones_d (kp : M.Models KP) (ω α Qs Gs C : M.Domain) : Prop where
  function : M.IsSetFunction (kp_pair_l kp) C
  domain : M.IsDomainOf (kp_pair_l kp) ω C
  row : ∀ i r Q G, Rd_entry_d i r C → Rd_entry_d i Q Qs → Rd_entry_d i G Gs →
    ∃ v : Fin 4 → M.Domain, Rt_tuple_d v r ∧ M.TransitiveSet (v 1) ∧ Smem_d (kp_pair_l kp) (v 0) (v 1) (v 2) ∧
      It_cone_d (kp_pair_l kp) ω α Q G (v 0) (v 1) (v 2) (v 3)

/-- 在背景模型内把所有传递极限连同整张腿图收集成一张实际函数。
    每列的存在性来自较晚列的档案解码和原条件可迭代性。 -/
theorem Cl_stage_columns_d.cones_l {ω Ω z α T Qs Gs H As L E : M.Domain}
    (h : Cl_stage_columns_d CM ω Ω z α T Qs Gs H As L E)
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (zero : ∀ x, ¬ M.mem x z)
    (hΩ : M.IsHartogsNumber I Ω ω) (lim : M.IsLimitOrdinal α) (αΩ : α = Ω ∨ M.mem α Ω)
    (lin : ∀ t s, M.mem s α → M.mem t s → Rd_entry_d t s T)
    (hh : M.IsSetFunction I H) (dom : M.IsDomainOf I α H)
    (small : ∀ i k, Rd_entry_d i k H → M.mem k Ω)
    (strict : ∀ i l k q, M.mem i l → Rd_entry_d i k H → Rd_entry_d l q H → M.mem k q)
    (ef : M.IsSetFunction I E) :
    ∃ C, Cl_limit_cones_d K ω α Qs Gs C := by
  let φ : BinarySchema 4 := {
    code := closedₛ cl_cone_column_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 1) .newest }
  let ρ : Env M 4 := ⟨fun i => [ω,α,Qs,Gs].get i,fun _ => ω⟩
  have sat i r : φ.denote ρ i r ↔ ∃ Q G, ∃ v : Fin 4 → M.Domain, Rd_entry_d i Q Qs ∧ Rd_entry_d i G Gs ∧
      Rt_tuple_d v r ∧ M.TransitiveSet (v 1) ∧ Smem_d I (v 0) (v 1) (v 2) ∧
        It_cone_d I ω α Q G (v 0) (v 1) (v 2) (v 3) := by
    simp only [φ,schema_eval,cl_cone_column_sat_l CM,Cl_cone_column_d]
    rfl
  obtain_dep ⟨_,C,fn,read⟩ := ZFC.collect_choice_l I CM φ ρ ω (fun i iw => by
    obtain_dep ⟨l,s,lw⟩ := hw.1.2 i iw
    obtain_dep ⟨Q,iq⟩ := (h.models.2 i).mp iw
    obtain_dep ⟨G,ig⟩ := (h.arrows.2 i).mp iw
    obtain_dep ⟨Q',lq⟩ := (h.models.2 l).mp lw
    obtain_dep ⟨G',lg⟩ := (h.arrows.2 l).mp lw
    have stage t (ht : M.mem t α) := h.stage t ht
    obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,witness⟩ :=
      cl_limit_row_from_tables_l CM wf hw zero hΩ lim αΩ (h.diagram i Q G iq ig) (h.diagram l Q' G' lq lg)
        lin (h.common i l Q G Q' G' iq ig lq lg) (fun t s j c X R d Y S => h.carrier i Q t s j c X R d Y S iq)
        hh dom small strict (fun t s g k q => h.move l G' t s g k q lg) (fun t s g k => h.fix l G' t s g k lg)
        ef s.predecessor_mem (fun t ht => by
          obtain_dep ⟨δ,a,F,N,J,X,table,tk,_,cols⟩ := stage t ht
          obtain_dep ⟨c,Y,R,iy,tc,sy⟩ := cols i Q iq
          obtain_dep ⟨d,W,S,lW,td,sw⟩ := cols l Q' lq
          obtain_dep ⟨U,iU⟩ := (table.ideals.2 i).mp iw
          obtain_dep ⟨V,lV⟩ := (table.ideals.2 l).mp lw
          exact_pack ⟨δ,a,F,N,J,X,table,tk,Y,U,W,V,c,R,d,S,iy,iU,lW,lV,tc,sy,td,sw⟩)
    obtain_dep ⟨_,_,_,Y,_,_,_,_,_,_,_,_,_,_,_,iso,_,_,_,_,params⟩ := witness
    obtain_dep ⟨_,_,_,_,_,_,_,c,R,P,src,cone⟩ := params
    let v : Fin 4 → M.Domain := fun k => [c,Y,R,P].get k
    obtain_dep ⟨r,tag⟩ := rt_tuple_exists_l K v
    exact ⟨r,(sat i r).mpr ⟨Q,G,v,iq,ig,tag,iso.transitive,src,cone⟩⟩)
  refine ⟨C,⟨fn.1,fn.2.1,fun i r Q G ir iq ig => ?_⟩⟩
  obtain_dep ⟨Q',G',v,iq',ig',tag,tr,src,cone⟩ := (sat i r).mp (read i r ir)
  have eq := h.models.1.2 i Q' Q iq' iq
  have eq' := h.arrows.1.2 i G' G ig' ig
  exact ⟨v,tag,tr,src,eq ▸ eq' ▸ cone⟩

/-- 任意两列的传递极限腿在同一旧阶段上相容，并保留旧载体的成员关系。 -/
theorem Cl_stage_columns_d.compare_l {ω Ω z α T Qs Gs H As L E i l Q G Q' G' c X R F d Y S F' : M.Domain}
    (h : Cl_stage_columns_d CM ω Ω z α T Qs Gs H As L E) (hw : M.IsOmega ω)
    (ne : ∃ t, M.mem t α) (lin : ∀ t s, M.mem s α → M.mem t s → Rd_entry_d t s T)
    (il : M.mem i l) (iq : Rd_entry_d i Q Qs) (ig : Rd_entry_d i G Gs)
    (lq : Rd_entry_d l Q' Qs) (lg : Rd_entry_d l G' Gs)
    (sc : It_cone_d I ω α Q G c X R F) (lc : It_cone_d I ω α Q' G' d Y S F')
    (sx : Smem_d I c X R) (sy : Smem_d I d Y S) (tx : M.TransitiveSet X) (ty : M.TransitiveSet Y) :
    M.mem X Y ∧
      (∀ t b A V f, Rd_entry_d t b Q → Smdl_d I b A V → Rd_entry_d t f F' → Rd_entry_d A X f) ∧
      ∀ t f g x y, Rd_entry_d t f F → Rd_entry_d t g F' → Rd_entry_d x y f → Rd_entry_d x y g := by
  have rows t c X R d Y S (tc : Rd_entry_d t c Q) (td : Rd_entry_d t d Q')
      (mc : Smdl_d I c X R) (md : Smdl_d I d Y S) :
      Smem_d I c X R ∧ Smem_d I d Y S ∧ M.TransitiveSet X ∧ M.TransitiveSet Y ∧
        M.mem X Y ∧ M.MemberSubset X Y := by
    obtain_dep ⟨δ,a,F,N,J,W,table,_,_,stage⟩ := h.stage t (((h.diagram i Q G iq ig).model_domain t).mpr ⟨c,tc⟩)
    obtain_dep ⟨U,ix,iu,tx,sx,_,_⟩ := h.stage_row_l CM table stage iq tc mc
    obtain_dep ⟨V,ly,lv,ty,sy,_,_⟩ := h.stage_row_l CM table stage lq td md
    exact_pack ⟨sx,sy,tx,ty,(table.link il ix iu ly lv).1,table.nested_l CM il ix ly⟩
  have sd := h.diagram i Q G iq ig
  have ld := h.diagram l Q' G' lq lg
  obtain_dep ⟨A,B,pair,mark,idGraph⟩ := cl_limit_pair_rows_l CM hw sd ld
    (fun t c X R d Y S tc td mc md => by
      obtain_dep ⟨sx,sy,_,_,xy,sub⟩ := rows t c X R d Y S tc td mc md
      exact ⟨sx,sy,xy,sub⟩)
    (h.common i l Q G Q' G' iq ig lq lg) (fun t s j c X R d Y S => h.carrier i Q t s j c X R d Y S iq)
  obtain_dep ⟨xy,images,agree⟩ := cl_transitive_pair_limit_l Z hw ne sd ld
    (cl_linear_branch_l Z.1 sd.order lin) pair mark idGraph
    (fun t c X R d Y S tc td mc md => by
      obtain_dep ⟨_,sy,tx,ty,_,_⟩ := rows t c X R d Y S tc td mc md
      exact ⟨tx,ty,sy⟩) sc lc sx sy tx ty
  exact ⟨xy,fun t b V S f tb sm tf => images t V f (mark t b V S tb sm) tf,agree⟩

/-- 每列传递极限内的临界点由同一张旧高度图确定。 -/
theorem Cl_stage_columns_d.height_l {ω Ω z α T Qs Gs H As L E i Q G c X R P : M.Domain}
    (h : Cl_stage_columns_d CM ω Ω z α T Qs Gs H As L E) (hw : M.IsOmega ω)
    (ne : ∃ t, M.mem t α) (lin : ∀ t s, M.mem s α → M.mem t s → Rd_entry_d t s T)
    (hh : M.IsSetFunction I H) (dom : M.IsDomainOf I α H)
    (iq : Rd_entry_d i Q Qs) (ig : Rd_entry_d i G Gs) (cone : It_cone_d I ω α Q G c X R P)
    (sm : Smem_d I c X R) (tr : M.TransitiveSet X) :
    ∃ β, M.IsOrdinal β ∧ (∀ x, M.mem x β ↔ ∃ t k, Rd_entry_d t k H ∧ M.mem x k) ∧
      (∀ t k f, Rd_entry_d t k H → Rd_entry_d t f P → Rd_entry_d k β f) ∧
      ∀ t k f x, Rd_entry_d t k H → Rd_entry_d t f P → M.mem x k → Rd_entry_d x x f := by
  have d := h.diagram i Q G iq ig
  refine cl_transitive_limit_height_l Z hw ne d lin ?_ cone dom ?_
    (fun t s g k p => h.move i G t s g k p ig) (fun t s g k => h.fix i G t s g k ig) sm tr
  · intro t b tb
    obtain_dep ⟨δ,a,F,N,J,W,table,_,_,stage⟩ := h.stage t ((d.model_domain t).mpr ⟨b,tb⟩)
    obtain_dep ⟨b',Y,S,_,tb',src⟩ := stage i Q iq
    have eq := d.model_function.2 t b' b tb' tb
    subst b'
    obtain_dep ⟨_,_,_,ty,sm,_,_⟩ := h.stage_row_l CM table stage iq tb src.1
    exact ⟨Y,S,ty,sm⟩
  · intro t k b Y S tk tb src
    obtain_dep ⟨δ,a,F,N,J,W,table,tδ,_,stage⟩ := h.stage t ((dom t).mpr ⟨k,tk⟩)
    obtain_dep ⟨_,_,_,_,_,ord,bY⟩ := h.stage_row_l CM table stage iq tb src.1
    exact hh.2 t δ k tδ tk ▸ ⟨ord,bY⟩

end YesMetaZFC.SetTheory.Pmax
