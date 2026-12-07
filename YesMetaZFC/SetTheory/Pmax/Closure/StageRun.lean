import YesMetaZFC.SetTheory.Pmax.Closure.StageAppend
import YesMetaZFC.SetTheory.Pmax.Closure.CommonLimitLegs

/-! # 同时运行可延长前段的高度与逐项保留 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- 可继续延长的实际阶段史。临界点图严格增长且仍处于背景第一不可数序数以下。 -/
structure Cl_stage_run_d (ω Ω z α T Qs Gs H As L E : M.Domain) : Prop
    extends Cl_stage_columns_d CM ω Ω z α T Qs Gs H As L E where
  linear : ∀ t s, M.mem s α → M.mem t s → Rd_entry_d t s T
  heights : M.IsSetFunction I H ∧ M.IsDomainOf I α H
  common_keys : M.IsSetFunction I L ∧ M.IsDomainOf I T L
  diagonal : ∀ t f, It_map_d L t t f → ∀ x y, Rd_entry_d x y f → x = y
  small : ∀ t k, Rd_entry_d t k H → M.mem k Ω
  strict : ∀ t s k l, M.mem t s → Rd_entry_d t k H → Rd_entry_d s l H → M.mem k l

/-- 在旧长度以内读回原模型码、每条箭头、临界点与参数。 -/
structure Cl_stage_prefix_d (α T Qs Gs H As L U A B H' As' L' : M.Domain) : Prop where
  order : ∀ t s, M.mem s α → (Rd_entry_d t s U ↔ Rd_entry_d t s T)
  heights : ∀ t k, M.mem t α → (Rd_entry_d t k H' ↔ Rd_entry_d t k H)
  parameters : ∀ t a, M.mem t α → (Rd_entry_d t a As' ↔ Rd_entry_d t a As)
  common : ∀ t s f, M.mem s α → (It_map_d L' t s f ↔ It_map_d L t s f)
  columns : ∀ i Q G Q' G', Rd_entry_d i Q Qs → Rd_entry_d i G Gs → Rd_entry_d i Q' A → Rd_entry_d i G' B →
    (∀ t c, M.mem t α → (Rd_entry_d t c Q' ↔ Rd_entry_d t c Q)) ∧
    ∀ t s f, M.mem s α → (It_map_d G' t s f ↔ It_map_d G t s f)

/-- 经实际中间列复合两次前段保留。只读取中间列在每个旧行号处的值。 -/
theorem Cl_stage_prefix_d.trans_kp_l (k : M.Models KP)
    {ω α T Q G H A L β U P R K₀ B J V W S K₁ C F : M.Domain}
    (f : Cl_stage_prefix_d α T Q G H A L U P R K₀ B J)
    (g : Cl_stage_prefix_d β U P R K₀ B J V W S K₁ C F)
    (into : M.MemberSubset α β) (qd : M.IsDomainOf (kp_pair_l k) ω Q)
    (qm : M.IsDomainOf (kp_pair_l k) ω P) (gm : M.IsDomainOf (kp_pair_l k) ω R) :
    Cl_stage_prefix_d α T Q G H A L V W S K₁ C F := by
  refine ⟨fun t s hs => (g.order t s (into s hs)).trans (f.order t s hs),
    fun t a ht => (g.heights t a (into t ht)).trans (f.heights t a ht),
    fun t a ht => (g.parameters t a (into t ht)).trans (f.parameters t a ht),
    fun t s a hs => (g.common t s a (into s hs)).trans (f.common t s a hs),?_⟩
  intro i q e w s iq ie iw is
  have hi := (qd i).mpr ⟨q,iq⟩
  obtain_dep ⟨p,ip⟩ := (qm i).mp hi
  obtain_dep ⟨r,ir⟩ := (gm i).mp hi
  have p₀ := f.columns i q e p r iq ie ip ir
  have p₁ := g.columns i p r w s ip ir iw is
  exact ⟨fun t c ht => (p₁.1 t c (into t ht)).trans (p₀.1 t c ht),
    fun t u p hu => (p₁.2 t u p (into u hu)).trans (p₀.2 t u p hu)⟩

/-- 写入新阶段而保持旧历史，临界点图仍可用于后继和极限构造。 -/
theorem Cl_stage_run_d.append_l {ω Ω z α T Qs Gs H As L E β b F' N' J' X' C D : M.Domain}
    (h : Cl_stage_run_d CM ω Ω z α T Qs Gs H As L E)
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (new : Cl_limit_row_table_d CM ω Ω z β b E F' N' J' X')
    (βΩ : M.mem β Ω) (higher : ∀ t k, Rd_entry_d t k H → M.mem k β)
    (incoming : Cl_stage_incoming_d CM ω Ω z α Qs Gs H As E β b F' N' J' X' C D) :
    ∃ η U A B H' As' L', M.SuccessorOf η α ∧ Cl_stage_run_d CM ω Ω z η U A B H' As' L' E ∧
      Cl_stage_prefix_d α T Qs Gs H As L U A B H' As' L' ∧
      Rd_entry_d α β H' ∧ Rd_entry_d α b As' ∧
      ∀ t f, M.mem t α → (It_map_d L' t α f ↔ Rd_entry_d t f D) := by
  obtain_dep ⟨η,U,A,B,H',As',L',e,hη,cols,lin,hf,hd,lf,ld,us,hr,ar,lr,er,read⟩ :=
    h.toCl_stage_columns_d.append_l CM wf hw h.linear h.heights.1 h.heights.2 h.common_keys.1 h.common_keys.2 new incoming
  have no := KP.mem_irrefl_d K α
  have ord : M.IsOrdinal α := by
    obtain_dep ⟨i,_,iw⟩ := hw.1.1
    obtain_dep ⟨Q,iq⟩ := (h.models.2 i).mp iw
    obtain_dep ⟨G,ig⟩ := (h.arrows.2 i).mp iw
    exact (h.diagram i Q G iq ig).order.ordinal
  have preserve {t : M.Domain} (ht : M.mem t α) {P Q R : Prop} (read : P ↔ Q ∨ t = α ∧ R) : P ↔ Q :=
    read.trans ⟨fun a => a.elim id (fun ⟨eq,_⟩ => (no (eq ▸ ht)).elim),Or.inl⟩
  have small t k (tk : Rd_entry_d t k H') := ((hr t k).mp tk).elim (h.small t k) (fun e => e.2.symm ▸ βΩ)
  have strict t s k l (ts : M.mem t s) (tk : Rd_entry_d t k H') (sl : Rd_entry_d s l H') : M.mem k l := by
    rcases (hr s l).mp sl with sl | ⟨rfl,rfl⟩
    · have hs := (h.heights.2 s).mpr ⟨l,sl⟩
      exact h.strict t s k l ts ((preserve (ord.transitive s hs t ts) (hr t k)).mp tk) sl
    · exact higher t k ((preserve ts (hr t k)).mp tk)
  have pre : Cl_stage_prefix_d α T Qs Gs H As L U A B H' As' L' := by
    refine ⟨fun t s hs => preserve hs (us t s),fun t k ht => preserve ht (hr t k),
      fun t a ht => preserve ht (ar t a),fun t s f hs => preserve hs (lr t s f),?_⟩
    intro i Q G Q' G' iq ig iq' ig'
    obtain_dep ⟨Q₀,G₀,r,u,v,iq₀,ig₀,_,_,_,_,qr,gr⟩ := read i Q' G' iq' ig'
    have eq := h.models.1.2 i Q₀ Q iq₀ iq
    have eq' := h.arrows.1.2 i G₀ G ig₀ ig
    subst Q₀ G₀
    exact ⟨fun t c ht => preserve ht (qr t c),fun t s f hs => preserve hs (gr t s f)⟩
  have diagonal t f (tf : It_map_d L' t t f) x y (xy : Rd_entry_d x y f) : x = y := by
    rcases (lr t t f).mp tf with tf | ⟨eq,⟨_,rfl⟩ | tf⟩
    · exact h.diagonal t f tf x y xy
    · exact ((er x y).mp xy).2
    · exact (no (eq ▸ (incoming.common.2 t).mpr ⟨f,tf⟩)).elim
  refine_pack ⟨η,U,A,B,H',As',L',hη,⟨cols,lin,⟨hf,hd⟩,⟨lf,ld⟩,diagonal,small,strict⟩,pre,
    (hr α β).mpr (.inr ⟨rfl,rfl⟩),(ar α b).mpr (.inr ⟨rfl,rfl⟩),?_⟩
  intro t f ht
  refine (lr t α f).trans ⟨?_,fun hf => .inr ⟨rfl,.inr hf⟩⟩
  rintro (⟨r,tag,rf⟩ | ⟨_,⟨rfl,_⟩ | tf⟩)
  · obtain_dep ⟨i,_,iw⟩ := hw.1.1
    obtain_dep ⟨Q,iq⟩ := (h.models.2 i).mp iw
    obtain_dep ⟨G,ig⟩ := (h.arrows.2 i).mp iw
    exact (no ((h.diagram i Q G iq ig).order.bound t α ⟨r,tag,(h.common_keys.2 r).mpr ⟨f,rf⟩⟩).2).elim
  · exact (no ht).elim
  · exact tf

/-- 可数极限从实际同一份阶段史取极限并写回整行和入腿。 -/
theorem Cl_stage_run_d.limit_append_l {ω Ω z α T Qs Gs H As L E : M.Domain}
    (h : Cl_stage_run_d CM ω Ω z α T Qs Gs H As L E)
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (zero : ∀ x, ¬ M.mem x z)
    (hΩ : M.IsHartogsNumber I Ω ω) (lim : M.IsLimitOrdinal α) (αΩ : M.mem α Ω)
    (ef : M.IsSetFunction I E) :
    ∃ η U A B H' As' L' β b F N J X D, M.SuccessorOf η α ∧ Cl_stage_run_d CM ω Ω z η U A B H' As' L' E ∧
      Cl_stage_prefix_d α T Qs Gs H As L U A B H' As' L' ∧ Cl_limit_row_table_d CM ω Ω z β b E F N J X ∧
      Rd_entry_d α β H' ∧ Rd_entry_d α b As' ∧
      (∀ x, M.mem x β ↔ ∃ t k, Rd_entry_d t k H ∧ M.mem x k) ∧
      (∀ x, M.mem x b ↔ ∃ t a, Rd_entry_d t a As ∧ M.mem x a) ∧
      (∀ t f, M.mem t α → (It_map_d L' t α f ↔ Rd_entry_d t f D)) ∧
      (∀ x, M.mem x X ↔ ∃ t j y, Rd_entry_d t j D ∧ Rd_entry_d y x j) := by
  obtain_dep ⟨C,table⟩ := h.toCl_stage_columns_d.cones_l CM wf hw zero hΩ lim (.inr αΩ) h.linear
    h.heights.1 h.heights.2 h.small h.strict ef
  obtain_dep ⟨D,legs⟩ := cl_limit_legs_zfc_l CM (α := α) (C := C)
  obtain_dep ⟨β,b,F,N,J,X,core,_,small,_,sup,higher,param,fans,move,_,cover⟩ :=
    h.toCl_stage_columns_d.simultaneous_limit_l CM wf hw zero hΩ lim h.linear
      h.heights.1 h.heights.2 h.common_keys.1 h.small h.strict ef table legs
  obtain ⟨βΩ,count⟩ := small αΩ
  have new : Cl_limit_row_table_d CM ω Ω z β b E F N J X := ⟨core,count⟩
  have incoming : Cl_stage_incoming_d CM ω Ω z α Qs Gs H As E β b F N J X C D := by
    refine ⟨⟨table.function,table.domain⟩,⟨legs.function,legs.domain⟩,?_,?_⟩
    · intro i Q G r Y iq ig ir iy
      obtain_dep ⟨v,tag,eq,sm,cone,_⟩ := fans i r Q G Y ir iq ig iy
      exact ⟨v,tag,eq,sm,cone.toIt_embedding_d⟩
    · intro t j δ a F₀ N₀ J₀ X₀ tj old tδ ta stage
      obtain_dep ⟨_,jδ,ja,fix,_,_,read⟩ := move t j tj δ a F₀ N₀ J₀ X₀ old tδ ta stage
      refine ⟨jδ,ja,fix,fun i Y A iy ia => ?_⟩
      obtain_dep ⟨image,Q,G,r,f,c,R,v,iq,ig,ir,tag,tf,tc,sm,_,_,_,eq⟩ := read i Y A iy ia
      exact_pack ⟨image,Q,G,r,f,c,R,v,iq,ig,ir,tag,tf,tc,sm,eq⟩
  obtain_dep ⟨η,U,A,B,H',As',L',hη,out,pre,tip,aTip,edges⟩ := h.append_l CM wf hw new βΩ higher incoming
  exact_pack ⟨η,U,A,B,H',As',L',β,b,F,N,J,X,D,hη,out,pre,new,tip,aTip,sup,param,edges,cover⟩

end YesMetaZFC.SetTheory.Pmax
