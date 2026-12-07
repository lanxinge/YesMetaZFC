import YesMetaZFC.SetTheory.Pmax.Closure.ScheduledTapeSeedRead

/-! # 同时运行的末理想与目标正规有界理想逐行对齐 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal Ideal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- 比较同一阶段的各行理想。归属可以在包含该集合的任一行中检验。 -/
theorem cl_row_ideal_reflect_l {ω Ω z δ a E F N J X i Y U A : M.Domain}
    (hw : M.IsOmega ω) (h : Cl_row_core_d CM ω Ω z δ a E F N J X)
    (iy : Rd_entry_d i Y N) (iu : Rd_entry_d i U J) (ay : M.mem A Y) :
    (∃ l V, Rd_entry_d l V J ∧ M.mem A V) ↔ M.mem A U := by
  refine ⟨?_,fun au => ⟨i,U,iu,au⟩⟩
  rintro ⟨l,V,lv,av⟩
  have iω := (h.models.2 i).mpr ⟨Y,iy⟩
  have lω := (h.ideals.2 l).mpr ⟨V,lv⟩
  obtain_dep ⟨W,lw⟩ := (h.models.2 l).mp lω
  rcases (hw.isOrdinal K).wellOrder.linear.compare i iω l lω with eq | il | li
  · have e := Z.1.eq_of_same_members i l eq
    exact h.ideals.1.2 l V U lv (e ▸ iu) ▸ av
  · exact (h.link il iy iu lw lv).2.1.2 A ay av
  · exact ((h.link li lw lv iy iu).2.1.1 A av).2

/-- 使用同一原行的极限锥从末端读回元素。两次交换律把种子检验精确运输到末端。 -/
theorem Cl_scheduled_endpoint_d.ideal_trace_l {ω Ω z E P S F T Q G H As L a F' N J X R D C : M.Domain}
    (h : Cl_scheduled_endpoint_d CM ω Ω z E P S F T Q G H As L a F' N J X R D C)
    (hw : M.IsOmega ω) (hΩ : M.IsHartogsNumber I Ω ω) {J₀ : M.Domain}
    (ideal : Id_ideal_d Ω J₀) (bounded : Id_bounded_d Ω J₀) (normal : Id_normal_d Ω J₀)
    (positive : ∀ p W, Rd_entry_d p W S → Id_pos_d Ω J₀ W)
    {l Y V : M.Domain} (ly : Rd_entry_d l Y N) (lv : Rd_entry_d l V J) : Co_ns_trace0_d V Y J₀ := by
  classical
  have lim := co_hartogs_omega_limit_l K hw hΩ
  have lω := (h.core.models.2 l).mpr ⟨Y,ly⟩
  obtain_dep ⟨q,lq⟩ := (h.stages.models.2 l).mp lω
  obtain_dep ⟨g,lg⟩ := (h.stages.arrows.2 l).mp lω
  obtain_dep ⟨r,lr⟩ := (h.cones.2 l).mp lω
  obtain_dep ⟨c,tag,_,dst,cone⟩ := h.cone l r q g Y lr lq lg ly
  obtain_dep ⟨_,_,_,endRow,_⟩ := h.core.theory l Y V ly lv
  let diag := h.stages.diagram l q g lq lg
  have common {i k f M₀ d W} (ik : It_map_d g i k f) (ic : Rd_entry_d i d q) (src : Smem_d I d M₀ W) :
      ∃ j, It_map_d L i k j ∧ (∀ x y, Rd_entry_d x y f ↔ M.mem x M₀ ∧ Rd_entry_d x y j) := by
    obtain_dep ⟨j,ij,read⟩ := h.stages.common l l q g q g lq lg lq lg i k f f ik ik
    exact ⟨j,ij,(read d M₀ W d M₀ W ic ic src.1 src.1).1⟩
  have uniq {i k f j} (if' : It_map_d L i k f) (ij : It_map_d L i k j) : f = j := by
    obtain_dep ⟨p,pt,pf⟩ := if'
    obtain_dep ⟨q,qt,qj⟩ := ij
    exact h.stages.common_keys.1.2 p f j pf (kpair_unique_l M Z.1 qt pt ▸ qj)
  have above {i k b d} (iΩ : M.mem i Ω) (kΩ : M.mem k Ω)
      (ib : Rd_entry_d i b H) (kd : Rd_entry_d k d H) (bd : M.mem b d) : M.mem i k := by
    rcases lim.1.wellOrder.linear.compare i iΩ k kΩ with eq | ik | ki
    · have e := Z.1.eq_of_same_members i k eq
      exact False.elim (KP.mem_irrefl_d K d (h.stages.heights.1.2 k b d (e ▸ ib) kd ▸ bd))
    · exact ik
    · exact False.elim (KP.mem_irrefl_d K b ((lim.1.mem (h.stages.small i b ib)).transitive d
        (h.stages.strict k i d b ki kd ib) b bd))
  have read {i t s j f B A : M.Domain} {v : Fin 7 → M.Domain} {u : Fin 4 → M.Domain} {w : Fin 6 → M.Domain}
      (it : Rd_entry_d i t F) (pack : Cl_tape_slots_d t s v u w) (ij : Rd_entry_d i j D)
      (if' : Rd_entry_d i f (c 3)) (AB : Rd_entry_d A B f) (sub : M.MemberSubset B Ω)
      {k b : M.Domain} (ik : M.mem i k) (kb : Rd_entry_d k b H) :
      (M.mem B V → ¬ M.mem b B) ∧
      (∀ n p W, Rd_entry_d n A (u 2) → KPair_d M p i n → Rd_entry_d p W S → M.mem b W →
        ¬ M.mem B V → M.mem b B) := by
    have kΩ := (h.stages.heights.2 k).mpr ⟨b,kb⟩
    obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,charts,_⟩ := h.stage_leg i t s j v u w it pack ij
    obtain_dep ⟨d₀,Y₀,W₀,lY₀,id₀,src₀⟩ := charts l q lq
    have em₀ := cone.elementary i f d₀ Y₀ W₀ if' id₀ src₀.1
    obtain ⟨t₁,kt⟩ := (h.run.1.2.2 k).mp kΩ
    obtain_dep ⟨_,s₁,_,v₁,u₁,w₁,pack₁,_,_⟩ := cl_tape_next_read_l K h.run kt
    obtain ⟨j₁,kj⟩ := (h.legs.2 k).mp kΩ
    obtain_dep ⟨rows₁,kb',_,_,_,_,_,kΩ',_,_,ideals₁,charts₁,rest₁⟩ := h.stage_leg k t₁ s₁ j₁ v₁ u₁ w₁ kt pack₁ kj
    have eb := h.stages.heights.1.2 k b (w₁ 0) kb kb'
    subst b
    obtain_dep ⟨d₁,Y₁,W₁,lY₁,kd₁,src₁⟩ := charts₁ l q lq
    obtain ⟨V₁,lV₁⟩ := (rows₁.ideals.2 l).mp lω
    obtain_dep ⟨_,_,_,row₁,_⟩ := rows₁.theory l Y₁ V₁ lY₁ lV₁
    obtain ⟨f₁,kf⟩ := (cone.domain k).mp kΩ
    have restrict₁ := (rest₁ l Y₁ Y q g r c f₁ lY₁ ly lq lg lr tag kf).2
    have em₁ := cone.elementary k f₁ d₁ Y₁ W₁ kf kd₁ src₁.1
    obtain ⟨p₁,ip₁⟩ := diag.map_l Z (h.stages.linear i k kΩ ik)
    obtain_dep ⟨A₁,A₁Y,AA₁⟩ := (diag.elementary i k p₁ d₀ Y₀ W₀ d₁ Y₁ W₁ ip₁ id₀ kd₁ src₀.1 src₁.1).1.1.2.2
      A (em₀.1.1.input_mem_of_pairMember AB)
    obtain_dep ⟨B₁,_,A₁B₁⟩ := em₁.1.1.2.2 A₁ A₁Y
    have A₁B : Rd_entry_d A₁ B f₁ := em₀.1.1.1.2 A B₁ B
      (cone.commute i k p₁ f f₁ ip₁ if' kf A A₁ B₁ AA₁ A₁B₁) AB ▸ A₁B₁
    have reflect := em₁.member_l I Z hw src₁ dst A₁B
      (restrict₁ V₁ V |>.mpr ⟨row₁.ideal_mem,ideals₁ l V₁ V lV₁ lv⟩)
    have subset := (em₁.subset_l Z hw row₁.transitive endRow.transitive src₁ dst A₁B
      ((restrict₁ (w₁ 0) Ω).mpr ⟨row₁.kappa_mem,kΩ'⟩)).mpr sub
    obtain_dep ⟨η,j₂,U,ηΩ,succ,kη,avoid,request,seed⟩ := h.successor_seed_l CM hw lim kt pack₁
    obtain ⟨t₂,ηt⟩ := (h.run.1.2.2 η).mp ηΩ
    obtain_dep ⟨_,s₂,_,v₂,u₂,w₂,pack₂,_,_⟩ := cl_tape_next_read_l K h.run ηt
    obtain ⟨j₃,ηj⟩ := (h.legs.2 η).mp ηΩ
    obtain_dep ⟨rows₂,ηb,_,_,_,_,_,_,_,fix,_,charts₂,rest₂⟩ := h.stage_leg η t₂ s₂ j₃ v₂ u₂ w₂ ηt pack₂ ηj
    obtain_dep ⟨d₂,Y₂,W₂,lY₂,ηd₂,src₂⟩ := charts₂ l q lq
    obtain ⟨f₂,ηf⟩ := (cone.domain η).mp ηΩ
    obtain ⟨p₂,kp₂⟩ := diag.map_l Z (h.stages.linear k η ηΩ succ.predecessor_mem)
    obtain_dep ⟨A₂,A₂Y,A₁A₂⟩ := (diag.elementary k η p₂ d₁ Y₁ W₁ d₂ Y₂ W₂ kp₂ kd₁ ηd₂ src₁.1 src₂.1).1.1.2.2 A₁ A₁Y
    obtain_dep ⟨j₄,kj₄,p₂j⟩ := common kp₂ kd₁ src₁
    have A₁A₂' := uniq kj₄ kη ▸ ((p₂j A₁ A₂).mp A₁A₂).2
    have seed' := seed A₁ A₂ ((rows₁.union A₁).mpr ⟨l,lω,Y₁,lY₁,A₁Y⟩) subset A₁A₂'
    have em₂ := cone.elementary η f₂ d₂ Y₂ W₂ ηf ηd₂ src₂.1
    obtain_dep ⟨B₂,_,A₂B₂⟩ := em₂.1.1.2.2 A₂ A₂Y
    have A₂B : Rd_entry_d A₂ B f₂ := em₁.1.1.1.2 A₁ B₂ B
      (cone.commute k η p₂ f₁ f₂ kp₂ kf ηf A₁ A₂ B₂ A₁A₂ A₂B₂) A₁B ▸ A₂B₂
    have fixed := fix (w₁ 0) (h.stages.strict k η (w₁ 0) (w₂ 0) succ.predecessor_mem kb' ηb)
    have restrict₂ := (rest₂ l Y₂ Y q g r c f₂ lY₂ ly lq lg lr tag ηf).2
    obtain ⟨V₂,lV₂⟩ := (rows₂.ideals.2 l).mp lω
    obtain_dep ⟨_,_,_,row₂,_⟩ := rows₂.theory l Y₂ V₂ lY₂ lV₂
    have wY := row₂.transitive (w₂ 0) row₂.kappa_mem (w₁ 0)
      (h.stages.strict k η (w₁ 0) (w₂ 0) succ.predecessor_mem kb' ηb)
    have test := (em₂.member_l I Z hw src₂ dst ((restrict₂ (w₁ 0) (w₁ 0)).mpr ⟨wY,fixed⟩) A₂B).symm.trans seed'
    refine ⟨fun bv wb => avoid l V₁ lV₁ A₁ (reflect.mpr bv) (test.mp wb),?_⟩
    intro n p W nA pt pW wW bv
    obtain_dep ⟨j,ikj,read⟩ := common ip₁ id₀ src₀
    exact test.mpr (request A₁ ⟨(rows₁.union A₁).mpr ⟨l,lω,Y₁,lY₁,A₁Y⟩,subset,
      fun l₁ V₂ lv₂ v₂A => bv (reflect.mp ((cl_row_ideal_reflect_l CM hw rows₁.toCl_row_core_d lY₁ lV₁ A₁Y).mp ⟨l₁,V₂,lv₂,v₂A⟩)),
      i,n,p,W,t,s,A,j,pt,pW,wW,it,v,u,w,pack,nA,ikj,((read A A₁).mp AA₁).2⟩)
  obtain ⟨C₀,comp⟩ := KP.difference_exists_d K C Ω
  have cJ := cl_club_complement_ideal_l K lim ideal.1 bounded normal h.club comp
  have tail {i a b : M.Domain} (ia : Rd_entry_d i a H)
      (bC : M.mem b C) (s : M.mem a b) : ∃ k, M.mem i k ∧ Rd_entry_d k b H := by
    obtain_dep ⟨k,kb⟩ := (h.range b).mp bC
    exact ⟨k,above ((h.stages.heights.2 i).mpr ⟨a,ia⟩) ((h.stages.heights.2 k).mpr ⟨b,kb⟩) ia kb s,kb⟩
  -- 与临界点俱乐部错开或落在其指定位置以下的两类点，共同属于目标理想。
  have exceptions {i a : M.Domain} (ia : Rd_entry_d i a H) :
      ∃ U, M.mem U J₀ ∧ ∀ b, M.mem b Ω → ¬ M.mem b U → ∃ k, M.mem i k ∧ Rd_entry_d k b H := by
    have aΩ := h.stages.small i a ia
    obtain_dep ⟨β,βΩ,aβ⟩ := lim.2.2 a aΩ
    obtain_dep ⟨U,uJ,spec⟩ := ideal.1.2.2.2 C₀ β cJ (bounded β βΩ)
    refine ⟨U,uJ,fun b bΩ no => ?_⟩
    have bC : M.mem b C := Classical.byContradiction fun nc =>
      no ((spec b).mpr (.inl ((comp b).mpr ⟨bΩ,nc⟩)))
    have a_b : M.mem a b := by
      rcases lim.1.wellOrder.linear.compare a aΩ b bΩ with eq | ab | ba
      · exact (no ((spec b).mpr (.inr (K.1.eq_of_same_members a b eq ▸ aβ)))).elim
      · exact ab
      · exact (no ((spec b).mpr (.inr ((lim.1.mem βΩ).transitive a aβ b ba)))).elim
    exact tail ia bC a_b
  apply co_ns_trace0_iff_l.mpr
  intro B
  constructor
  · intro bv
    have bY := endRow.transitive V endRow.ideal_mem B bv
    have sub : M.MemberSubset B Ω := fun k kb =>
      ((endRow.model.2 k Ω).mp (endRow.ideal.1.1 ⟨B,bY⟩
        ((endRow.model.2 B V).mpr ⟨bY,endRow.ideal_mem,bv⟩) ⟨k,endRow.transitive B bY k kb⟩
        ((endRow.model.2 k B).mpr ⟨endRow.transitive B bY k kb,bY,kb⟩))).2.2
    obtain_dep ⟨i,f,A,if',AB⟩ := cone.cover B bY
    have iΩ := (cone.domain i).mpr ⟨f,if'⟩
    obtain_dep ⟨t,it⟩ := (h.run.1.2.2 i).mp iΩ
    obtain_dep ⟨_,s,_,v,u,w,pack,_,_⟩ := cl_tape_next_read_l K h.run it
    obtain_dep ⟨j,ij⟩ := (h.legs.2 i).mp iΩ
    obtain_dep ⟨_,ib,_,_,_,_,_,_,_,_,_,_,_⟩ := h.stage_leg i t s j v u w it pack ij
    obtain_dep ⟨U,uJ,rest⟩ := exceptions ib
    refine ⟨bY,ideal.1.2.2.1 U B uJ (fun b bB => Classical.byContradiction fun nb => ?_)⟩
    obtain_dep ⟨k,ik,kb⟩ := rest b (sub b bB) nb
    exact (read it pack ij if' AB sub ik kb).1 bv bB
  · rintro ⟨bY,bJ⟩
    apply Classical.byContradiction
    intro nb
    have sub := ideal.1.1 B bJ
    obtain_dep ⟨i,f,A,if',AB⟩ := cone.cover B bY
    have iΩ := (cone.domain i).mpr ⟨f,if'⟩
    obtain_dep ⟨t,it⟩ := (h.run.1.2.2 i).mp iΩ
    obtain_dep ⟨_,s,_,v,u,w,pack,_,_⟩ := cl_tape_next_read_l K h.run it
    obtain_dep ⟨j,ij⟩ := (h.legs.2 i).mp iΩ
    obtain_dep ⟨rows,ib,_,en,onto,_,_,_,_,_,_,chart,_⟩ := h.stage_leg i t s j v u w it pack ij
    obtain_dep ⟨d,Y₀,W₀,lY₀,ic,src⟩ := chart l q lq
    have AY := (cone.elementary i f d Y₀ W₀ if' ic src.1).1.1.input_mem_of_pairMember AB
    obtain_dep ⟨n,nA⟩ := (onto A).mp ((rows.union A).mpr ⟨l,lω,Y₀,lY₀,AY⟩)
    obtain_dep ⟨p,pt⟩ := (I).total i n
    obtain_dep ⟨W,pW⟩ := (h.schedule p).mp ((h.product p).mpr ⟨i,iΩ,n,en.input_mem_of_pairMember nA,pt⟩)
    have pos := positive p W pW
    obtain_dep ⟨U,uJ,rest⟩ := exceptions ib
    obtain_dep ⟨V',vJ,both⟩ := ideal.1.2.2.2 B U bJ uJ
    apply pos.2 (ideal.1.2.2.1 V' W vJ _)
    intro b bW
    by_cases bU : M.mem b U
    · exact (both b).mpr (.inr bU)
    · obtain_dep ⟨k,ik,kb⟩ := rest b (pos.1 b bW) bU
      exact (both b).mpr (.inl ((read it pack ij if' AB sub ik kb).2 n p W nA pt pW bW nb))

/-- 背景非平稳理想是上述实际理想对齐的一个实例。 -/
theorem Cl_scheduled_endpoint_d.ns_trace_l {ω Ω z E P S F T Q G H As L a F' N J X R D C : M.Domain}
    (h : Cl_scheduled_endpoint_d CM ω Ω z E P S F T Q G H As L a F' N J X R D C)
    (hw : M.IsOmega ω) (hΩ : M.IsHartogsNumber I Ω ω) {NS : M.Domain} (ns : Ns_ideal_d Ω NS)
    {l Y V : M.Domain} (ly : Rd_entry_d l Y N) (lv : Rd_entry_d l V J) : Co_ns_trace0_d V Y NS := by
  obtain_dep ⟨e,id⟩ := ZF.exists_identityBijection Z I ω
  have wΩ := (hΩ.2 ω (hw.isOrdinal K)).mpr ⟨e,id.1⟩
  have reg := ZFC.hartogs_regular_l I CM hw ⟨ZF.omega_cardinal_l I Z hw,e,id.1⟩ hΩ
  exact h.ideal_trace_l CM hw hΩ (ns_is_ideal_l I Z hw wΩ reg ns)
    (ns_bounded_l K reg.isLimitOrdinal ns) (ns_normal_l I CM hw wΩ reg ns)
    (fun p W pW => (ns_pos_iff_stationary_l ns W).mpr (h.stationary p W pW)) ly lv

end YesMetaZFC.SetTheory.Pmax
