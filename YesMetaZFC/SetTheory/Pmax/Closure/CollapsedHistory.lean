import YesMetaZFC.SetTheory.Pmax.Closure.CollapsedRows

/-! # 同一共同坍塌上的真实普通迭代档案 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal FilterZF
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- 所有末腿与末模型的同构复合。替代一次收集整张精确的新腿表。 -/
theorem cl_cone_iso_l {ω β T N G d C S F c A R e : M.Domain}
    (diag : It_diagram_d I ω β T N G) (cone : It_cone_d I ω β N G d C S F)
    (target : Smdl_d I c A R) (iso : Smap_d I ω d c C A e) (onto : M.IsSetSurjectiveOnto I e C A) :
    ∃ F', It_cone_d I ω β N G c A R F' ∧ ∀ i g, Rd_entry_d i g F' ↔
      ∃ f, Rd_entry_d i f F ∧ It_comp_d f e g := by
  let φ : BinarySchema 2 := {code := closedₛ .existsE (.conj (rd_entry0_m (.bound 2) .newest (.bound 3))
    (it_comp_m .newest (.bound 4) (.bound 1)))}
  let ρ : Env M 2 := ⟨Fin.cases F (fun _ => e),fun _ => e⟩
  have sat i g : φ.denote ρ i g ↔ ∃ f, Rd_entry_d i f F ∧ It_comp_d f e g := by
    simp only [φ,schema_eval,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
      rd_entry0_sat_l Z.1,it_comp_sat_l Z.1]
    rfl
  have comp {i f d X S} (hf : Rd_entry_d i f F) (id : Rd_entry_d i d N) (src : Smdl_d I d X S) :
      ∃ g, It_comp_d f e g ∧ Smap_d I ω d c X A g := by
    have first := cone.elementary i f d X S hf id src
    obtain_dep ⟨g,sm,read⟩ := smap_comp_l I Z first iso
    refine ⟨g,⟨sm.1.1.1.1,fun x y => (read x y).trans
      ⟨And.right,fun ⟨u,xu,uy⟩ => ⟨first.1.1.input_mem_of_pairMember xu,u,xu,uy⟩⟩⟩,sm⟩
  have total i (hi : M.mem i β) : ∃ g, φ.denote ρ i g := by
    obtain_dep ⟨f,hf⟩ := (cone.domain i).mp hi
    obtain_dep ⟨d,X,S,id,src⟩ := diag.model_l Z hi
    obtain_dep ⟨g,fg,_⟩ := comp hf id src
    exact ⟨g,(sat i g).mpr ⟨f,hf,fg⟩⟩
  have unique i g h (hg : φ.denote ρ i g) (hh : φ.denote ρ i h) : g = h := by
    obtain_dep ⟨f,hf,fc⟩ := (sat i g).mp hg
    obtain_dep ⟨p,hp,pc⟩ := (sat i h).mp hh
    have eq := cone.function.2 i f p hf hp
    exact fc.unique_l Z.1 (eq.symm ▸ pc)
  obtain_dep ⟨U,rng⟩ := ZF.exists_functionalImage Z φ ρ β total unique
  obtain_dep ⟨F',ff,tab⟩ := ZF.exists_setFunctionFromTo_of_denote Z I φ ρ (target := U)
    total (fun i _ => unique i) (fun i g hi hg => (rng g).mpr ⟨i,hi,hg⟩)
  have read i g : Rd_entry_d i g F' ↔ ∃ f, Rd_entry_d i f F ∧ It_comp_d f e g :=
    (tab i g).trans ((and_congr_right fun _ => sat i g).trans ⟨And.right,fun h => by
      obtain_dep ⟨f,hf,h⟩ := h
      exact ⟨(cone.domain i).mpr ⟨f,hf⟩,f,hf,h⟩⟩)
  refine ⟨F',⟨⟨target,ff.1,ff.2.1,?_,?_⟩,?_⟩,read⟩
  · intro i g d X S ig id src
    obtain_dep ⟨f,hf,hg⟩ := (read i g).mp ig
    obtain_dep ⟨g',fg,sm⟩ := comp hf id src
    exact fg.unique_l Z.1 hg ▸ sm
  · intro i j t g h ij ig jh x y z xy yz
    obtain_dep ⟨u,iu,ug⟩ := (read i g).mp ig
    obtain_dep ⟨v,jv,vh⟩ := (read j h).mp jh
    obtain_dep ⟨w,yw,wz⟩ := (vh.2 y z).mp yz
    exact (ug.2 x z).mpr ⟨w,cone.commute i j t u v ij iu jv x y w xy yw,wz⟩
  · intro y ya
    obtain_dep ⟨v,vc,vy⟩ := onto y ya
    obtain_dep ⟨i,f,x,hf,xv⟩ := cone.cover v vc
    obtain_dep ⟨g,ig⟩ := (ff.2.1 i).mp ((cone.domain i).mpr ⟨f,hf⟩)
    obtain_dep ⟨f',hf',fg⟩ := (read i g).mp ig
    have eq := cone.function.2 i f f' hf hf'
    exact ⟨i,g,x,ig,(fg.2 x y).mpr ⟨v,eq ▸ xv,vy⟩⟩

/-- 同一份传递坍塌同时运输极限锥的全部入腿。 -/
theorem cl_cone_collapse_l {ω β T N G d C S F A e : M.Domain}
    (hw : M.IsOmega ω) (diag : It_diagram_d I ω β T N G) (cone : It_cone_d I ω β N G d C S F)
    (iso : Wc_iso_d C S A e) :
    ∃ a V F', Smem_d I a A V ∧ It_cone_d I ω β N G a A V F' ∧
      ∀ i g, Rd_entry_d i g F' ↔ ∃ f, Rd_entry_d i f F ∧ It_comp_d f e g := by
  have ne : ∃ a, M.mem a A := by
    obtain_dep ⟨x,hx⟩ := cone.model.2.1
    obtain_dep ⟨y,ya,_⟩ := iso.function.2.1 x hx
    exact ⟨y,ya⟩
  obtain_dep ⟨a,V,model,mem⟩ := smdl_membership_l I Z ne
  have bij := iso.bijection_l K
  have map := smap_of_iso_l I Z hw cone.model model bij (by
    intro x y u v xu yv
    obtain_dep ⟨xc,ua⟩ := iso.function.bound_l xu
    obtain_dep ⟨yc,va⟩ := iso.function.bound_l yv
    exact (iso.member x xc y yc u ua v va xu yv).trans
      ⟨fun h => (mem u v).mpr ⟨ua,va,h⟩,fun h => ((mem u v).mp h).2.2⟩)
  obtain_dep ⟨F',next,fr⟩ := cl_cone_iso_l Z diag cone model map bij.2
  exact_pack ⟨a,V,F',⟨model,mem⟩,next,fr⟩

/-- 沿指定的同一份行坍塌运输全部末腿，再把传递末行添回原前段。 -/
theorem cl_history_collapse_terminal_l {ω β T N G H z c κ J d C S F R A e : M.Domain}
    (hw : M.IsOmega ω) (lim : M.IsLimitOrdinal β)
    (hist : Co_trans_history_d Z ω z c κ J β T N G H) (cone : It_cone_d I ω β N G d C S F)
    (cut : Res0_d S R C C) (iso : Wc_iso_d C R A e) :
    ∃ α T' N' G' a V F', M.SuccessorOf α β ∧ Co_trans_history_d Z ω z c κ J α T' N' G' H ∧
      Rd_entry_d β a N' ∧ Smem_d I a A V ∧ It_cone_d I ω β N G a A V F' ∧
      (∀ i, M.mem i β → Co_history_stage_same_d i N N' G G' H H) ∧
      ∀ i g, M.mem i β → (It_map_d G' i β g ↔ ∃ f, Rd_entry_d i f F ∧ It_comp_d f e g) := by
  have iso' : Wc_iso_d C S A e := ⟨iso.transitive,iso.function,iso.onto,iso.injective,
    fun x xc y yc u ua v va xu yv => (cl_restrict_entry_l cut).trans
      ((and_iff_right xc).trans ((and_iff_right yc).trans (iso.member x xc y yc u ua v va xu yv)))⟩
  obtain_dep ⟨a,V,F',model,next,fr⟩ := cl_cone_collapse_l Z hw hist.diagram cone iso'
  obtain_dep ⟨α,T',N',G',succ,diag,linear,steps,limits,models,arrows,tip,last⟩ :=
    co_history_add_limit_l Z hw lim hist.diagram hist.linear hist.steps hist.limits next
  have new : Co_trans_history_d Z ω z c κ J α T' N' G' H := by
    refine_pack ⟨diag,linear,(models z c).mpr (.inl hist.first),?_,steps,limits,?_⟩
    · intro i hi
      rcases (succ i).mp hi with old | eq
      · obtain_dep ⟨d,X,S,id,tr,sm⟩ := hist.rows i old
        exact_pack ⟨d,X,S,(models i d).mpr (.inl id),tr,sm⟩
      · have eq := Z.1.eq_of_same_members i β eq
        exact_pack ⟨a,A,V,eq.symm ▸ last,iso.transitive,model⟩
    · intro i u iu
      obtain_dep ⟨hi,k,sk⟩ := hist.filter_index i u iu
      exact ⟨(succ i).mpr (.inl hi),k,sk⟩
  refine_pack ⟨α,T',N',G',a,V,F',succ,new,last,model,next,?_,fun i g hi =>
    (tip i g hi).trans (fr i g)⟩
  intro i hi
  refine ⟨fun d => ⟨fun h => (models i d).mpr (.inl h),fun h => ?_⟩,
    fun j _ f => (arrows j i f hi).symm,fun _ => Iff.rfl⟩
  exact ((models i d).mp h).resolve_right (fun h => KP.mem_irrefl_d K β (h.1 ▸ hi))

variable (CM : M.Models ZFC)
local_alias "Z₀" => ZFC.models_zf_l CM
local_alias "I₀" => kp_pair_l (ZF.modelsKP Z₀)

/-- 原条件的实际普通历史到达共同坍塌中的后继行。末腿逐点保留原末档案并沿共同坍塌取值。 -/
theorem Cl_limit_row_table_d.successor_transitive_l
    {ω Ω z δ a E F N J X U R G c P C T D k b B β r i j Y W L V Y' W' C₀ e₀ : M.Domain}
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (zero : ∀ x, ¬ M.mem x z)
    (ef : M.IsSetFunction I₀ E) (h : Cl_limit_row_table_d CM ω Ω z δ a E F N J X)
    (u : Sf_ultra_d X δ U) (sub : M.MemberSubset U X) (norm : Cl_normal_d X δ U)
    (avoid : ∀ A, M.mem A V → ¬ M.mem A U)
    (rel : Rd_fun_d .mem X X X R) (pool : ∀ f, M.mem f G ↔ M.mem f X ∧ Fn0_d δ X f)
    (model : Rp_model_d I₀ δ X U R c G P C T) (raw : Cl_raw_row_table_d CM ω δ N C T P G D k b B)
    (old : Wc_iso_d B T β r) (collapse : Wc_iso_d C T C₀ e₀)
    (ij : M.mem i j) (iy : Rd_entry_d i Y N) (il : Rd_entry_d i L J)
    (jw : Rd_entry_d j W N) (jv : Rd_entry_d j V J) (iy' : Rd_entry_d i Y' D) (jw' : Rd_entry_d j W' D) :
    let ne : ∃ x, M.mem x W' := ⟨b,(raw.critical j W' jw').2.1⟩
    let S := smdl_structure_l I₀ (R := T) ne
    ∃ p, ∃ root : Co_pmax_condition_d Z₀ ω Ω z p,
      Rd_entry_d i p E ∧ ∃ w : Fin 19 → S.Domain,
        ∃ A d S₀ σ e α T' N' G' H N₀ F₀, Wc_iso_d Y' T A σ ∧
          (∀ x y, Rd_entry_d x y σ ↔ M.mem x Y' ∧ Rd_entry_d x y e₀) ∧
          M.SuccessorOf α β ∧ Co_trans_history_d Z₀ ω z root.c root.k.val root.J.val α T' N' G' H ∧
          Rd_entry_d β d N' ∧ Smem_d I₀ d A S₀ ∧ Cl_terminal_table_d Z₀ ne w e β N₀ Y' F₀ ∧
          ∀ i g, M.mem i β → (It_map_d G' i β g ↔ ∃ f, Rd_entry_d i f F₀ ∧ It_comp_d f σ g) := by
  obtain_dep ⟨p,root,ip,w,e,T₀,N₀,G₀,H,d',R',F₀,lim,hist,_,cut,cone,table⟩ :=
    h.successor_history_l CM wf hw zero ef u sub norm avoid rel pool model raw old ij iy il jw jv iy' jw'
  obtain_dep ⟨_,_,A,σ,_,_,_,iso,read⟩ := raw.collapsed_row_l hw h collapse iy iy'
  obtain_dep ⟨α,T',N',G',d,S₀,_,succ,next,last,dst,_,_,tip⟩ :=
    cl_history_collapse_terminal_l Z₀ hw lim hist cone cut iso
  exact_pack ⟨p,root,ip,w,A,d,S₀,σ,e,α,T',N',G',H,N₀,F₀,iso,read,succ,next,last,dst,table,tip⟩

end YesMetaZFC.SetTheory.Pmax
