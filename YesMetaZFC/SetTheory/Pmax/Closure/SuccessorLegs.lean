import YesMetaZFC.SetTheory.LargeCardinal.Iteration.CompositionBounded
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.BranchTail
import YesMetaZFC.SetTheory.KP.Sigma1Graph

/-! # KP 内的全部祖先入腿 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}} (K : M.Models KP)
local_alias "I" => kp_pair_l K

private set_predicate Cl_last_leg0_d / cl_last_leg0_m (G k e R B t f) in M using (Extensional M) :=
  ⟪∃ g ∈ R, it_map0_sat_l(G,t,k,g) ∧ it_comp0_sat_l(B,g,e,f)⟫

/-- 旧整列的值域提供统一坐标界。KP 可一次收集从任意旧前段到新末端的实际复合图。 -/
theorem cl_last_legs_kp_l {α T G k e : M.Domain}
    (ord : It_order_d α T) (kf : M.IsSetFunction I G) (kd : M.IsDomainOf I T G)
    (toLast : ∀ t, M.mem t α → Rd_entry_d t k T) :
    ∃ D, M.IsSetFunction I D ∧ M.IsDomainOf I α D ∧
      ∀ t f, Rd_entry_d t f D ↔ ∃ g, It_map_d G t k g ∧ It_comp_d g e f := by
  obtain_dep ⟨R,range⟩ := rd_fun_exists_l K .range G G G
  obtain_dep ⟨U,un⟩ := KP.exists_union K R
  obtain_dep ⟨P,pairset⟩ := KP.exists_unionOfTwo K U e
  obtain_dep ⟨B,bound⟩ := it_pair_bound_l K P
  have be {x y} (xy : Rd_entry_d x y e) : M.mem x B ∧ M.mem y B := by
    obtain_dep ⟨p,tag,pe⟩ := xy
    exact bound ((pairset p).mpr (.inr pe)) tag
  let φ : Delta0BinarySchema 5 := {
    code := closedₛ cl_last_leg0_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 1) .newest
    delta0 := deltaₛ .existsMem _ (.conj (it_map0_delta_l ..) (it_comp0_delta_l ..)) }
  let ρ : Env M 5 := ⟨fun i => [G,k,e,R,B].get i,fun _ => k⟩
  let ψ := S1_binary.of_delta0 φ
  have parse t f : ψ.schema.denote ρ t f ↔ Cl_last_leg0_d G k e R B t f :=
    (S1_binary.of_delta0_sat_l φ ρ t f).trans (readₛ cl_last_leg0_sat_l K.1 ..)
  have rg {t g : M.Domain} (tg : It_map_d G t k g) : M.mem g R := by
    obtain_dep ⟨p,_,pg⟩ := tg
    exact (range g).mpr ⟨p,pg⟩
  -- 复合证书只约束图中实际读到的有序对，不要求每个旧值另附关系公理。
  have cv {t g x y : M.Domain} (tg : It_map_d G t k g) (xy : Rd_entry_d x y g) : M.mem x B ∧ M.mem y B := by
    obtain_dep ⟨p,tag,pg⟩ := xy
    exact bound ((pairset p).mpr (.inl ((un p).mpr ⟨g,rg tg,pg⟩))) tag
  have law t f : ψ.schema.denote ρ t f ↔ ∃ g, It_map_d G t k g ∧ It_comp_d g e f := by
    rw [parse]
    constructor
    · rintro ⟨g,_,old,c⟩
      have tg := it_map0_iff_l.mp old
      exact ⟨g,tg,(it_comp0_iff_l (cv tg) be).mp c⟩
    · rintro ⟨g,tg,c⟩
      exact ⟨g,rg tg,it_map0_iff_l.mpr tg,(it_comp0_iff_l (cv tg) be).mpr c⟩
  have total t (ht : M.mem t α) : ∃ f, ψ.schema.denote ρ t f := by
    obtain_dep ⟨p,tag,pt⟩ := toLast t ht
    obtain_dep ⟨g,pg⟩ := (kd p).mp pt
    have tg : It_map_d G t k g := ⟨p,tag,pg⟩
    obtain_dep ⟨f,c⟩ := it_comp_exists_kp_l K (cv tg) be
    exact ⟨f,(law t f).mpr ⟨g,tg,c⟩⟩
  have unique {t f h} (a : ∃ g, It_map_d G t k g ∧ It_comp_d g e f)
      (b : ∃ g, It_map_d G t k g ∧ It_comp_d g e h) : f = h := by
    obtain_dep ⟨g,⟨p,tag,pg⟩,gf⟩ := a
    obtain_dep ⟨g',⟨q,tag',qg⟩,gh⟩ := b
    have eq := kf.2 p g' g (kpair_unique_l M K.1 tag' tag ▸ qg) pg
    exact gf.unique_l K.1 (eq ▸ gh)
  obtain_dep ⟨D,read⟩ := KP.s1_graph_l K ψ ρ α total (fun t _ f h a b => unique ((law t f).mp a) ((law t h).mp b))
  have edge t f : Rd_entry_d t f D ↔ M.mem t α ∧ ψ.schema.denote ρ t f := by
    constructor
    · rintro ⟨p,tag,pD⟩
      obtain_dep ⟨s,hs,g,hg,tag'⟩ := (read p).mp pD
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M tag tag'
      exact ⟨hs,hg⟩
    · rintro ⟨ht,hf⟩
      obtain_dep ⟨p,tag⟩ := (I).total t f
      exact ⟨p,tag,(read p).mpr ⟨t,ht,f,hf,tag⟩⟩
  refine ⟨D,⟨fun p hp => ?_,fun t f h a b => unique ((law t f).mp ((edge t f).mp a).2)
    ((law t h).mp ((edge t h).mp b).2)⟩,fun t => ?_,fun t f => (edge t f).trans ?_⟩
  · obtain_dep ⟨t,_,f,_,tag⟩ := (read p).mp hp
    exact ⟨t,f,tag⟩
  · exact ⟨fun ht => (total t ht).imp fun f hf => (edge t f).mpr ⟨ht,hf⟩,fun ⟨f,tf⟩ => ((edge t f).mp tf).1⟩
  · refine ⟨fun h => (law t f).mp h.2,fun h => ⟨?_,(law t f).mpr h⟩⟩
    obtain_dep ⟨g,⟨p,tag,pg⟩,_⟩ := h
    exact (ord.bound t k ⟨p,tag,(kd p).mpr ⟨g,pg⟩⟩).1

/-- 每条复合入腿保持全部内部公式，并与旧图的每个三角形交换。 -/
theorem cl_last_fan_kp_l {ω α T Q G k c Y R d A S e : M.Domain}
    (diag : It_diagram_d I ω α T Q G) (toLast : ∀ t, M.mem t α → Rd_entry_d t k T)
    (kc : Rd_entry_d k c Q) (src : Smdl_d I c Y R) (dst : Smdl_d I d A S) (em : Smap_d I ω c d Y A e) :
    ∃ P, It_embedding_d I ω α Q G d A S P ∧
      ∀ t f, Rd_entry_d t f P ↔ ∃ g, It_map_d G t k g ∧ It_comp_d g e f := by
  obtain_dep ⟨P,pf,pd,read⟩ := cl_last_legs_kp_l K diag.order diag.map_function diag.map_domain toLast
  refine ⟨P,⟨dst,pf,pd,?_,?_⟩,read⟩
  · intro t f b X V tf tb sm
    obtain_dep ⟨g,tg,gf⟩ := (read t f).mp tf
    obtain_dep ⟨f₀,lift,law⟩ := smap_comp_kp_l K (diag.elementary t k g b X V c Y R tg tb kc sm src) em
    exact (It_comp_d.unique_l K.1 ⟨lift.1.1.1.1,law⟩ gf) ▸ lift
  · intro t s g f h tg tf sh x y z xy yz
    obtain_dep ⟨p,tp,pc⟩ := (read t f).mp tf
    obtain_dep ⟨q,sq,qc⟩ := (read s h).mp sh
    obtain_dep ⟨m,ym,mz⟩ := (qc.2 y z).mp yz
    exact (pc.2 x z).mpr ⟨m,diag.comp t s k g q p tg sq tp x y m xy ym,mz⟩

end YesMetaZFC.SetTheory.Pmax
