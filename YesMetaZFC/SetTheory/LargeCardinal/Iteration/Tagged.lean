import YesMetaZFC.SetTheory.LargeCardinal.Iteration.MapBounded
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Ultrapower
import YesMetaZFC.Model.SetTheory.DirectedSystem.Relative
import YesMetaZFC.SetTheory.KP.Transitive
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Branch
import YesMetaZFC.Tactic.Witness.Let

/-! # 树枝上各模型的带标号并

每个元素保留原模型指标与实际取值。统一界取模型列的传递包络，随后用
分离构造载体、指标图和分量关系；这里还没有引入任何极限或良基性条件。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}

structure It_tag_d (B Q A p R : M.Domain) : Prop where
  nodes : ∀ u, M.mem u A ↔ ∃ i x, M.mem i B ∧ KPair_d M u i x ∧ Ep_at_d Q i x
  projection : Fn0_d A B p
  index : ∀ u i x, KPair_d M u i x → (Rd_entry_d u i p ↔ M.mem u A)
  relations : ∀ u v, Rd_entry_d u v R ↔ M.mem u A ∧ M.mem v A ∧
    ∃ i x y, KPair_d M u i x ∧ KPair_d M v i y ∧ Ep_rel_d Q i x y

theoremₛ It_tag_d.at_l {B Q A p R u i x} (h : It_tag_d B Q A p R)
    (hu : M.mem u A) (hp : KPair_d M u i x) : Ep_at_d Q i x := by chaseₛ [h.nodes]

theoremₛ It_tag_d.label_l {B Q A p R u i} (h)
    (hui : Rd_entry_d u i p) : ∃ x, KPair_d M u i x ∧ Ep_at_d Q i x := by
  obtain_dep ⟨j, x, _, hp, hx⟩ := (h.nodes u).mp (h.projection.bound_l hui).1
  have huj := (h.index u j x hp).mpr (h.projection.bound_l hui).1
  have eq := h.projection.2.2 u (h.projection.bound_l hui).1 j (h.projection.bound_l huj).2
    i (h.projection.bound_l hui).2 huj hui
  exact ⟨x, eq ▸ hp, eq ▸ hx⟩

theoremₛ It_tag_d.relation_l {B Q A p R u v i x y} (h)
    (hu : KPair_d M u i x) (hv : KPair_d M v i y) :
    Rd_entry_d u v R ↔ M.mem u A ∧ M.mem v A ∧ Ep_rel_d Q i x y := by
  refine (h.relations u v).trans ⟨fun ⟨huA, hvA, j, a, b, hu', hv', hr⟩ => ?_,
    fun ⟨huA, hvA, hr⟩ => ⟨huA, hvA, i, x, y, hu, hv, hr⟩⟩
  chaseₛ

theoremₛ it_model_family_l (K : M.Models KP) {α Q}
    (hf : M.IsSetFunction (kp_pair_l K) Q) (dom : M.IsDomainOf (kp_pair_l K) α Q) : ∃ D, Fn0_d α D Q := by
  obtain_dep ⟨D, hd⟩ := rd_fun_exists_l K .range Q Q Q
  exact ⟨D, fn0_of_function_l K ⟨hf, dom, fun i hi => by
    obtain_dep ⟨c, hc⟩ := (dom i).mp hi
    exact ⟨c, (hd c).mpr ⟨i, hc⟩, hc⟩⟩⟩

theoremₛ It_diagram_d.family_kp_l (K) {ω α T Q G}
    (h : It_diagram_d (kp_pair_l K) ω α T Q G) : ∃ D, Fn0_d α D Q :=
  it_model_family_l K h.model_function h.model_domain

theoremₛ It_diagram_d.family_l (Z : M.Models ZF) {ω α T Q G}
    (h : It_diagram_d (kp_pair_l (ZF.modelsKP Z)) ω α T Q G) : ∃ D, Fn0_d α D Q :=
  h.family_kp_l (ZF.modelsKP Z)

set_predicate It_arrow_d / it_arrow_m (G i j x y) in M :=
  ⟪∃ f, It_map_d(G, i, j, f) ∧ jf_entry(x, y, f)⟫

structure It_rows_d (B Q G A p H R : M.Domain) : Prop where
  tags : It_tag_d B Q A p R
  bound : ∀ u v, Rd_entry_d u v H → M.mem u A ∧ M.mem v A
  arrows : ∀ u v i j x y, KPair_d M u i x → KPair_d M v j y →
    (Rd_entry_d u v H ↔ M.mem u A ∧ M.mem v A ∧ It_arrow_d G i j x y)

theoremₛ it_pair_pool_l (K : M.Models KP) (Q : M.Domain) :
    ∃ U, ∀ ⦃s x y⦄, M.mem s Q → KPair_d M s x y → M.mem x U ∧ M.mem y U := by
  obtain_dep ⟨B,b⟩ := KP.exists_union K Q
  obtain_dep ⟨U,u⟩ := KP.exists_union K B
  refine ⟨U,?_⟩
  intro s x y sq tag
  have point z (hz : z = x ∨ z = y) : M.mem z U := by
    obtain_dep ⟨w,ws,zw⟩ := (kpair_union_l M tag z).mpr hz
    exact (u z).mpr ⟨w,(b w).mpr ⟨s,sq,ws⟩,zw⟩
  exact ⟨point x (.inl rfl),point y (.inr rfl)⟩

section
variable (hE : Extensional M)

private set_predicate It_tag_proj_d / it_tag_proj_m (H u i) in M using hE :=
  ⟪∃ x ∈ H, kpair0_sat_l(u, i, x)⟫

private set_predicate It_tag_rel_d / it_tag_rel_m (U V B H Q u v) in M using hE :=
  ⟪∃ i ∈ B, ∃ x ∈ H, ∃ y ∈ H, kpair0_sat_l(u,i,x) ∧ kpair0_sat_l(v,i,y) ∧
    ∃ c ∈ U, ∃ X ∈ V, ∃ R ∈ V, rd_entry0_sat_l(i,c,Q) ∧ kpair0_sat_l(c,X,R) ∧ rd_entry0_sat_l(x,y,R)⟫

private set_predicate It_sys_arrow_d / it_sys_arrow_m (U V G u v) in M using hE :=
  ⟪∃ i ∈ U, ∃ j ∈ U, ∃ x ∈ U, ∃ y ∈ U, kpair0_sat_l(u,i,x) ∧ kpair0_sat_l(v,j,y) ∧
    ∃ f ∈ V, it_map0_sat_l(G,i,j,f) ∧ rd_entry0_sat_l(x,y,f)⟫

end

private theoremₛ it_tag_proj_delta_l {d} (H u i : Term d) :
    (it_tag_proj_m H u i).IsDelta0 :=
  .existsMem _ (kpair0_delta_l ..)

private theoremₛ it_tag_rel_delta_l {d} (U V B H Q u v : Term d) :
    (it_tag_rel_m U V B H Q u v).IsDelta0 :=
  .existsMem _ (.existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..) (.conj (kpair0_delta_l ..)
    (.existsMem _ (.existsMem _ (.existsMem _ (.conj (rd_entry0_delta_l ..)
      (.conj (kpair0_delta_l ..) (rd_entry0_delta_l ..))))))))))

private theoremₛ it_sys_arrow_delta_l {d} (U V G u v : Term d) :
    (it_sys_arrow_m U V G u v).IsDelta0 :=
  .existsMem _ (.existsMem _ (.existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..)
    (.conj (kpair0_delta_l ..) (.existsMem _ (.conj (it_map0_delta_l ..) (rd_entry0_delta_l ..))))))))

theoremₛ it_tags_l (K : M.Models KP) (B Q : M.Domain) : ∃ A p R, It_tag_d B Q A p R := by
  obtain_dep ⟨U,pool⟩ := it_pair_pool_l K Q
  obtain_dep ⟨V,models⟩ := it_pair_pool_l K U
  obtain_dep ⟨H,un⟩ := KP.exists_union K V
  have code {i c X S} (ic : Rd_entry_d i c Q) (tag : KPair_d M c X S) :
      M.mem c U ∧ M.mem X V ∧ M.mem S V := by
    obtain_dep ⟨_,key,inQ⟩ := ic
    have cu := (pool inQ key).2
    exact ⟨cu,models cu tag⟩
  have bound i x (hx : Ep_at_d Q i x) : M.mem x H := by
    obtain_dep ⟨c,X,S,ic,tag,hx⟩ := hx
    exact (un x).mpr ⟨X,(code ic tag).2.1,hx⟩
  obtainₛ D,hd := ⟪B ×ₖ H⟫
  obtainₛ A,ha := ⟪u ∈ D | ∃ i ∈ B, ∃ x ∈ H, kpair0_sat_l(u,i,x) ∧
    ∃ c ∈ U, ∃ X ∈ V, ∃ S ∈ V, rd_entry0_sat_l(i,c,Q) ∧ kpair0_sat_l(c,X,S) ∧ x ∈ X⟫ via₀ K
  have nodes u : M.mem u A ↔ ∃ i x, M.mem i B ∧ KPair_d M u i x ∧ Ep_at_d Q i x := by
    refine (ha u).trans ⟨?_,?_⟩
    · balance via []
    · rintro ⟨i,x,ib,tag,c,X,S,ic,key,hx⟩
      obtain ⟨cu,xv,sv⟩ := code ic key
      have xh := (un x).mpr ⟨X,xv,hx⟩
      exact ⟨(hd u).mpr ⟨i,ib,x,xh,tag⟩,i,ib,x,xh,tag,c,cu,X,xv,S,sv,ic,key,hx⟩
  let φ₀ : Delta0BinarySchema 1 := {
    code := closedₛ it_tag_proj_m (.bound 2) (.bound 1) .newest
    delta0 := deltaₛ it_tag_proj_delta_l .. }
  let ψ := S1_binary.of_delta0 φ₀
  let η : Env M 1 := ⟨fun _ => H, fun _ => Q⟩
  have psat u i : ψ.schema.denote η u i ↔ It_tag_proj_d H u i :=
    (S1_binary.of_delta0_sat_l φ₀ η u i).trans (readₛ it_tag_proj_sat_l K.1 ((η.push u).push i) ..)
  obtain_dep ⟨p,hp,ps⟩ := s1_function_l K ψ η A B
    (fun u hu => by obtain_dep ⟨i,x,_,tag,hx⟩ := (nodes u).mp hu; exact ⟨i,(psat u i).mpr ⟨x,bound i x hx,tag⟩⟩)
    (fun u _ i j hi hj => by
      obtain_dep ⟨x, _, hx⟩ := (psat u i).mp hi
      obtain_dep ⟨y, _, hy⟩ := (psat u j).mp hj
      exact (kpair_injective_l M hx hy).1)
    (fun u hu i hi => by
      obtain_dep ⟨j, x, hj, hp, _⟩ := (nodes u).mp hu
      obtain_dep ⟨y, _, hp'⟩ := (psat u i).mp hi
      exact (kpair_injective_l M hp hp').1 ▸ hj)
  let χ : Delta0BinarySchema 5 := {
    code := closedₛ it_tag_rel_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 1) .newest
    delta0 := deltaₛ it_tag_rel_delta_l .. }
  let ρ : Env M 5 := ⟨fun i => [U,V,B,H,Q].get i,fun _ => Q⟩
  have sat u v : χ.denote ρ u v ↔ It_tag_rel_d U V B H Q u v := readₛ it_tag_rel_sat_l K.1 ..
  obtain_dep ⟨R,rs⟩ := rw_rel_exists_l K χ ρ A
  refine ⟨A,p,R,nodes,hp,fun u i x hc => ⟨fun e => (hp.bound_l e).1,?_⟩,?_⟩
  · intro hu
    obtain_dep ⟨j,y,_,tag,hy⟩ := (nodes u).mp hu
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M hc tag
    exact (ps u i).mpr ⟨hu,(psat u i).mpr ⟨x,bound i x hy,hc⟩⟩
  · intro u v
    refine (rs.entry_l K).trans (and_congr_right fun hu => and_congr_right fun hv => (sat u v).trans ⟨?_,?_⟩)
    · rintro ⟨i,_,x,_,y,_,ux,vy,c,_,X,_,S,_,ic,key,xy⟩
      exact ⟨i,x,y,ux,vy,c,X,S,ic,key,xy⟩
    · rintro ⟨i,x,y,ux,vy,c,X,S,ic,key,xy⟩
      obtain ⟨cu,xv,sv⟩ := code ic key
      obtain_dep ⟨a,b,ib,tag,hx⟩ := (nodes u).mp hu
      obtain_dep ⟨a',b',_,tag',hy⟩ := (nodes v).mp hv
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M ux tag
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M vy tag'
      exact ⟨i,ib,x,bound _ _ hx,y,bound _ _ hy,ux,vy,c,cu,X,xv,S,sv,ic,key,xy⟩

theoremₛ it_rows_l (K : M.Models KP) (B Q G : M.Domain) :
    ∃ A p H R, It_rows_d B Q G A p H R := by
  obtain_dep ⟨A,p,R,tags⟩ := it_tags_l K B Q
  obtain_dep ⟨U,names⟩ := it_pair_pool_l K A
  obtain_dep ⟨V,arrows⟩ := it_pair_pool_l K G
  let φ : Delta0BinarySchema 3 := {
    code := closedₛ it_sys_arrow_m (.bound 2) (.bound 3) (.bound 4) (.bound 1) .newest
    delta0 := deltaₛ it_sys_arrow_delta_l .. }
  let ρ : Env M 3 := ⟨fun i => [U,V,G].get i,fun _ => G⟩
  have sat u v : φ.denote ρ u v ↔ It_sys_arrow_d U V G u v := readₛ it_sys_arrow_sat_l K.1 ..
  obtain_dep ⟨H,hs⟩ := rw_rel_exists_l K φ ρ A
  refine ⟨A,p,H,R,tags,?_,?_⟩
  · intro u v uv
    balance via [(hs.entry_l K).mp uv]
  intro u v i j x y ux vy
  refine (hs.entry_l K).trans (and_congr_right fun hu => and_congr_right fun hv => (sat u v).trans ⟨?_,?_⟩)
  · rintro ⟨i',_,j',_,x',_,y',_,key,tag,f,_,ij,xy⟩
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M ux key
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M vy tag
    exact ⟨f,it_map0_iff_l.mp ij,xy⟩
  · rintro ⟨f,⟨r,tag,t,edge,tg⟩,xy⟩
    obtain ⟨iu,xu⟩ := names hu ux
    obtain ⟨ju,yu⟩ := names hv vy
    exact ⟨i,iu,j,ju,x,xu,y,yu,ux,vy,f,(arrows tg edge).2,it_map0_iff_l.mpr ⟨r,tag,t,edge,tg⟩,xy⟩

end YesMetaZFC.SetTheory.LargeCardinal
