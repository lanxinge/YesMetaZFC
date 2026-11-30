import YesMetaZFC.SetTheory.Pmax.Iteration.OrdinalTail
import YesMetaZFC.SetTheory.Pmax.Iteration.RelationHistoryInput

/-! # 原线性迭代史的实际尾段图 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local notation "kp" => ZF.modelsKP Z
local notation "I" => kp_pair_l (ZF.modelsKP Z)

private theorem il_tail_value_l {A B F u i j : M.Domain} (fn : Fn0_d A B F)
    (ui : Rd_entry_d u i F) (uj : Rd_entry_d u j F) : i = j :=
  fn.2.2 u (fn.bound_l ui).1 i (fn.bound_l ui).2 j (fn.bound_l uj).2 ui uj

private set_predicate Il_tail_pull_d / il_tail_pull_m (F H u x) in M :=
  ⟪∃ i, rd_entry0_sat_l(u,i,F) ∧ rd_entry0_sat_l(i,x,H)⟫

/-- 同一编号图可拉回任意实际偏函数。原表没有值的行仍没有值。 -/
theorem il_tail_pull_l {A B F H : M.Domain} (fn : Fn0_d A B F) (hH : M.IsSetFunction I H) :
    ∃ G, M.IsSetFunction I G ∧ ∀ u x, Rd_entry_d u x G ↔
      ∃ i, Rd_entry_d u i F ∧ Rd_entry_d i x H := by
  obtain ⟨R,hR⟩ := rd_fun_exists_l kp .range H H H
  let ρ : Env M 3 := ⟨fun i => [F,H,R].get i,fun _ => R⟩
  let δ : UnarySchema 3 := {
    code := closedₛ Formula.existsMem (.bound 3) (il_tail_pull_m (.bound 2) (.bound 3) (.bound 1) .newest) }
  let φ : BinarySchema 3 := {code := closedₛ il_tail_pull_m (.bound 2) (.bound 3) (.bound 1) .newest}
  have pull u x : φ.denote ρ u x ↔ Il_tail_pull_d F H u x :=
    readₛ il_tail_pull_sat_l Z.1 ((ρ.push u).push x) (.bound 2) (.bound 3) (.bound 1) .newest
  have atD u : δ.denote ρ u ↔ ∃ x, M.mem x R ∧ Il_tail_pull_d F H u x := by
    simp only [δ,schema_eval,Formula.satisfies_existsMem_iff,il_tail_pull_sat_l Z.1]
    rfl
  obtain ⟨D,hD⟩ := ZF.separation_exists_d Z δ ρ A
  have range u x (h : Il_tail_pull_d F H u x) : M.mem x R :=
    (hR x).mpr (h.elim fun i h => ⟨i,h.2⟩)
  obtain ⟨G,hG,rows⟩ := ZF.exists_setFunctionFromTo_of_denote Z I φ ρ (source := D) (target := R)
    (fun u hu => ((atD u).mp ((hD u).mp hu).2).imp (fun x hx => (pull u x).mpr hx.2))
    (fun u _ x y hx hy => by
      obtain ⟨i,ui,ix⟩ := (pull u x).mp hx
      obtain ⟨j,uj,jy⟩ := (pull u y).mp hy
      exact hH.2 i x y ix ((il_tail_value_l fn ui uj).symm ▸ jy))
    (fun u x _ hx => range u x ((pull u x).mp hx))
  refine ⟨G,hG.1,fun u x => (rows u x).trans ?_⟩
  exact (and_congr_right fun _ => pull u x).trans ⟨And.right,fun h => ⟨(hD u).mpr
    ⟨h.elim (fun i h => (fn.bound_l h.1).1),(atD u).mpr ⟨x,range u x h,h⟩⟩,h⟩⟩

private set_predicate Il_tail_edge_d / il_tail_edge_m (F p q) in M :=
  ⟪∃ u v i j, kpair0_sat_l(p,u,v) ∧ rd_entry0_sat_l(u,i,F) ∧ rd_entry0_sat_l(v,j,F) ∧ kpair0_sat_l(q,i,j)⟫

include Z in
private theorem il_tail_edges_l {α T k z β F U : M.Domain}
    (tail : Il_tail_index_d α k z β F) (old : It_order_d α T)
    (linear : ∀ i j, M.mem j α → M.mem i j → Rd_entry_d i j T)
    (newOrder : It_order_d β U)
    (new : ∀ u v, Rd_entry_d u v U ↔ M.mem u β ∧ M.mem v β ∧ (u = v ∨ M.mem u v)) :
    ∃ E, Fn0_d U T E ∧
      ∀ p q, Rd_entry_d p q E ↔ M.mem p U ∧ Il_tail_edge_d F p q := by
  let ρ : Env M 1 := ⟨fun _ => F,fun _ => F⟩
  let φ : BinarySchema 1 := {code := closedₛ il_tail_edge_m (.bound 2) (.bound 1) .newest}
  have sat p q : φ.denote ρ p q ↔ Il_tail_edge_d F p q :=
    readₛ il_tail_edge_sat_l Z.1 ((ρ.push p).push q) (.bound 2) (.bound 1) .newest
  obtain ⟨E,fn,read⟩ := ZF.exists_setFunctionFromTo_of_denote Z I φ ρ (source := U) (target := T)
    (fun p hp => by
      obtain ⟨u,v,c⟩ := newOrder.relation p hp
      obtain ⟨hu,hv,_⟩ := (new u v).mp ⟨p,c,hp⟩
      obtain ⟨i,_,ui⟩ := tail.graph.2.1 u hu
      obtain ⟨j,_,vj⟩ := tail.graph.2.1 v hv
      obtain ⟨q,d⟩ := (I).total i j
      exact ⟨q,(sat p q).mpr ⟨u,v,i,j,c,ui,vj,d⟩⟩)
    (fun p _ q r hq hr => by
      obtain ⟨u,v,i,j,c,ui,vj,d⟩ := (sat p q).mp hq
      obtain ⟨u',v',i',j',c',ui',vj',d'⟩ := (sat p r).mp hr
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M c c'
      have hi := il_tail_value_l tail.graph ui ui'
      have hj := il_tail_value_l tail.graph vj vj'
      exact kpair_unique_l M Z.1 d (hi.symm ▸ hj.symm ▸ d'))
    (fun p q hp h => by
      obtain ⟨u,v,i,j,c,ui,vj,d⟩ := (sat p q).mp h
      have ij : Rd_entry_d i j T := by
        rcases ((new u v).mp ⟨p,c,hp⟩).2.2 with e | uv
        · have eq := il_tail_value_l tail.graph ui (e.symm ▸ vj)
          exact eq ▸ old.refl i (tail.graph.bound_l ui).2
        · exact linear i j (tail.graph.bound_l vj).2 ((tail.order u v i j ui vj).mp uv)
      obtain ⟨r,cr,hr⟩ := ij
      exact kpair_unique_l M Z.1 cr d ▸ hr)
  exact ⟨E,fn0_of_function_l kp fn,fun p q => (read p q).trans (and_congr_right fun _ => sat p q)⟩

/-- 模型列与箭头列按同一尾段编号分别拉回，沿新编号读到的仍是原集合。 -/
theorem il_tail_diagram_l {ω α T Q G k z β F : M.Domain}
    (diag : It_diagram_d I ω α T Q G)
    (linear : ∀ i j, M.mem j α → M.mem i j → Rd_entry_d i j T)
    (tail : Il_tail_index_d α k z β F) :
    ∃ U Q' G', It_diagram_d I ω β U Q' G' ∧
      (∀ u v, M.mem v β → M.mem u v → Rd_entry_d u v U) ∧
      (∀ u i c, Rd_entry_d u i F → (Rd_entry_d u c Q' ↔ Rd_entry_d i c Q)) ∧
      ∀ u v i j f, Rd_entry_d u i F → Rd_entry_d v j F → (It_map_d G' u v f ↔ It_map_d G i j f) := by
  obtain ⟨U,order,line,_⟩ := it_linear_order_l kp tail.ordinal
  obtain ⟨Q',qf,qread⟩ := il_tail_pull_l Z tail.graph diag.model_function
  obtain ⟨E,ef,eread⟩ := il_tail_edges_l Z tail diag.order linear order line
  obtain ⟨G',gf,gread⟩ := il_tail_pull_l Z ef diag.map_function
  have qAt u i c (ui : Rd_entry_d u i F) : Rd_entry_d u c Q' ↔ Rd_entry_d i c Q :=
    (qread u c).trans ⟨fun ⟨j,uj,jc⟩ => (il_tail_value_l tail.graph uj ui) ▸ jc,fun h => ⟨i,ui,h⟩⟩
  have arrows u v f : It_map_d G' u v f ↔ ∃ i j, Rd_entry_d u i F ∧ Rd_entry_d v j F ∧ It_map_d G i j f := by
    constructor
    · rintro ⟨p,c,pf⟩
      obtain ⟨q,pq,qf⟩ := (gread p f).mp pf
      obtain ⟨_,a,b,i,j,h,ai,bj,d⟩ := (eread p q).mp pq
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M c h
      exact ⟨i,j,ai,bj,q,d,qf⟩
    · rintro ⟨i,j,ui,vj,q,d,qf⟩
      obtain ⟨p,c⟩ := (I).total u v
      have hu := (tail.graph.bound_l ui).1
      have hv := (tail.graph.bound_l vj).1
      have le : u = v ∨ M.mem u v := by
        rcases diag.order.forward i j (diag.map_bound_l Z ⟨q,d,qf⟩) with e | h
        · exact .inl (tail.injective u v i ui (e.symm ▸ vj))
        · exact .inr ((tail.order u v i j ui vj).mpr h)
      obtain ⟨r,cr,rU⟩ := (line u v).mpr ⟨hu,hv,le⟩
      have pU : M.mem p U := kpair_unique_l M Z.1 cr c ▸ rU
      exact ⟨p,c,(gread p f).mpr ⟨q,(eread p q).mpr ⟨pU,u,v,i,j,c,ui,vj,d⟩,qf⟩⟩
  have gAt u v i j f (ui : Rd_entry_d u i F) (vj : Rd_entry_d v j F) :
      It_map_d G' u v f ↔ It_map_d G i j f :=
    (arrows u v f).trans ⟨fun ⟨a,b,ua,vb,ab⟩ =>
      (il_tail_value_l tail.graph ua ui) ▸ (il_tail_value_l tail.graph vb vj) ▸ ab,
      fun h => ⟨i,j,ui,vj,h⟩⟩
  refine ⟨U,Q',G',⟨order,qf,?_,?_,gf,?_,?_,?_,?_⟩,
    fun u v hv uv => (line u v).mpr ⟨tail.ordinal.transitive v hv u uv,hv,.inr uv⟩,qAt,gAt⟩
  · intro u
    refine ⟨fun hu => ?_,fun ⟨c,uc⟩ => ?_⟩
    · obtain ⟨i,iα,ui⟩ := tail.graph.2.1 u hu
      exact ((diag.model_domain i).mp iα).imp fun c h => (qAt u i c ui).mpr h
    · obtain ⟨_,ui,_⟩ := (qread u c).mp uc
      exact (tail.graph.bound_l ui).1
  · intro u c uc
    obtain ⟨i,_,ic⟩ := (qread u c).mp uc
    exact diag.models i c ic
  · intro p
    refine ⟨fun hp => ?_,fun ⟨f,pf⟩ => ?_⟩
    · obtain ⟨q,qT,pq⟩ := ef.2.1 p hp
      obtain ⟨f,qf⟩ := (diag.map_domain q).mp qT
      exact ⟨f,(gread p f).mpr ⟨q,pq,qf⟩⟩
    · obtain ⟨_,pq,_⟩ := (gread p f).mp pf
      exact (ef.bound_l pq).1
  · intro u v f c X R d Y S uv uc vd mc md
    obtain ⟨i,j,ui,vj,ij⟩ := (arrows u v f).mp uv
    exact diag.elementary i j f c X R d Y S ij ((qAt u i c ui).mp uc) ((qAt v j d vj).mp vd) mc md
  · intro u f uu x y xy
    obtain ⟨i,j,ui,uj,ij⟩ := (arrows u u f).mp uu
    exact diag.identity i f ((il_tail_value_l tail.graph ui uj).symm ▸ ij) x y xy
  · intro u v w f g h uv vw uw x y z xy yz
    obtain ⟨i,j,ui,vj,ij⟩ := (arrows u v f).mp uv
    obtain ⟨k,l,vk,wl,kl⟩ := (arrows v w g).mp vw
    exact diag.comp i j l f g h ij ((il_tail_value_l tail.graph vk vj) ▸ kl)
      ((gAt u w i l h ui wl).mp uw) x y z xy yz

end YesMetaZFC.SetTheory.Pmax
