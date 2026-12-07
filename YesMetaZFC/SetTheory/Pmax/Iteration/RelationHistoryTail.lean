import YesMetaZFC.SetTheory.Ord.Arithmetic.Comparison
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Branch
import YesMetaZFC.SetTheory.Pmax.Iteration.RelationHistoryInput

section _merged_0_OrdinalTail
/-! # 实际序数区间的尾段编号 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel LargeCardinal
universe u
variable {M : Structure.{u}}

structure Il_tail_index_d (α k z β F : M.Domain) : Prop where
  ordinal : M.IsOrdinal β
  graph : Fn0_d β α F
  root : Rd_entry_d z k F
  later : ∀ u j, Rd_entry_d u j F → k = j ∨ M.mem k j
  cover : ∀ j, M.mem j α → (k = j ∨ M.mem k j) → ∃ u, M.mem u β ∧ Rd_entry_d u j F
  order : ∀ u v i j, Rd_entry_d u i F → Rd_entry_d v j F → (M.mem u v ↔ M.mem i j)
  injective : ∀ u v j, Rd_entry_d u j F → Rd_entry_d v j F → u = v
  successor : ∀ u v i j, Rd_entry_d u i F → Rd_entry_d v j F → M.SuccessorOf v u → M.SuccessorOf j i
  limit : ∀ u j, Rd_entry_d u j F → M.IsLimitOrdinal u → M.IsLimitOrdinal j

/-- 从指定阶段到末阶段（含末阶段）的编号是实际序数加法图。
    尾史末阶段的编号至多是原末阶段的序数。 -/
theorem il_ordinal_tail_l (Z : M.Models ZF) {α γ k z : M.Domain} (oγ : M.IsOrdinal γ)
    (ender : M.SuccessorOf α γ) (hk : M.mem k γ) (hz : ∀ x, ¬ M.mem x z) :
    ∃ β δ F, M.SuccessorOf β δ ∧ (δ = γ ∨ M.mem δ γ) ∧ Il_tail_index_d α k z β F ∧ Rd_entry_d δ γ F := by
  let kp := ZF.modelsKP Z
  let I := kp_pair_l kp
  have ok := oγ.mem hk
  have oα := KP.successor_isOrdinal kp oγ ender
  obtain_dep ⟨δ,addδ,_⟩ := ZF.ordinalAddition_existsUnique_rightRemainder Z I ok oγ hk
  have oδ : M.IsOrdinal δ := by
    obtain_dep ⟨_,h,_⟩ := addδ
    exact h.1.1
  obtain ⟨β,endβ⟩ := KP.exists_successor kp δ
  have oβ := KP.successor_isOrdinal kp oδ endβ
  have addβ : M.IsOrdinalAddition I α k β := (ZF.ordinalAddition_successor_iff Z I oδ endβ).mpr ⟨γ,addδ,ender⟩
  have leδ := ZF.ordinalAddition_right_eq_or_mem Z I ok oδ addδ
  let ρ : Env M 1 := ⟨fun _ => k,fun _ => k⟩
  let φ := BinarySchema.ordinalAddition kpair_convention_l
  have sat u j : φ.denote ρ u j ↔ M.IsOrdinalAddition I j k u :=
    BinarySchema.denote_ordinalAddition_iff I Z.1 ρ u j
  have add u (hu : M.mem u β) j (h : M.IsOrdinalAddition I j k u) : M.mem j α :=
    (ZF.ordinalAddition_values_mem_iff Z I ok (oβ.mem hu) oβ h addβ).mpr hu
  obtain_dep ⟨F,hF,read⟩ := ZF.exists_setFunctionFromTo_of_denote Z I φ ρ (source := β) (target := α)
    (fun u hu => (ZF.ordinalAddition_existsUnique Z I k (oβ.mem hu)).imp fun _ h => (sat u _).mpr h.1)
    (fun u hu i j hi hj => by
      obtain_dep ⟨_,_,unique⟩ := ZF.ordinalAddition_existsUnique Z I k (oβ.mem hu)
      exact (unique i ((sat u i).mp hi)).trans (unique j ((sat u j).mp hj)).symm)
    (fun u j hu hj => add u hu j ((sat u j).mp hj))
  have fn := fn0_of_function_l kp hF
  have val u j : Rd_entry_d u j F ↔ M.mem u β ∧ M.IsOrdinalAddition I j k u :=
    (read u j).trans (and_congr Iff.rfl (sat u j))
  have order u v i j (ui : Rd_entry_d u i F) (vj : Rd_entry_d v j F) :
      M.mem u v ↔ M.mem i j :=
    (ZF.ordinalAddition_values_mem_iff Z I ok (oβ.mem (fn.bound_l ui).1) (oβ.mem (fn.bound_l vj).1)
       ((val _ _).mp ui).2 ((val _ _).mp vj).2).symm
  have root : Rd_entry_d z k F := by
    have zβ := oβ.empty_mem_of_nonempty kp ⟨δ,endβ.predecessor_mem⟩ hz
    exact (val z k).mpr ⟨zβ,(ZF.ordinalAddition_zero_iff Z I hz).mpr rfl⟩
  refine_pack ⟨β,δ,F,endβ,leδ,⟨oβ,fn,root,?_,?_,order,?_,?_,?_⟩,
    (val δ γ).mpr ⟨endβ.predecessor_mem,addδ⟩⟩
  · intro u j uj
    obtain_dep ⟨hu,hj⟩ := (val u j).mp uj
    exact ZF.ordinalAddition_left_eq_or_mem Z I (oβ.mem hu) hj
  · intro j hj later
    rcases later with rfl | h
    · exact ⟨z,(fn.bound_l root).1,root⟩
    · obtain_dep ⟨u,hu,_⟩ := ZF.ordinalAddition_existsUnique_rightRemainder Z I ok (oα.mem hj) h
      have ou : M.IsOrdinal u := by
        obtain_dep ⟨_,H,_⟩ := hu
        exact H.1.1
      have uβ := (ZF.ordinalAddition_values_mem_iff Z I ok ou oβ hu addβ).mp hj
      exact ⟨u,uβ,(val _ _).mpr ⟨uβ,hu⟩⟩
  · intro u v j uj vj
    exact ZF.ordinalAddition_right_injective Z I ok (oβ.mem (fn.bound_l uj).1) (oβ.mem (fn.bound_l vj).1)
      ((val _ _).mp uj).2 ((val _ _).mp vj).2
  · intro u v i j ui vj s
    have ou := oβ.mem (fn.bound_l ui).1
    obtain_dep ⟨t,at',st⟩ := (ZF.ordinalAddition_successor_iff Z I ou s).mp ((val _ _).mp vj).2
    obtain_dep ⟨_,_,unique⟩ := ZF.ordinalAddition_existsUnique Z I k ou
    exact ((unique t at').trans (unique i ((val _ _).mp ui).2).symm) ▸ st
  · intro u j uj lu
    obtain_dep ⟨S,range,union⟩ := (ZF.ordinalAddition_limit_iff Z I lu).mp ((val _ _).mp uj).2
    have oj := oα.mem (fn.bound_l uj).2
    have zu := lu.1.empty_mem_of_nonempty kp lu.2.1 hz
    refine ⟨oj,⟨k,(order z u k j root uj).mp zu⟩,?_⟩
    intro x xj
    obtain_dep ⟨y,yS,xy⟩ := (union x).mp xj
    obtain_dep ⟨v,vu,yadd⟩ := (range y).mp yS
    exact ⟨y,(ZF.ordinalAddition_values_mem_iff Z I ok (lu.1.mem vu) lu.1 yadd
      ((val _ _).mp uj).2).mpr vu,xy⟩

end YesMetaZFC.SetTheory.Pmax
end _merged_0_OrdinalTail

section _merged_1_RelationHistoryTail
/-! # 原线性迭代史的实际尾段图 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "kp" => ZF.modelsKP Z
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

private theorem il_tail_value_l {A B F u i j : M.Domain} (fn : Fn0_d A B F)
    (ui : Rd_entry_d u i F) (uj : Rd_entry_d u j F) : i = j :=
  fn.2.2 u (fn.bound_l ui).1 i (fn.bound_l ui).2 j (fn.bound_l uj).2 ui uj

private set_predicate Il_tail_pull_d / il_tail_pull_m (F H u x) in M :=
  ⟪∃ i, rd_entry0_sat_l(u,i,F) ∧ rd_entry0_sat_l(i,x,H)⟫

/-- 同一编号图可拉回任意实际偏函数。原表没有值的行仍没有值。 -/
theorem il_tail_pull_l {A B F H : M.Domain} (fn : Fn0_d A B F) (hH : M.IsSetFunction I H) :
    ∃ G, M.IsSetFunction I G ∧ ∀ u x, Rd_entry_d u x G ↔
      ∃ i, Rd_entry_d u i F ∧ Rd_entry_d i x H := by
  obtain_dep ⟨R,hR⟩ := rd_fun_exists_l kp .range H H H
  let ρ : Env M 3 := ⟨fun i => [F,H,R].get i,fun _ => R⟩
  let δ : UnarySchema 3 := {
    code := closedₛ Formula.existsMem (.bound 3) (il_tail_pull_m (.bound 2) (.bound 3) (.bound 1) .newest) }
  let φ : BinarySchema 3 := {code := closedₛ il_tail_pull_m (.bound 2) (.bound 3) (.bound 1) .newest}
  have pull u x : φ.denote ρ u x ↔ Il_tail_pull_d F H u x :=
    readₛ il_tail_pull_sat_l Z.1 ((ρ.push u).push x) (.bound 2) (.bound 3) (.bound 1) .newest
  have atD u : δ.denote ρ u ↔ ∃ x, M.mem x R ∧ Il_tail_pull_d F H u x := by
    simp only [δ,schema_eval,Formula.satisfies_existsMem_iff,il_tail_pull_sat_l Z.1]
    rfl
  obtain_dep ⟨D,hD⟩ := ZF.separation_exists_d Z δ ρ A
  have range u x (h : Il_tail_pull_d F H u x) : M.mem x R :=
    (hR x).mpr (h.elim fun i h => ⟨i,h.2⟩)
  obtain_dep ⟨G,hG,rows⟩ := ZF.exists_setFunctionFromTo_of_denote Z I φ ρ (source := D) (target := R)
    (fun u hu => ((atD u).mp ((hD u).mp hu).2).imp (fun x hx => (pull u x).mpr hx.2))
    (fun u _ x y hx hy => by
      obtain_dep ⟨i,ui,ix⟩ := (pull u x).mp hx
      obtain_dep ⟨j,uj,jy⟩ := (pull u y).mp hy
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
  obtain_dep ⟨E,fn,read⟩ := ZF.exists_setFunctionFromTo_of_denote Z I φ ρ (source := U) (target := T)
    (fun p hp => by
      obtain_dep ⟨u,v,c⟩ := newOrder.relation p hp
      obtain_dep ⟨hu,hv,_⟩ := (new u v).mp ⟨p,c,hp⟩
      obtain_dep ⟨i,_,ui⟩ := tail.graph.2.1 u hu
      obtain_dep ⟨j,_,vj⟩ := tail.graph.2.1 v hv
      obtain_dep ⟨q,d⟩ := (I).total i j
      exact ⟨q,(sat p q).mpr ⟨u,v,i,j,c,ui,vj,d⟩⟩)
    (fun p _ q r hq hr => by
      obtain_dep ⟨u,v,i,j,c,ui,vj,d⟩ := (sat p q).mp hq
      obtain_dep ⟨u',v',i',j',c',ui',vj',d'⟩ := (sat p r).mp hr
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M c c'
      have hi := il_tail_value_l tail.graph ui ui'
      have hj := il_tail_value_l tail.graph vj vj'
      exact kpair_unique_l M Z.1 d (hi.symm ▸ hj.symm ▸ d'))
    (fun p q hp h => by
      obtain_dep ⟨u,v,i,j,c,ui,vj,d⟩ := (sat p q).mp h
      have ij : Rd_entry_d i j T := by
        rcases ((new u v).mp ⟨p,c,hp⟩).2.2 with e | uv
        · have eq := il_tail_value_l tail.graph ui (e.symm ▸ vj)
          exact eq ▸ old.refl i (tail.graph.bound_l ui).2
        · exact linear i j (tail.graph.bound_l vj).2 ((tail.order u v i j ui vj).mp uv)
      obtain_dep ⟨r,cr,hr⟩ := ij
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
  obtain_dep ⟨U,order,line,_⟩ := it_linear_order_l kp tail.ordinal
  obtain_dep ⟨Q',qf,qread⟩ := il_tail_pull_l Z tail.graph diag.model_function
  obtain_dep ⟨E,ef,eread⟩ := il_tail_edges_l Z tail diag.order linear order line
  obtain_dep ⟨G',gf,gread⟩ := il_tail_pull_l Z ef diag.map_function
  have qAt u i c (ui : Rd_entry_d u i F) : Rd_entry_d u c Q' ↔ Rd_entry_d i c Q :=
    (qread u c).trans ⟨fun ⟨j,uj,jc⟩ => (il_tail_value_l tail.graph uj ui) ▸ jc,fun h => ⟨i,ui,h⟩⟩
  have arrows u v f : It_map_d G' u v f ↔ ∃ i j, Rd_entry_d u i F ∧ Rd_entry_d v j F ∧ It_map_d G i j f := by
    constructor
    · rintro ⟨p,c,pf⟩
      obtain_dep ⟨q,pq,qf⟩ := (gread p f).mp pf
      obtain_dep ⟨_,a,b,i,j,h,ai,bj,d⟩ := (eread p q).mp pq
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M c h
      exact_pack ⟨i,j,ai,bj,q,d,qf⟩
    · rintro ⟨i,j,ui,vj,q,d,qf⟩
      obtain_dep ⟨p,c⟩ := (I).total u v
      have hu := (tail.graph.bound_l ui).1
      have hv := (tail.graph.bound_l vj).1
      have le : u = v ∨ M.mem u v := by
        rcases diag.order.forward i j (diag.map_bound_l Z ⟨q,d,qf⟩) with e | h
        · exact .inl (tail.injective u v i ui (e.symm ▸ vj))
        · exact .inr ((tail.order u v i j ui vj).mpr h)
      obtain_dep ⟨r,cr,rU⟩ := (line u v).mpr ⟨hu,hv,le⟩
      have pU : M.mem p U := kpair_unique_l M Z.1 cr c ▸ rU
      exact ⟨p,c,(gread p f).mpr ⟨q,(eread p q).mpr ⟨pU,u,v,i,j,c,ui,vj,d⟩,qf⟩⟩
  have gAt u v i j f (ui : Rd_entry_d u i F) (vj : Rd_entry_d v j F) :
      It_map_d G' u v f ↔ It_map_d G i j f :=
    (arrows u v f).trans ⟨fun ⟨a,b,ua,vb,ab⟩ =>
      (il_tail_value_l tail.graph ua ui) ▸ (il_tail_value_l tail.graph vb vj) ▸ ab,
      fun h => ⟨i,j,ui,vj,h⟩⟩
  refine_pack ⟨U,Q',G',⟨order,qf,?_,?_,gf,?_,?_,?_,?_⟩,
    fun u v hv uv => (line u v).mpr ⟨tail.ordinal.transitive v hv u uv,hv,.inr uv⟩,qAt,gAt⟩
  · intro u
    refine ⟨fun hu => ?_,fun ⟨c,uc⟩ => ?_⟩
    · obtain_dep ⟨i,iα,ui⟩ := tail.graph.2.1 u hu
      exact ((diag.model_domain i).mp iα).imp fun c h => (qAt u i c ui).mpr h
    · obtain_dep ⟨_,ui,_⟩ := (qread u c).mp uc
      exact (tail.graph.bound_l ui).1
  · intro u c uc
    obtain_dep ⟨i,_,ic⟩ := (qread u c).mp uc
    exact diag.models i c ic
  · intro p
    refine ⟨fun hp => ?_,fun ⟨f,pf⟩ => ?_⟩
    · obtain_dep ⟨q,qT,pq⟩ := ef.2.1 p hp
      obtain_dep ⟨f,qf⟩ := (diag.map_domain q).mp qT
      exact ⟨f,(gread p f).mpr ⟨q,pq,qf⟩⟩
    · obtain_dep ⟨_,pq,_⟩ := (gread p f).mp pf
      exact (ef.bound_l pq).1
  · intro u v f c X R d Y S uv uc vd mc md
    obtain_dep ⟨i,j,ui,vj,ij⟩ := (arrows u v f).mp uv
    exact diag.elementary i j f c X R d Y S ij ((qAt u i c ui).mp uc) ((qAt v j d vj).mp vd) mc md
  · intro u f uu x y xy
    obtain_dep ⟨i,j,ui,uj,ij⟩ := (arrows u u f).mp uu
    exact diag.identity i f ((il_tail_value_l tail.graph ui uj).symm ▸ ij) x y xy
  · intro u v w f g h uv vw uw x y z xy yz
    obtain_dep ⟨i,j,ui,vj,ij⟩ := (arrows u v f).mp uv
    obtain_dep ⟨k,l,vk,wl,kl⟩ := (arrows v w g).mp vw
    exact diag.comp i j l f g h ij ((il_tail_value_l tail.graph vk vj) ▸ kl)
      ((gAt u w i l h ui wl).mp uw) x y z xy yz

end YesMetaZFC.SetTheory.Pmax
end _merged_1_RelationHistoryTail
