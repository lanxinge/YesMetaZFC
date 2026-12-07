import YesMetaZFC.SetTheory.Pmax.Closure.GenericEarlySize
import YesMetaZFC.SetTheory.Pmax.Closure.GenericIdealNull

/-! # 追加传递末行后的真实迭代档案仍遗传小 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Ideal LargeCardinal Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {E : Structure.{v}} (W : M.Models ZF) (Z : E.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- 末入腿的值域大小至多 Ω，所有腿均为同一小乘积的子集。 -/
theorem Co_generic_root_d.terminal_tables_small_l {ω Ω z p : M.Domain} {j : M.Domain → E.Domain} {G : M.Domain → Prop}
    {A T Q F H u Y μ C g : E.Domain} (ji : Function.Injective j)
    (jf : ∀ a y, E.mem y (j a) ↔ ∃ b, M.mem b a ∧ j b = y)
    (hw : E.IsOmega (j ω)) (hΩ : E.IsHartogsNumber I (j Ω) (j ω)) (lim : E.IsLimitOrdinal μ) (Ωμ : E.mem (j Ω) μ)
    (layer : H_d I μ C) (num : E.IsSetInjectionFromTo I g C μ)
    (P : Co_pmax_condition_d W ω Ω z p) (root : Co_generic_root_d W Z j G A P T Q F H u Y) :
    ∃ β T' Q' F' d R L,
      E.SuccessorOf β (j Ω) ∧ Co_trans_history_d Z (j ω) (j z) (j P.c) (j P.k.val) (j P.J.val) β T' Q' F' H ∧
      Rd_entry_d (j Ω) d Q' ∧ E.TransitiveSet Y ∧ Smem_d I d Y R ∧ It_cone_d I (j ω) (j Ω) Q F d Y R L ∧
      It_map_d F' (j z) (j Ω) u ∧ Rd_entry_d (j P.k.val) (j Ω) u ∧
      (∀ i : Fin 10, E.mem ([β,T',Q',F',H,d,Y,R,L,u].get i) C) := by
  obtain_dep ⟨_,_,_,hC,yC,uC,D,dC,trD,old⟩ := root.early_tables_small_l W Z ji jf hw hΩ lim Ωμ layer num P
  obtain_dep ⟨β,T',Q',F',d,R,L,succ,hist,tip,trY,sm,cone,zu,_,ku,into,agree,_⟩ := root.terminal
  obtain ⟨b,idω⟩ := ZF.exists_identityBijection Z I (j ω)
  have wΩ := (hΩ.2 (j ω) (hw.isOrdinal K)).mpr ⟨b,idω.1⟩
  have wμ := lim.1.transitive (j Ω) Ωμ (j ω) wΩ
  have ΩC := ZF.h_ordinal_l I Z lim layer Ωμ
  obtain_dep ⟨ξ,ξμ,Ωξ⟩ := lim.2.2 (j Ω) Ωμ
  have split i (hi : E.mem i β) : E.mem i (j Ω) ∨ i = j Ω :=
    ((succ i).mp hi).imp id (Z.1.eq_of_same_members i (j Ω))
  have βμ := ordinal_down_l K (b := ξ) hist.diagram.order.ordinal lim.1
    (fun i hi => (split i hi).elim ((lim.1.mem ξμ).transitive (j Ω) Ωξ i) (fun e => e.symm ▸ Ωξ)) ξμ
  have βC := ZF.h_ordinal_l I Z lim layer βμ
  have chart {i c X S} (iΩ : E.mem i (j Ω)) (ic : Rd_entry_d i c Q) (m : Smdl_d I c X S) :
      E.MemberSubset X D := trD X (m.1.mem_l E trD ((old i iΩ).1 c ic)).1
  have legs {i f} (edge : Rd_entry_d i f L) {s} (sf : E.mem s f) : ∃ x, E.mem x D ∧ ∃ y, E.mem y Y ∧ KPair_d E s x y := by
    have iΩ := (cone.domain i).mpr ⟨f,edge⟩
    obtain_dep ⟨c,X,S,ic,_,src⟩ := root.history.rows i iΩ
    have map := cone.elementary i f c X S edge ic src.1
    obtain_dep ⟨x,hx,y,hy,tag⟩ := (fn0_of_function_l K map.1.1).1 s sf
    exact ⟨x,chart iΩ ic src.1 x hx,y,hy,tag⟩
  obtain_dep ⟨U,pU⟩ := ZF.exists_cartesianProduct Z I D Y
  have uC' := ZF.h_product_limit_l Z hw lim wμ layer dC yC pU
  obtain_dep ⟨Lr,ran⟩ := ZF.exists_range_of_setFunction Z I cone.function cone.domain
  have lf : E.IsSetFunctionFromTo I L (j Ω) Lr := ⟨cone.function,cone.domain,fun i hi => by
    obtain_dep ⟨f,edge⟩ := (cone.domain i).mp hi
    exact ⟨f,(ran f).mpr ⟨i,edge⟩,edge⟩⟩
  obtain ⟨f₀,idΩ⟩ := ZF.exists_identityBijection Z I (j Ω)
  have rl := ZF.ordinal_image_bound_l I Z hΩ.1 ⟨f₀,idΩ.1⟩ lf (fun f fr => by
    obtain_dep ⟨i,edge⟩ := (ran f).mp fr
    exact ⟨i,(cone.domain i).mpr ⟨f,edge⟩,edge⟩)
  have rC := ZF.h_subsets_family_limit_l Z hw lim wμ layer uC' Ωμ rl (fun f fr => by
    obtain_dep ⟨i,edge⟩ := (ran f).mp fr
    exact fun s hs => (pU s).mpr (legs edge hs))
  obtain_dep ⟨V,pV⟩ := ZF.exists_cartesianProduct Z I (j Ω) Lr
  have lC := ZF.h_subsets_l I Z lim layer (ZF.h_product_limit_l Z hw lim wμ layer ΩC rC pV) L
    (fun s hs => (pV s).mpr ((fn0_of_function_l K lf).1 s hs))
  obtain_dep ⟨VY,pYY⟩ := ZF.exists_cartesianProduct Z I Y Y
  have yyC := ZF.h_product_limit_l Z hw lim wμ layer yC yC pYY
  have rc := ZF.h_subsets_l I Z lim layer yyC R (fun p hp => by
    obtain_dep ⟨x,y,tag⟩ := sm.1.2.2.1 p hp
    obtain_dep ⟨hx,hy,_⟩ := (sm.2 x y).mp ⟨p,tag,hp⟩
    exact (pYY p).mpr ⟨x,hx,y,hy,tag⟩)
  have dc := ZF.h_kpair_limit_l Z hw lim wμ layer yC rc sm.1.1
  have Ωβ := succ.predecessor_mem
  let a := hist.diagram
  obtain_dep ⟨e,oe⟩ := a.map_l Z (a.order.refl (j Ω) Ωβ)
  have em := a.elementary _ _ _ _ _ _ _ _ _ oe tip tip sm.1 sm.1
  have ec := ZF.h_subsets_l I Z lim layer yyC e (fun p hp => (pYY p).mpr ((fn0_of_function_l K em.1.1).1 p hp))
  have insert {B x} (bC : E.mem B C) (xC : E.mem x C) :
      ∃ A, E.mem A C ∧ ∀ y, E.mem y A ↔ E.mem y B ∨ y = x := by
    obtain_dep ⟨S,ss⟩ := KP.exists_pair K x x
    obtain_dep ⟨A,aa⟩ := KP.exists_unionOfTwo K B S
    exact ⟨A,ZF.h_union_two_limit_l Z hw lim wμ layer bC (ZF.h_pair_limit_l Z hw lim wμ layer xC xC ss) aa,
      fun y => (aa y).trans (or_congr Iff.rfl ((ss y).trans ⟨fun h => h.elim id id,Or.inl⟩))⟩
  obtain_dep ⟨D',d'C,rd⟩ := insert dC dc
  obtain_dep ⟨J,jn⟩ := KP.exists_unionOfTwo K D Lr
  obtain_dep ⟨J',j'C,rj⟩ := insert (ZF.h_union_two_limit_l Z hw lim wμ layer dC rC jn) ec
  obtain_dep ⟨B,prod⟩ := ZF.exists_cartesianProduct Z I β β
  have bc := ZF.h_product_limit_l Z hw lim wμ layer βC βC prod
  have tc := ZF.h_subsets_l I Z lim layer bc T' (fun p hp => by
    obtain_dep ⟨i,k,tag⟩ := a.order.relation p hp
    obtain_dep ⟨hi,hk⟩ := a.order.bound i k ⟨p,tag,hp⟩
    exact (prod p).mpr ⟨i,hi,k,hk,tag⟩)
  obtain ⟨B₀,pB₀⟩ := ZF.exists_cartesianProduct Z I β D'
  have qc := ZF.h_subsets_l I Z lim layer (ZF.h_product_limit_l Z hw lim wμ layer βC d'C pB₀) Q' (fun p hp => by
    obtain_dep ⟨i,c,tag⟩ := a.model_function.1 p hp
    have ic : Rd_entry_d i c Q' := ⟨p,tag,hp⟩
    have ii := (a.model_domain i).mpr ⟨c,ic⟩
    refine (pB₀ p).mpr ⟨i,ii,c,(rd c).mpr ?_,tag⟩
    rcases split i ii with iΩ | rfl
    · exact .inl ((old i iΩ).1 c (((agree i iΩ).model c).mpr ic))
    · exact .inr (a.model_function.2 _ _ _ ic tip))
  obtain ⟨B₁,pB₁⟩ := ZF.exists_cartesianProduct Z I B J'
  have gc := ZF.h_subsets_l I Z lim layer (ZF.h_product_limit_l Z hw lim wμ layer bc j'C pB₁) F' (fun p hp => by
    obtain_dep ⟨s,f,tag⟩ := a.map_function.1 p hp
    have sf : Rd_entry_d s f F' := ⟨p,tag,hp⟩
    have st := (a.map_domain s).mpr ⟨f,sf⟩
    obtain_dep ⟨i,k,ik⟩ := a.order.relation s st
    obtain_dep ⟨hi,hk⟩ := a.order.bound i k ⟨s,ik,st⟩
    have fi : It_map_d F' i k f := ⟨s,ik,sf⟩
    have le := a.order.forward i k ⟨s,ik,st⟩
    refine (pB₁ p).mpr ⟨s,(prod s).mpr ⟨i,hi,k,hk,ik⟩,f,(rj f).mpr ?_,tag⟩
    rcases split k hk with kΩ | rfl
    · exact .inl ((jn f).mpr (.inl ((old k kΩ).2 i le f (((agree k kΩ).arrows i le f).mpr fi))))
    · rcases split i hi with iΩ | rfl
      · exact .inl ((jn f).mpr (.inr ((ran f).mpr ⟨i,(into i f iΩ).mp fi⟩)))
      · exact .inr (a.map_unique_l Z fi oe))
  exact_pack ⟨β,T',Q',F',d,R,L,succ,hist,tip,trY,sm,cone,zu,ku,
    Fin.cases βC (Fin.cases tc (Fin.cases qc (Fin.cases gc (Fin.cases hC (Fin.cases dc
      (Fin.cases yC (Fin.cases rc (Fin.cases lC (Fin.cases uC fun i => Fin.elim0 i)))))))))⟩

omit W in
theorem cl_h_tuple_limit_l {ω μ C : E.Domain} (hw : E.IsOmega ω) (lim : E.IsLimitOrdinal μ)
    (wμ : E.mem ω μ) (layer : H_d I μ C) {n : Nat} {v : Fin (n+1) → E.Domain} {r : E.Domain}
    (code : Rt_tuple_d v r) (mem : ∀ i, E.mem (v i) C) : E.mem r C := by
  induction n generalizing r with
  | zero => exact code.symm ▸ mem 0
  | succ n ih =>
    obtain_dep ⟨q,pair,tail⟩ := code
    exact ZF.h_kpair_limit_l Z hw lim wμ layer (mem 0) (ih tail (fun i => mem i.succ)) pair

/-- (E6) 的实际有界档案。真实 NS 作为外部比较参数，档案只携带它在末行上的迹。 -/
theorem Co_generic_root_d.history_certificate_l {ω Ω z p : M.Domain} {j : M.Domain → E.Domain} {G : M.Domain → Prop}
    {A T Q F H u Y μ C g J NS : E.Domain} (ji : Function.Injective j)
    (jf : ∀ a y, E.mem y (j a) ↔ ∃ b, M.mem b a ∧ j b = y)
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (empty : ∀ x, ¬ M.mem x z)
    (ow : E.IsOmega (j ω)) (hΩ : E.IsHartogsNumber I (j Ω) (j ω)) (lim : E.IsLimitOrdinal μ) (Ωμ : E.mem (j Ω) μ)
    (layer : H_d I μ C) (num : E.IsSetInjectionFromTo I g C μ)
    (P : Co_pmax_condition_d W ω Ω z p) (root : Co_generic_root_d W Z j G A P T Q F H u Y)
    (jJ : Rd_entry_d (j P.J.val) J u) (trace : Co_ns_trace0_d J Y NS) :
    ∃ r, E.mem r C ∧ ∃ v : Fin 18 → E.Domain,
      Rt_tuple_d v r ∧ Co_strength_check0_d (Fin.lastCases NS v) ∧
      v 6 = j z ∧ v 7 = j P.k.val ∧ v 8 = j P.J.val ∧ v 9 = j P.c ∧ v 10 = j Ω ∧
      v 12 = Y ∧ v 14 = u ∧ v 15 = J ∧ v 16 = j P.a.val ∧ v 17 = A ∧ Rd_entry_d (v 7) (v 10) (v 14) := by
  obtain_dep ⟨β,T',Q',F',d,R,L,succ,hist,tip,trY,sm,cone,zu,ku,cols⟩ :=
    root.terminal_tables_small_l W Z ji jf ow hΩ lim Ωμ layer num P
  obtain ⟨B₀,row₀⟩ := P.row_l W wf hw
  have row := cl_root_row_image_l W Z j ji jf hw ow row₀
  have trC := ZF.h_transitive_l I Z layer
  have kC := ZF.h_ordinal_l I Z lim layer Ωμ
  obtain ⟨e,idω⟩ := ZF.exists_identityBijection Z I (j ω)
  have wΩ := (hΩ.2 (j ω) (ow.isOrdinal K)).mpr ⟨e,idω.1⟩
  have wμ := lim.1.transitive (j Ω) Ωμ (j ω) wΩ
  have zero x (xz : E.mem x (j z)) : False := ((jf z x).mp xz).elim fun a h => empty a h.1
  let s : Fin 3 → E.Domain := fun i => [Q',F',H].get i
  obtain_dep ⟨b,tag⟩ := rt_tuple_exists_l K s
  have bc := cl_h_tuple_limit_l Z ow lim wμ layer tag
    (Fin.cases (cols 2) (Fin.cases (cols 3) (Fin.cases (cols 4) fun i => Fin.elim0 i)))
  obtain_dep ⟨B,ν,tc,νμ,small⟩ := (layer b).mp bc
  have Bc := (layer B).mpr (ZF.hmem_of_subset_l I Z lim tc.1 (fun _ h => h) νμ small)
  have charts := Rt_tuple_d.members_l tag tc.1 tc.2.1
  have qB : E.mem Q' B := charts 0
  have fB : E.mem F' B := charts 1
  have hB : E.mem H B := charts 2
  have inQ {i c} (ic : Rd_entry_d i c Q') : E.mem c B := (rd_entry_transitive_l tc.1 qB ic).2
  have inF {i l f} (edge : It_map_d F' i l f) : E.mem f B := by
    obtain_dep ⟨p,_,pf⟩ := edge
    exact (rd_entry_transitive_l tc.1 fB pf).2
  have check := co_history_eval_bound_l Z ow hist.diagram hist.linear zero hist.first row hist.rows hist.steps hist.limits
    hist.filter_index inQ (fun ic m => by
      obtain_dep ⟨xB,rB⟩ := m.1.mem_l E tc.1 (inQ ic)
      exact ⟨xB,rB,tc.1 _ xB⟩)
    inF (fun iu => (rd_entry_transitive_l tc.1 hB iu).2)
  obtain_dep ⟨zB,cB⟩ := rd_entry_transitive_l tc.1 qB hist.first
  have xB := (row.model.1.1.mem_l E tc.1 cB).1
  have aX := (image_member_l j ji jf).mpr P.a.property
  let v : Fin 18 → E.Domain := fun i =>
    [B,β,T',Q',F',H,j z,j P.k.val,j P.J.val,j P.c,j Ω,d,Y,R,u,J,j P.a.val,A].get i
  have cert : Co_strength_check0_d (Fin.lastCases NS v) := ⟨check,succ,hist.first,tip,
    (co_member0_iff_l K).mpr ⟨trY,sm⟩,it_map0_iff_l.mpr zu,jJ,root.parameter,trace⟩
  have lift x (hx : E.mem x B) := trC B Bc x hx
  obtain_dep ⟨r,pack⟩ := rt_tuple_exists_l K v
  have slots : ∀ i, E.mem (v i) C := by
    refine Fin.cases Bc (Fin.cases (cols 0) (Fin.cases (cols 1) (Fin.cases (cols 2) (Fin.cases (cols 3) (Fin.cases (cols 4) ?_)))))
    refine Fin.cases (lift _ zB) (Fin.cases (lift _ (tc.1 _ xB _ row.kappa_mem))
      (Fin.cases (lift _ (tc.1 _ xB _ row.ideal_mem)) (Fin.cases (lift _ cB) (Fin.cases kC ?_))))
    refine Fin.cases (cols 5) (Fin.cases (cols 6) (Fin.cases (cols 7) (Fin.cases (cols 9) ?_)))
    exact Fin.cases (rd_entry_transitive_l trC (cols 9) jJ).2
      (Fin.cases (lift _ (tc.1 _ xB _ aX)) (Fin.cases (rd_entry_transitive_l trC (cols 9) root.parameter).2 (fun i => Fin.elim0 i)))
  exact_pack ⟨r,cl_h_tuple_limit_l Z ow lim wμ layer pack slots,v,pack,cert,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,ku⟩

end YesMetaZFC.SetTheory.Pmax
