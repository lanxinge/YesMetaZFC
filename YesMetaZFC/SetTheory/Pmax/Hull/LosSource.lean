import YesMetaZFC.Model.SetTheory.Internal.HereditaryKP
import YesMetaZFC.SetTheory.Pmax.Hull.HereditaryCollapse
import YesMetaZFC.SetTheory.Pmax.Hull.CofinalClosure
import YesMetaZFC.SetTheory.Pmax.Hull.TransitiveKP
import YesMetaZFC.Model.SetTheory.Source.Theory
import YesMetaZFC.Model.SetTheory.Source.CollectionBasis
import YesMetaZFC.Model.SetTheory.Internal.Uniformization

/-! # 任意内部公式码在遗传片段中的实际分离与有界统一化 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project Internal InnerModel
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 极限片段的代数运算来自原生 KP。任意内部代码的分离由背景分离及遗传小性产生。 -/
theorem mh_h_coded_theory_l {ω θ H c R : M.Domain} (hw : M.IsOmega ω)
    (lim : M.IsLimitOrdinal θ) (wθ : M.mem ω θ) (hH : H_d I θ H) (src : Smem_d I c H R) :
    Sc_theory_d I ω H R := by
  let kp := ZF.modelsKP Z
  have tr := ZF.h_transitive_l I Z hH
  have closed := il_kp_rudimentary_l Z src tr (mh_h_kp_l CM hw lim wθ hH src)
  refine ⟨fun E F n r i f A _ _ _ _ _ aH => ?_,(sc_algebra_mem_l I kp src tr).mpr ?_⟩
  · obtain_dep ⟨B,sep⟩ := ssep_exists_l I Z H R E F n r i f A
    have bH := ZF.h_subsets_l I Z lim hH aH B (fun x hx => ((sep x).mp hx).1)
    exact ⟨B,bH,(ssep_relation_l I tr src aH bH).mpr sep⟩
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro a b aH bH
    obtain_dep ⟨p,hp⟩ := KP.exists_pair kp a b
    exact ⟨p,closed .pair a b a aH bH aH p hp,hp⟩
  · intro a aH
    obtain_dep ⟨p,hp⟩ := KP.exists_union kp a
    exact ⟨p,closed .union a a a aH aH aH p hp,hp⟩
  · intro a b aH bH
    obtain_dep ⟨p,hp⟩ := KP.kprod_exists_l kp a b
    have op : Rd_fun_d .prod a b a p := fun t => (hp t).trans
      ⟨fun ⟨a,ha,b,hb,h⟩ => ⟨a,b,ha,hb,h⟩,fun ⟨a,b,ha,hb,h⟩ => ⟨a,ha,b,hb,h⟩⟩
    exact ⟨p,closed .prod a b a aH bH aH p op,hp⟩
  · intro A B R _ _ rH total
    obtain_dep ⟨f,fn,sub⟩ := sc_choice_graph_l CM total
    exact ⟨f,ZF.h_subsets_l I Z lim hH rH f sub,fn,sub⟩
  · intro R B rH bH
    obtain_dep ⟨P,fib⟩ := rd_fibers_exists_l kp R B
    exact ⟨P,closed .fibers R B R rH bH rH P fib,fib⟩

/-- 固定 κ 以下的定义域只用 cf(θ)>κ，见证选择适用于实际内部代码的满足关系。 -/
theorem mh_h_coded_uniform_l {ω θ cf κ H c R : M.Domain} (hw : M.IsOmega ω)
    (hc : M.IsCofinality I cf θ) (wθ : M.mem ω θ) (kθ : M.mem κ θ) (kc : M.mem κ cf)
    (hH : H_d I θ H) (src : Smem_d I c H R) :
    Sc_uniform_d I ω H R κ := by
  obtain_dep ⟨_,cof⟩ := hc.hasCofinalSequence
  let lim := cof.1
  have kH := ZF.h_ordinal_l I Z lim hH kθ
  apply (sc_uniform_mem_l I Z.1 (ZF.h_transitive_l I Z hH) src kH).mpr
  intro E F n r i j f A _ _ _ _ _ _ _ aH sub total
  let ρ : Env M 9 := ⟨fun x => [f,j,i,r,n,F,E,R,H].get x,fun _ => H⟩
  let φ : BinarySchema 9 := {
    code := closedₛ sbin_m (𝒞 := kpair_convention_l) (.bound 10) (.bound 9) (.bound 8) (.bound 7) (.bound 6)
      (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have read x y : φ.denote ρ x y ↔ Sbin_d I H R E F n r i j f x y := readₛ sbin_sat_l I Z.1 ..
  obtain_dep ⟨g,fn,select⟩ := ZFC.uniformize_formula_l I CM φ ρ (X := A) (Y := H)
    (fun x hx => (total x hx).imp fun y hy => ⟨hy.1,(read x y).mpr hy.2⟩)
  have size := ZF.exists_inclusionInjection Z I sub
  obtain_dep ⟨B,ran⟩ := ZF.exists_range_of_setFunction Z I fn.1 fn.2.1
  have fb : M.IsSetFunctionFromTo I g A B := ⟨fn.1,fn.2.1,fun x hx => by
    obtain_dep ⟨y,_,xy⟩ := fn.2.2 x hx
    exact ⟨y,(ran y).mpr ⟨x,xy⟩,xy⟩⟩
  have bκ := ZF.ordinal_image_bound_l I Z (lim.1.mem kθ) size fb
    (fun y hy => ((ran y).mp hy).imp fun x hx => ⟨fn.input_mem_of_pairMember hx,hx⟩)
  have bH := mh_cofinal_hmem_l CM hw hc wθ kθ kc hH
    (fun y hy => ((ran y).mp hy).elim fun x hx => fn.output_mem_of_pairMember hx) bκ
  obtain_dep ⟨P,prod⟩ := ZF.exists_cartesianProduct Z I A B
  have pH := ZF.h_product_limit_l Z hw lim wθ hH aH bH prod
  have f₀ := fn0_of_function_l (ZF.modelsKP Z) fb
  have gH := ZF.h_subsets_l I Z lim hH pH g (fun p hp => (prod p).mpr (f₀.1 p hp))
  exact_pack ⟨g,B,gH,bH,f₀,fun x y xy => (read x y).mp (select x y xy)⟩

/-- 统一化的两个内部程序沿逆初等图传输。每个待选定义域只是指定 κ 的一个源内子集。 -/
theorem mh_collapse_coded_uniform_l {ω θ cf κ κ' H c R X d S J : M.Domain} (hw : M.IsOmega ω)
    (hc : M.IsCofinality I cf θ) (wθ : M.mem ω θ) (kθ : M.mem κ θ) (kc : M.mem κ cf)
    (hH : H_d I θ H) (dst : Smem_d I c H R) (src : Smem_d I d X S)
    (tr : M.TransitiveSet X) (map : Smap_d I ω d c X H J) (kk : Rd_entry_d κ' κ J) :
    Sc_uniform_d I ω X S κ' := by
  have trH := ZF.h_transitive_l I Z hH
  have kX := map.1.1.input_mem_of_pairMember kk
  have kH := map.1.1.output_mem_of_pairMember kk
  have ground := (sc_uniform_mem_l I Z.1 trH dst kH).mp (mh_h_coded_uniform_l CM hw hc wθ kθ kc hH dst)
  apply (sc_uniform_mem_l I Z.1 tr src kX).mpr
  intro E F n r i j f A hE hF hr hi hj hij hf aX sub total
  obtain_dep ⟨s,hs,hb,his,hjs⟩ := sbound_above_l I Z hw hF hi hj
  obtain_dep ⟨t,ht,htω⟩ := hw.1.2 s hs
  obtain_dep ⟨u,hu,huω⟩ := hw.1.2 t htω
  obtain_dep ⟨σ,hσ,hσω⟩ := hw.1.2 u huω
  have st : M.MemberSubset s t := fun x hx => (ht x).mpr (.inl hx)
  have tu : M.MemberSubset t u := fun x hx => (hu x).mpr (.inl hx)
  have uσ : M.MemberSubset u σ := fun x hx => (hσ x).mpr (.inl hx)
  have ir := KP.mem_irrefl_d (ZF.modelsKP Z)
  have hsi : s ≠ i := fun e => ir i (e ▸ his)
  obtain_dep ⟨n₀,F₀,r₀,b₀,h₀⟩ := sfm_total_l I Z hw hF hr hi hj hs hsi
  obtain_dep ⟨n₁,F₁,r₁,b₁,h₁⟩ := sfm_uniform_l I Z hw hF hr hσω
    (uσ i (tu i (st i his))) (uσ j (tu j (st j hjs))) (uσ s (tu s ht.predecessor_mem))
    (uσ t hu.predecessor_mem) hσ.predecessor_mem hij hsi
    (fun e => ir i (e ▸ st i his)) (fun e => ir j (e ▸ st j hjs)) (fun e => ir t (e ▸ ht.predecessor_mem))
    (fun e => ir s (e ▸ tu s ht.predecessor_mem)) (fun e => ir t (e ▸ hu.predecessor_mem)) hb (fun h => ir t (st t h))
  obtain_dep ⟨f',upd,ff⟩ := senv_update_exists_l I Z ((hE f).mp hf) hs aX
  have fe := (hE f').mpr ff
  have sa := (upd.2 s A).mpr (.inl ⟨rfl,rfl⟩)
  have agree := upd.agree_l I (ir s)
  have htotal := (scollect_agree_l I Z hF hb hr hi hj hE hf fe agree (tr A aX) (fun _ h => h)).mp total
  obtain_dep ⟨B,bH,ab⟩ := map.1.1.2.2 A aX
  have bk := (map.subset_l Z hw tr trH src dst ab kk).mp sub
  obtain_dep ⟨g,gg,fg⟩ := smap_assign_exists_l I Z map.1.1 ff
  obtain_dep ⟨K,hK⟩ := ZF.exists_functionSpace Z I ω H
  have ge := (hK g).mpr gg
  have sb := fg s hs A B sa ab
  have move₀ := map.ssat_l I Z.1 src.1 dst.1 b₀.program b₀.root hE hK fe ge fg
  have move₁ := map.ssat_l I Z.1 src.1 dst.1 b₁.program b₁.root hE hK fe ge fg
  have total' := (h₀ H R K c g B trH dst hK ge sb).mp
    (move₀.mp ((h₀ X S E d f' A tr src hE fe sa).mpr htotal))
  obtain_dep ⟨W,V,wH,vH,fn,read⟩ := ground K F n r i j g B hK hF hr hi hj hij ge bH bk total'
  obtain_dep ⟨U,T,uX,tX,fun₀,truth⟩ := (h₁ X S E d f' A tr src hE fe sa).mp
    (move₁.mpr ((h₁ H R K c g B trH dst hK ge sb).mpr ⟨W,V,wH,vH,fn,read⟩))
  exact_pack ⟨U,T,uX,tX,fun₀,fun x y xy =>
    (sbin_agree_l I Z hF hb hr hi hj hE hf fe agree
      (tr A aX x (fun₀.bound_l xy).1) (tr T tX y (fun₀.bound_l xy).2)).mpr (truth x y xy)⟩

end YesMetaZFC.SetTheory.Pmax
