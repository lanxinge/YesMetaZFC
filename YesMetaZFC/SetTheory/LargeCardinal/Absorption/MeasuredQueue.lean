import YesMetaZFC.SetTheory.LargeCardinal.Absorption.MeasuredDiagram
import YesMetaZFC.SetTheory.LargeCardinal.Absorption.QueueStep

section _merged_0_MeasuredRound
/-! # 一轮吸收的高层返回极限 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (hZFC : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l hZFC
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 对原来选定的低层返回枝执行完整高层复制。高层极限的低秩段
和返回图都与该轮原吸收的低层极限相同，正规测度随同一高层图进入极限。 -/
theorem nm_measured_round_l
    {ω a X R o T Q G E B d N W P v V W₀ η j π
      e U S₀ α l X₀ R₀ τ κ μ : M.Domain}
    (tree : It_tree_d Z ω a ω T Q G E) (copy : It_copyable_d Z ω a T Q G E)
    (root : Zc_model_d I ω a X R) (mx : Smem_d I a X R) (xt : M.TransitiveSet X)
    (ho : ∀ x, ¬ M.mem x o) (branch : It_branch_d ω T B) (cone : It_cone_d I ω B Q G d N W P)
    (mn : Smem_d I d N W) (nt : M.TransitiveSet N)
    (mv : Smem_d I v V W₀) (rankV : V_d I κ V)
    (ret : Smap_d I ω d v N V η) (oj : Rd_entry_d o j P) (square : It_comp_d j η π)
    (mt : Smem_d I e U S₀) (rankU : V_d I α U) (regU : M.IsRegularCardinal I α)
    (regκ : M.IsRegularCardinal I κ)
    (mp : Smem_d I l X₀ R₀) (pt : M.TransitiveSet X₀) (top : Smap_d I ω l e X₀ U τ)
    (k u : (smdl_structure_l I (R := R₀) mp.1.2.1).Domain)
    (measure : Nm_measure_d k u) (kκ : Rd_entry_d k.val κ τ) (uμ : Rd_entry_d u.val μ τ)
    (xV : Rd_entry_d X V τ) (rank : Vr_d X₀ k.val X) (cut : M.IsRestrictionOf I π τ X) :
    ∃ c Y S r, ∃ m : Smem_d I c Y S, M.TransitiveSet Y ∧ M.mem N Y ∧
      Smap_d I ω c e Y U r ∧ M.IsRestrictionOf I η r N ∧ Rd_entry_d N V r ∧
    ∃ i, Smap_d I ω l c X₀ Y i ∧ It_comp_d i r τ ∧ M.IsRestrictionOf I j i X ∧
    ∃ k₁ u₁ : (smdl_structure_l I (R := S) m.1.2.1).Domain,
      Rd_entry_d k₁.val κ r ∧ Rd_entry_d u₁.val μ r ∧ Vr_d Y k₁.val N ∧ Nm_measure_d k₁ u₁ := by
  let kp := ZF.modelsKP Z
  have hw := tree.omega
  have bo := (cone.domain o).mpr ⟨j,oj⟩
  have oc := tree.root o ho
  have leg := cone.elementary o j a X R oj oc mx.1
  obtain_dep ⟨π',eπ,old⟩ := it_comp_elementary_l Z leg ret
  have eq := old.unique_l Z.1 square
  subst π'
  obtain_dep ⟨C,cfn,cd,table⟩ := copy.collapse_table_l hZFC tree mx.1 mv eπ rankV regκ.isLimitOrdinal ho
  obtain_dep ⟨F,H,ff,fd,_,lowRows,hH,rootH,outside,highRows⟩ :=
    nm_branch_ranges_l hZFC tree root mx xt ho branch cone mv (v_transitive_l I rankV) ret oj square
      cfn cd table mt rankU regU regκ mp pt top k u measure kκ uμ xV rank cut
  have ut := v_transitive_l I rankU
  have present i A (ia : Rd_entry_d i A H) : ∃ c t, Nm_range_model_d Z ω e U A c t := by
    classical
    by_cases bi : M.mem i B
    · obtain_dep ⟨_,_,c,X,R,t,_,_,_,_,mx,xt,em,ra,_⟩ := (highRows i bi A ia).1
      exact_pack ⟨c,t,X,R,mx,xt,em,ra⟩
    · have eq := outside i A ia bi
      subst A
      obtain_dep ⟨id,ei,is⟩ := smap_identity_l I Z (c := e) (X := U) hw
      exact_pack ⟨e,id,U,S₀,mt,ut,ei,fun y => ⟨fun hy => ⟨y,(is y y).mpr ⟨hy,rfl⟩⟩,
        fun ⟨x,xy⟩ => ((is x y).mp xy).2 ▸ ((is x y).mp xy).1⟩⟩
  have incl i j A D (ij : Rd_entry_d i j T) (ia : Rd_entry_d i A H) (jd : Rd_entry_d j D H) :
      M.MemberSubset A D := by
    classical
    by_cases bj : M.mem j B
    · exact (highRows j bj D jd).2 i A ij ia
    · have eD := outside j D jd bj
      subst D
      obtain_dep ⟨_,_,_,_,_,_,ma,ra⟩ := present i A ia
      exact fun y hy => ((ra y).mp hy).elim fun _ xy => ma.1.1.output_mem_of_pairMember xy
  obtain_dep ⟨Q₁,G₁,P₁,diagram,back,read⟩ :=
    nm_range_diagram_l Z hw tree.diagram.order branch mt hH present incl
  obtain_dep ⟨A,oa⟩ := (hH.2.2 o).mp (branch.subset o bo)
  obtain_dep ⟨a₁,X₁,R₁,oq,model⟩ := diagram.model_l Z (branch.subset o bo)
  obtain ⟨r,or₀⟩ := (back.domain o).mp bo
  obtain_dep ⟨Y,S,my,yt,er,ra⟩ := read o A a₁ r oa oq or₀
  obtain_dep ⟨ex,ef⟩ := nm_range_return_unique_l Z hw my mp mt yt pt er top ra (rootH A oa)
  subst Y r
  obtain_dep ⟨ea,eR⟩ := smem_unique_l I Z.1 my mp
  subst a₁ S
  obtain_dep ⟨_,eid,_⟩ := smap_identity_l I Z (c := a) (X := X) hw
  obtain_dep ⟨_,source⟩ := (tree.sources o a oc).image_mem_l Z mx.1 mx xt eid
  have wP := pt X (top.1.1.input_mem_of_pairMember xV) ω source.omega_mem
  have ww := top.omega_l I Z hw pt ut mp mt wP
  obtain_dep ⟨_,S,full⟩ := ic_regular_model_l hZFC hw
    (ZF.v_ordinal_height_l Z rankU (hw.isOrdinal kp) (top.1.1.output_mem_of_pairMember ww)) regU rankU
  obtain_dep ⟨_,mt'⟩ := full.source.code
  obtain_dep ⟨_,es⟩ := smem_unique_l I Z.1 mt' mt
  subst S
  obtain_dep ⟨_,up⟩ := full.source.pull_l Z pt wP mp mt top wP (hw.isOrdinal kp) (fun _ h => h)
  have row i (hi : M.mem i B) :
      ∃ A A' d U S l f g s, Rd_entry_d i d Q₁ ∧ Smem_d I d U S ∧
        Rd_entry_d i l P ∧ Rd_entry_d i g P₁ ∧ Rd_entry_d A' V g ∧
        M.IsSetBijectionFromTo I s A A' ∧ It_comp_d l η f ∧ It_comp_d s g f := by
    obtain_dep ⟨A,ia⟩ := (hH.2.2 i).mp (branch.subset i hi)
    obtain_dep ⟨⟨h,Y,c,P₂,R₂,τ₂,_,_,ih,dy,mp₂,pt₂,em,rb,_,_,yv,restrict⟩,_⟩ := highRows i hi A ia
    obtain_dep ⟨c₁,_,_,ic₁,_⟩ := diagram.model_l Z (branch.subset i hi)
    obtain_dep ⟨g,ig⟩ := (back.domain i).mp hi
    obtain_dep ⟨P₃,R₃,mp₃,pt₃,em₃,rc⟩ := read i A c₁ g ia ic₁ ig
    obtain_dep ⟨eq,eg⟩ := nm_range_return_unique_l Z hw mp₃ mp₂ mt pt₃ pt₂ em₃ em rc rb
    subst P₃ g
    have eqc := (smem_unique_l I Z.1 mp₃ mp₂).1
    subst c₁
    obtain ⟨n,in₀⟩ := (cone.domain i).mp hi
    obtain_dep ⟨s,is⟩ := (cd i).mp (branch.subset i hi)
    obtain_dep ⟨a,A₀,R₄,ia₀,m₀⟩ := tree.diagram.model_l Z (branch.subset i hi)
    obtain_dep ⟨Y',b,W,cy,_,_,eh,f,_,nf,sf⟩ := lowRows i h s n a A₀ R₄ ih is in₀ ia₀ m₀
    have eq := dy.eq Z.1 eh.1.1.2.1
    subst Y'
    have exactLeg : It_comp_d s τ₂ f := ⟨sf.1,fun x y => (sf.2 x y).trans
      (exists_congr fun z => and_congr_right fun xz =>
        (restrict.2 z y).trans (and_iff_right (cy.function.bound_l xz).2))⟩
    exact_pack ⟨A₀,Y,c,P₂,R₂,n,f,τ₂,s,ic₁,mp₂,in₀,ig,yv,cy.bijection_l kp,nf,exactLeg⟩
  obtain_dep ⟨c,Y,S,r,m,yt,nY,er,tcut,NV,i,ei,tri,k₁,u₁,kr,ur,vr,nm⟩ :=
    ab_paired_limit_l Z hw diagram branch bo oq (it_source_mem_l Z mp up) mt mv mn nt cone ret
    back row mp pt k u rank measure or₀ xV kκ uμ
  have move x y (xy : Rd_entry_d x y j) : Rd_entry_d x y i := by
    obtain_dep ⟨z,_,yz⟩ := ret.1.1.2.2 y (leg.1.1.output_mem_of_pairMember xy)
    have xz := ((cut.2 x z).mp ((square.2 x z).mpr ⟨y,xy,yz⟩)).2
    obtain_dep ⟨w,xw,wz⟩ := (tri.2 x z).mp xz
    exact er.1.2 w y z wz ((tcut.2 y z).mp yz).2 ▸ xw
  have rootCut : M.IsRestrictionOf I j i X := ⟨leg.1.1.1.1,fun x y =>
    ⟨fun xy => ⟨leg.1.1.input_mem_of_pairMember xy,move x y xy⟩,fun ⟨hx,xy⟩ => by
      obtain_dep ⟨z,_,xz⟩ := leg.1.1.2.2 x hx
      exact ei.1.1.1.2 x z y (move x z xz) xy ▸ xz⟩⟩
  exact_pack ⟨c,Y,S,r,m,yt,nY,er,tcut,NV,i,ei,tri,rootCut,k₁,u₁,kr,ur,vr,nm⟩

end YesMetaZFC.SetTheory.LargeCardinal
end _merged_0_MeasuredRound

section _merged_1_MeasuredQueue
/-! # 实际吸收队列的测度后继 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (hZFC : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l hZFC
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 推进原队列并同步复制它实际选中的返回枝。新帧、旧滤子前缀和
原根嵌入都是原队列后继的见证，高层后继的秩段及返回图逐字等于该新帧。 -/
theorem Ab_queue_d.measured_step_l
    {Ω cV V W κ t E e B k D m d x cU U S α μ cP P R τ : M.Domain} {v : Fin 14 → M.Domain}
    (h : Ab_queue_d I Ω cV V v t E e B k D m d) (hΩ : M.IsOmega Ω)
    (target : Smem_d I cV V W) (rankV : V_d I κ V) (fx : Fn0_d Ω Ω x)
    (mt : Smem_d I cU U S) (rankU : V_d I α U) (regU : M.IsRegularCardinal I α)
    (regκ : M.IsRegularCardinal I κ)
    (mp : Smem_d I cP P R) (pt : M.TransitiveSet P) (top : Smap_d I Ω cP cU P U τ)
    (k₀ u₀ : (smdl_structure_l I (R := R) mp.1.2.1).Domain)
    (measure : Nm_measure_d k₀ u₀) (kκ : Rd_entry_d k₀.val κ τ) (uμ : Rd_entry_d u₀.val μ τ)
    (xV : Rd_entry_d (v 1) V τ) (rank : Vr_d P k₀.val (v 1))
    (cut : M.IsRestrictionOf I (v 3) τ (v 1)) :
    ∃ r : M.Domain, ∃ v' : Fin 14 → M.Domain, ∃ E' e' B' k' D' m' d' j K,
      Ab_queue_d I Ω cV V v' (v 7) E' e' B' k' D' m' d' ∧
      Ab_step_d I Ω v v' t E e B k D m d E' B' k' D' m' d' j K x ∧
      Rt_tuple_d (Fin.addCases (m := 14) (n := 8) v' (fun i => [v 7,E',e',B',k',D',m',d'].get i)) r ∧
    ∃ c' P' R' τ', ∃ mp' : Smem_d I c' P' R', M.TransitiveSet P' ∧ M.mem (v' 1) P' ∧
      Smap_d I Ω c' cU P' U τ' ∧ M.IsRestrictionOf I (v' 3) τ' (v' 1) ∧ Rd_entry_d (v' 1) V τ' ∧
    ∃ i, Smap_d I Ω cP c' P P' i ∧ It_comp_d i τ' τ ∧ M.IsRestrictionOf I j i (v 1) ∧
    ∃ k₁ u₁ : (smdl_structure_l I (R := R') mp'.1.2.1).Domain,
      Rd_entry_d k₁.val κ τ' ∧ Rd_entry_d u₁.val μ τ' ∧ Vr_d P' k₁.val (v' 1) ∧ Nm_measure_d k₁ u₁ := by
  obtain_dep ⟨r,v',E',e',B',k',D',m',d',j,K,next,step,tuple,round⟩ := h.step_l hZFC hΩ rankV target fx
  obtain_dep ⟨o,T,Q,G,E₀,B₀,F,empty,tree,copy,branch,cone,leg⟩ := round
  exact_pack ⟨r,v',E',e',B',k',D',m',d',j,K,next,step,tuple,
    nm_measured_round_l hZFC tree copy h.frame.theory h.frame.model h.frame.transitive empty branch cone
      next.frame.model next.frame.transitive target rankV next.frame.returns leg step.square
      mt rankU regU regκ mp pt top k₀ u₀ measure kκ uμ xV rank cut⟩

end YesMetaZFC.SetTheory.LargeCardinal
end _merged_1_MeasuredQueue
