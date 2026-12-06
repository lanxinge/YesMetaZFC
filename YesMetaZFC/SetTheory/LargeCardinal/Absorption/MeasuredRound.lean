import YesMetaZFC.SetTheory.LargeCardinal.Absorption.MeasuredDiagram

/-! # 一轮吸收的高层返回极限 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (hZFC : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l hZFC
local notation "I" => kp_pair_l (ZF.modelsKP Z)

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
  obtain ⟨π',eπ,old⟩ := it_comp_elementary_l Z leg ret
  have eq := old.unique_l Z.1 square
  subst π'
  obtain ⟨C,cfn,cd,table⟩ := copy.collapse_table_l hZFC tree mx.1 mv eπ rankV regκ.isLimitOrdinal ho
  obtain ⟨F,H,ff,fd,_,lowRows,hH,rootH,outside,highRows⟩ :=
    nm_branch_ranges_l hZFC tree root mx xt ho branch cone mv (v_transitive_l I rankV) ret oj square
      cfn cd table mt rankU regU regκ mp pt top k u measure kκ uμ xV rank cut
  have ut := v_transitive_l I rankU
  have present i A (ia : Rd_entry_d i A H) : ∃ c t, Nm_range_model_d Z ω e U A c t := by
    classical
    by_cases bi : M.mem i B
    · obtain ⟨_,_,c,X,R,t,_,_,_,_,mx,xt,em,ra,_⟩ := (highRows i bi A ia).1
      exact ⟨c,t,X,R,mx,xt,em,ra⟩
    · have eq := outside i A ia bi
      subst A
      obtain ⟨id,ei,is⟩ := smap_identity_l I Z (c := e) (X := U) hw
      exact ⟨e,id,U,S₀,mt,ut,ei,fun y => ⟨fun hy => ⟨y,(is y y).mpr ⟨hy,rfl⟩⟩,
        fun ⟨x,xy⟩ => ((is x y).mp xy).2 ▸ ((is x y).mp xy).1⟩⟩
  have incl i j A D (ij : Rd_entry_d i j T) (ia : Rd_entry_d i A H) (jd : Rd_entry_d j D H) :
      M.MemberSubset A D := by
    classical
    by_cases bj : M.mem j B
    · exact (highRows j bj D jd).2 i A ij ia
    · have eD := outside j D jd bj
      subst D
      obtain ⟨_,_,_,_,_,_,ma,ra⟩ := present i A ia
      exact fun y hy => ((ra y).mp hy).elim fun _ xy => ma.1.1.output_mem_of_pairMember xy
  obtain ⟨Q₁,G₁,P₁,diagram,back,read⟩ :=
    nm_range_diagram_l Z hw tree.diagram.order branch mt hH present incl
  obtain ⟨A,oa⟩ := (hH.2.2 o).mp (branch.subset o bo)
  obtain ⟨a₁,X₁,R₁,oq,model⟩ := diagram.model_l Z (branch.subset o bo)
  obtain ⟨r,or₀⟩ := (back.domain o).mp bo
  obtain ⟨Y,S,my,yt,er,ra⟩ := read o A a₁ r oa oq or₀
  obtain ⟨ex,ef⟩ := nm_range_return_unique_l Z hw my mp mt yt pt er top ra (rootH A oa)
  subst Y r
  obtain ⟨ea,eR⟩ := smem_unique_l I Z.1 my mp
  subst a₁ S
  obtain ⟨_,eid,_⟩ := smap_identity_l I Z (c := a) (X := X) hw
  obtain ⟨_,source⟩ := (tree.sources o a oc).image_mem_l Z mx.1 mx xt eid
  have wP := pt X (top.1.1.input_mem_of_pairMember xV) ω source.omega_mem
  have ww := top.omega_l I Z hw pt ut mp mt wP
  obtain ⟨_,S,full⟩ := ic_regular_model_l hZFC hw
    (ZF.v_ordinal_height_l Z rankU (hw.isOrdinal kp) (top.1.1.output_mem_of_pairMember ww)) regU rankU
  obtain ⟨_,mt'⟩ := full.source.code
  obtain ⟨_,es⟩ := smem_unique_l I Z.1 mt' mt
  subst S
  obtain ⟨_,up⟩ := full.source.pull_l Z pt wP mp mt top wP (hw.isOrdinal kp) (fun _ h => h)
  have row i (hi : M.mem i B) :
      ∃ A A' d U S l f g s, Rd_entry_d i d Q₁ ∧ Smem_d I d U S ∧
        Rd_entry_d i l P ∧ Rd_entry_d i g P₁ ∧ Rd_entry_d A' V g ∧
        M.IsSetBijectionFromTo I s A A' ∧ It_comp_d l η f ∧ It_comp_d s g f := by
    obtain ⟨A,ia⟩ := (hH.2.2 i).mp (branch.subset i hi)
    obtain ⟨⟨h,Y,c,P₂,R₂,τ₂,_,_,ih,dy,mp₂,pt₂,em,rb,_,_,yv,restrict⟩,_⟩ := highRows i hi A ia
    obtain ⟨c₁,_,_,ic₁,_⟩ := diagram.model_l Z (branch.subset i hi)
    obtain ⟨g,ig⟩ := (back.domain i).mp hi
    obtain ⟨P₃,R₃,mp₃,pt₃,em₃,rc⟩ := read i A c₁ g ia ic₁ ig
    obtain ⟨eq,eg⟩ := nm_range_return_unique_l Z hw mp₃ mp₂ mt pt₃ pt₂ em₃ em rc rb
    subst P₃ g
    have eqc := (smem_unique_l I Z.1 mp₃ mp₂).1
    subst c₁
    obtain ⟨n,in₀⟩ := (cone.domain i).mp hi
    obtain ⟨s,is⟩ := (cd i).mp (branch.subset i hi)
    obtain ⟨a,A₀,R₄,ia₀,m₀⟩ := tree.diagram.model_l Z (branch.subset i hi)
    obtain ⟨Y',b,W,cy,_,_,eh,f,_,nf,sf⟩ := lowRows i h s n a A₀ R₄ ih is in₀ ia₀ m₀
    have eq := dy.eq Z.1 eh.1.1.2.1
    subst Y'
    have exactLeg : It_comp_d s τ₂ f := ⟨sf.1,fun x y => (sf.2 x y).trans
      (exists_congr fun z => and_congr_right fun xz =>
        (restrict.2 z y).trans (and_iff_right (cy.function.bound_l xz).2))⟩
    exact ⟨A₀,Y,c,P₂,R₂,n,f,τ₂,s,ic₁,mp₂,in₀,ig,yv,cy.bijection_l kp,nf,exactLeg⟩
  obtain ⟨c,Y,S,r,m,yt,nY,er,tcut,NV,i,ei,tri,k₁,u₁,kr,ur,vr,nm⟩ :=
    ab_paired_limit_l Z hw diagram branch bo oq (it_source_mem_l Z mp up) mt mv mn nt cone ret
    back row mp pt k u rank measure or₀ xV kκ uμ
  have move x y (xy : Rd_entry_d x y j) : Rd_entry_d x y i := by
    obtain ⟨z,_,yz⟩ := ret.1.1.2.2 y (leg.1.1.output_mem_of_pairMember xy)
    have xz := ((cut.2 x z).mp ((square.2 x z).mpr ⟨y,xy,yz⟩)).2
    obtain ⟨w,xw,wz⟩ := (tri.2 x z).mp xz
    exact er.1.2 w y z wz ((tcut.2 y z).mp yz).2 ▸ xw
  have rootCut : M.IsRestrictionOf I j i X := ⟨leg.1.1.1.1,fun x y =>
    ⟨fun xy => ⟨leg.1.1.input_mem_of_pairMember xy,move x y xy⟩,fun ⟨hx,xy⟩ => by
      obtain ⟨z,_,xz⟩ := leg.1.1.2.2 x hx
      exact ei.1.1.1.2 x z y (move x z xz) xy ▸ xz⟩⟩
  exact ⟨c,Y,S,r,m,yt,nY,er,tcut,NV,i,ei,tri,rootCut,k₁,u₁,kr,ur,vr,nm⟩

end YesMetaZFC.SetTheory.LargeCardinal
