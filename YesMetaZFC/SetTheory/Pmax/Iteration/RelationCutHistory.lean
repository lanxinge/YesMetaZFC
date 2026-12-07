import YesMetaZFC.SetTheory.Pmax.Iteration.RelationGenericRecode
import YesMetaZFC.SetTheory.Pmax.Iteration.RelationUltrapowerSyntax
import YesMetaZFC.SetTheory.Pmax.Iteration.RelationCutDiagram

section _merged_0_RelationGivenRestriction
/-! # 给定大后继在遗传根标记上的精确限制 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Ideal LargeCardinal
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 给定大行已有的原滤子和后继箭头，小后继就是原目标中标记像的全部成员。
    比较在关系码上进行，因而包括原目标尚未证明良基的情形。 -/
theorem il_given_restriction_l {ω c N R d D S m κ P J H b₀ C₀ T₀ l₀ m₀ : M.Domain}
    (hw : M.IsOmega ω) (sub : Ssub_d I c d N R D S)
    (cut : ∀ x, M.mem x D ↔ Rd_entry_d x m R)
    (mN : M.mem m N) (κD : M.mem κ D) (pD : M.mem P D) (jD : M.mem J D)
    (kpD : (smdl_structure_l I (R := S) sub.target.2.1).Models KP)
    (kpN : (smdl_structure_l I (R := R) sub.source.2.1).Models KP)
    (budget : Il_budget_d (M := smdl_structure_l I (R := R) sub.source.2.1)
      ⟨κ,sub.subset κ κD⟩ ⟨m,mN⟩ ⟨P,sub.subset P pD⟩)
    (ideal : Id_ideal_d (M := smdl_structure_l I (R := R) sub.source.2.1)
      ⟨κ,sub.subset κ κD⟩ ⟨J,sub.subset J jD⟩)
    (thD : Sc_theory_d I ω D S) (thN : Sc_theory_d I ω N R)
    (uD : Sc_uniform_d I ω D S κ) (uN : Sc_uniform_d I ω N R κ)
    (archive : Il_succ_d I ω c N R κ J H b₀ C₀ T₀ l₀) (mm₀ : Rd_entry_d m m₀ l₀) :
    ∃ D₀ d₀ S₀ k₀, Ssub_d I b₀ d₀ C₀ T₀ D₀ S₀ ∧
      (∀ x, M.mem x D₀ ↔ Rd_entry_d x m₀ T₀) ∧
      Il_succ_d I ω d D S κ J H d₀ D₀ S₀ k₀ ∧
      ∀ x y, Rd_entry_d x y k₀ ↔ M.mem x D ∧ Rd_entry_d x y l₀ := by
  let K := smdl_structure_l I (R := R) sub.source.2.1
  have kn : M.mem κ N := sub.subset κ κD
  have jn : M.mem J N := sub.subset J jD
  have originalArrow := (archive.arrow_l Z).2
  obtain_dep ⟨q,E,t,A,U,b,G,p,C,T,l,ν,gen,power,pres,νb,νe,old⟩ := archive
  obtain_dep ⟨ft,bt,ot,ultra,us,original⟩ := il_rel_ultra_read_l Z hw sub.source kn kpN thN uN power
  obtain_dep ⟨E',t',A',_,_,_,_,qd,sd,qn,sn,coords,fn,rows,small,big,pd,od,pn,on,_,_,_,_,_,_,gset,down,next⟩ :=
    il_relation_successor_l Z hw sub cut mN κD pD jD kpD kpN budget ideal thD thN uD uN
  have genN : Generic_d K qn sn qn (fun x => M.mem x.val H) := by
    obtain_dep ⟨a,_,ha,hH,pa,_,_⟩ := il_pos_generic_read_l Z sub.source kpN kn jn gen
    have eq : a = qn := kpN.1.eq_of_same_members a qn (fun x => (pa x).trans (pn x).symm)
    exact ((il_pos_generic_iff_l Z sub.source ⟨κ,kn⟩ ⟨J,jn⟩ qn sn on).mp
      (show Il_pos_generic_d N R κ J qn.val H from (ha.symm.trans (congrArg Subtype.val eq)) ▸ gen)).2.2
  have hG := down H gen.2.1 genN
  obtain_dep ⟨hD,gD⟩ := (gset H).mp hG
  have code := (il_pos_generic_iff_l Z sub.target ⟨κ,κD⟩ ⟨J,jD⟩ qd sd od).mpr ⟨hD,pd,gD⟩
  obtain_dep ⟨_,U',ultra',us',F',G',a',b',p',q',B',C',T',V',j,k,l',m',su,lu,_,mm',square,
    D',d',S',point,sub',jb,je,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩ := next H hG
  have ex : Rf_ext_d I N R := fun a ha b hb eq => congrArg (fun x : K.Domain => x.val)
    (kpN.1.eq_of_same_members ⟨a,ha⟩ ⟨b,hb⟩ (fun x => eq x.val x.property))
  have bt' s x (sx : Rd_entry_d s x t') : Rd_entry_d x κ R := by
    obtain ⟨hs,rfl⟩ := (rows s x).mp sx
    exact (coords s).mp hs
  have ot' x (hx : Rd_entry_d x κ R) : ∃ s, Rd_entry_d s x t' :=
    ⟨x,(rows x x).mpr ⟨(coords x).mpr hx,rfl⟩⟩
  obtain_dep ⟨e,ee,ei⟩ := smap_identity_l I Z (X := N) (c := c) hw
  have eb : M.IsSetBijectionFromTo I e N N := ⟨ee.1,fun x hx => ⟨x,hx,(ei x x).mpr ⟨hx,rfl⟩⟩⟩
  have ek := (ei κ κ).mpr ⟨kn,rfl⟩
  have ft₀ := fn0_function_l (ZF.modelsKP Z) ft
  have ft₁ := fn0_function_l (ZF.modelsKP Z) fn
  obtain_dep ⟨w,wb,wo,wc⟩ := il_coordinate_map_l Z hw sub.source sub.source ee eb ek ft₀ bt ot coords
  have chart s s' x x' (ss : Rd_entry_d s s' w) (sx : Rd_entry_d s x t) (sx' : Rd_entry_d s' x' t') :
      Rd_entry_d x x' e := ((rows s' x').mp sx').2 ▸ wc s x s' sx ss
  have same : Il_filter_recode_d w U U' := il_trace_filter_iso_l Z hw sub.source sub.source ee eb ft₀ ft₁ wb chart
    gen.2.1 gen.2.1 (fun x y xy => ((ei x y).mp xy).2 ▸ Iff.rfl) us us'
  obtain_dep ⟨_,h,_,hb,he,_,_,comm⟩ := il_rel_ult_iso_l Z hw sub.source sub.source ee eb ek ex ft fn
    bt bt' ot ot' wb wo chart ultra.base ultra'.base same original lu
  obtain_dep ⟨i,ib,iv⟩ := ZF.exists_inverseBijectionWithPairs Z I hb
  have ie := smap_of_iso_l I Z hw lu.model.code original.model.code ib (fun x y u v xu yv =>
    (he.relation_l I Z hw original.model.code lu.model.code ((iv x u).mp xu) ((iv y v).mp yv)).symm)
  obtain_dep ⟨f,fe,fg⟩ := smap_comp_l I Z ie νe
  have fb : M.IsSetBijectionFromTo I f C' C₀ := ⟨fe.1,fun y hy => by
    obtain_dep ⟨z,hz,zy⟩ := νb.2 y hy
    obtain_dep ⟨x,hx,xz⟩ := ib.2 z hz
    exact ⟨x,hx,(fg x y).mpr ⟨hx,z,xz,zy⟩⟩⟩
  have sq x a b (xa : Rd_entry_d x a l') (xb : Rd_entry_d x b l₀) : Rd_entry_d a b f := by
    obtain_dep ⟨z,xz,zb⟩ := (old.2 x b).mp xb
    have xn := lu.elementary.1.1.input_mem_of_pairMember xa
    exact (fg a b).mpr ⟨lu.elementary.1.1.output_mem_of_pairMember xa,z,
      (iv a z).mpr (comm x x z a ((ei x x).mpr ⟨xn,rfl⟩) xz xa),zb⟩
  have mark := sq m m' m₀ mm' mm₀
  obtain_dep ⟨D₀,d₀,S₀,sub₀,cut₀⟩ := il_cut_exists_l Z pres (m := m₀) (by
    obtain_dep ⟨x,hx⟩ := sub'.target.2.1
    obtain_dep ⟨y,_,xy⟩ := fe.1.1.2.2 x (sub'.subset x hx)
    exact ⟨y,(fe.relation_l I Z hw lu.model.code pres xy mark).mp ((point x).mp hx)⟩)
  have jC : M.IsSetFunctionFromTo I j B' C' := ⟨jb.1.1.1,jb.1.1.2.1,fun x hx => by
    obtain_dep ⟨y,hy,xy⟩ := jb.1.1.2.2 x hx
    exact ⟨y,sub'.subset y hy,xy⟩⟩
  obtain_dep ⟨v,vf,vg⟩ := ZF.exists_compositionFunction Z I jC fe.1.1
  have target {x y} (xy : Rd_entry_d x y v) : M.mem y D₀ := by
    obtain_dep ⟨_,z,xz,zy⟩ := (vg x y).mp xy
    exact (cut₀ y).mpr ((fe.relation_l I Z hw lu.model.code pres zy mark).mp
      ((point z).mp (jb.1.1.output_mem_of_pairMember xz)))
  have vf' : M.IsSetFunctionFromTo I v B' D₀ := ⟨vf.1,vf.2.1,fun x hx => by
    obtain_dep ⟨y,_,xy⟩ := vf.2.2 x hx
    exact ⟨y,target xy,xy⟩⟩
  have vb : M.IsSetBijectionFromTo I v B' D₀ := ⟨⟨vf',fun x y z xz yz => by
    obtain_dep ⟨_,a,xa,az⟩ := (vg x z).mp xz
    obtain_dep ⟨_,b,yb,bz⟩ := (vg y z).mp yz
    exact jb.1.2 x y a xa (fb.1.2 a b z az bz ▸ yb)⟩,fun y hy => by
    obtain_dep ⟨z,hz,zy⟩ := fb.2 y (sub₀.subset y hy)
    have zd := (point z).mpr ((fe.relation_l I Z hw lu.model.code pres zy mark).mpr ((cut₀ y).mp hy))
    obtain_dep ⟨x,hx,xz⟩ := jb.2 z zd
    exact ⟨x,hx,(vg x y).mpr ⟨hx,z,xz,zy⟩⟩⟩
  have ve := smap_of_iso_l I Z hw su.model.code sub₀.target vb (fun x y u v₀ xu yv => by
    obtain_dep ⟨_,a,xa,au⟩ := (vg x u).mp xu
    obtain_dep ⟨_,b,yb,bv⟩ := (vg y v₀).mp yv
    exact (je.relation_l I Z hw su.model.code sub'.target xa yb).trans
      (((sub'.relation a b).trans ((and_iff_right (jb.1.1.output_mem_of_pairMember xa)).trans
        (and_iff_right (jb.1.1.output_mem_of_pairMember yb)))).trans
      ((fe.relation_l I Z hw lu.model.code pres au bv).trans
        (((sub₀.relation u v₀).trans ((and_iff_right (target xu)).trans (and_iff_right (target yv)))).symm))))
  obtain_dep ⟨k₀,ke,kg⟩ := smap_comp_l I Z su.elementary ve
  obtain_dep ⟨fs,scope⟩ := il_cut_coordinates_l Z sub mN κD cut budget.1 coords rows fn
  have bd s x (sx : Rd_entry_d s x t') : Rd_entry_d x κ S := by
    obtain ⟨hs,rfl⟩ := (rows s x).mp sx
    exact scope s hs
  have onto x (hx : Rd_entry_d x κ S) : ∃ s, Rd_entry_d s x t' :=
    ot' x ((sub.relation x κ).mp hx).2.2
  have traces A : M.mem A U' ↔ ∃ x, M.mem x H ∧ Rt_trace_d I E' t' S x A := by
    refine (us' A).trans (exists_congr fun x => and_congr_right fun hx => forall_congr' fun s => ?_)
    apply iff_congr Iff.rfl
    apply and_congr_right
    intro _
    exact exists_congr fun y => and_congr_right fun sy => ((sub.relation y x).trans
      ((and_iff_right (fs.bound_l sy).2).trans (and_iff_right (hD x hx)))).symm
  have pwr := su.archive_l Z kpD fs bd onto small ultra' traces
  have comp : It_comp_d k v k₀ := ⟨ke.1.1.1.1,fun x y => (kg x y).trans
    ⟨And.right,fun ⟨z,xz,zy⟩ => ⟨su.elementary.1.1.input_mem_of_pairMember xz,z,xz,zy⟩⟩⟩
  refine_pack ⟨D₀,d₀,S₀,k₀,sub₀,cut₀,⟨qd.val,E',t',A',U',a',F',p',B',T',k,v,code,pwr,sub₀.target,vb,ve,comp⟩,?_⟩
  intro x y
  have images {y} (xd : M.mem x D) (xy : Rd_entry_d x y l₀) : Rd_entry_d x y k₀ := by
    obtain_dep ⟨u,_,xu⟩ := su.elementary.1.1.2.2 x xd
    obtain_dep ⟨w,_,xw⟩ := lu.elementary.1.1.2.2 x (sub.subset x xd)
    exact (kg x y).mpr ⟨xd,u,xu,(vg u y).mpr ⟨su.elementary.1.1.output_mem_of_pairMember xu,w,
      square x u w xu xw,sq x w y xw xy⟩⟩
  refine ⟨fun xy => ?_,fun ⟨xd,xy⟩ => images xd xy⟩
  have xd := ke.1.1.input_mem_of_pairMember xy
  obtain_dep ⟨z,_,xz⟩ := originalArrow.1.1.2.2 x (sub.subset x xd)
  exact ⟨xd,ke.1.1.1.2 x z y (images xd xz) xy ▸ xz⟩

end YesMetaZFC.SetTheory.Pmax
end _merged_0_RelationGivenRestriction

section _merged_1_RelationCutHistory
/-! # 同一原滤子表上的全长遗传根截面历史 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Ideal LargeCardinal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "kp" => ZF.modelsKP Z
local_alias "I" => kp_pair_l kp

/-- 给定大模型的实际迭代史及可作截面的根，构造保留所有原滤子的全长小史。
    所有临界点、理想和标记沿原大图移动，后继与极限均使用同一份限制图。 -/
theorem il_cut_history_l {ω α T Q G z c N R D S d m κ P J H : M.Domain}
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (diag : It_diagram_d I ω α T Q G)
    (linear : ∀ i j, M.mem j α → M.mem i j → Rd_entry_d i j T) (hz : ∀ x, ¬ M.mem x z)
    (root : Rd_entry_d z c Q) (base : Ssub_d I c d N R D S)
    (cut : ∀ x, M.mem x D ↔ Rd_entry_d x m R) (hm : M.mem m N)
    (kD : M.mem κ D) (pD : M.mem P D) (jD : M.mem J D)
    (kpD : (smdl_structure_l I (R := S) base.target.2.1).Models KP)
    (kpN : (smdl_structure_l I (R := R) base.source.2.1).Models KP)
    (budget : Il_budget_d (M := smdl_structure_l I (R := R) base.source.2.1)
      ⟨κ,base.subset κ kD⟩ ⟨m,hm⟩ ⟨P,base.subset P pD⟩)
    (ideal : Id_ideal_d (M := smdl_structure_l I (R := R) base.source.2.1)
      ⟨κ,base.subset κ kD⟩ ⟨J,base.subset J jD⟩)
    (thD : Sc_theory_d I ω D S) (thN : Sc_theory_d I ω N R)
    (uD : Sc_uniform_d I ω D S κ) (uN : Sc_uniform_d I ω N R κ)
    (steps : Il_input_successors_d Z ω α Q G z κ J H) (limits : Il_input_limits_d Z α Q G) :
    ∃ C K, Il_cut_rows_d I α Q G z m C ∧ It_diagram_d I ω α T C K ∧ Rd_entry_d z d C ∧
      Il_input_successors_d Z ω α C K z κ J H ∧ Il_input_limits_d Z α C K ∧
      ∀ i j f l a X V, It_map_d G i j f → It_map_d K i j l → Rd_entry_d i a C → Smdl_d I a X V →
        ∀ x y, Rd_entry_d x y l ↔ M.mem x X ∧ Rd_entry_d x y f := by
  have nonempty : ∃ x, Rd_entry_d x m R := ⟨κ,(cut κ).mp kD⟩
  have exD : Rf_ext_d I D S := fun x hx y hy eq => congrArg Subtype.val
    (kpD.1.eq_of_same_members ⟨x,hx⟩ ⟨y,hy⟩ (fun z => eq z.val z.property))
  have exN : Rf_ext_d I N R := fun x hx y hy eq => congrArg Subtype.val
    (kpN.1.eq_of_same_members ⟨x,hx⟩ ⟨y,hy⟩ (fun z => eq z.val z.property))
  obtain_dep ⟨C,K,rows,small,lim,graph⟩ := il_cut_diagram_l CM wf hw diag linear hz root base.source exN hm budget.1 nonempty limits
  have zα := (diag.model_domain z).mpr ⟨c,root⟩
  have start : Rd_entry_d z d C := by
    obtain_dep ⟨a,za⟩ := (rows.domain z).mp zα
    obtain_dep ⟨f,zf⟩ := diag.map_l Z (diag.order.refl z zα)
    have f₀ := diag.elementary z z f c N R c N R zf root root base.source base.source
    obtain_dep ⟨w,_,mw⟩ := f₀.1.1.2.2 m hm
    have mm : Rd_entry_d m m f := (diag.identity z f zf m w mw) ▸ mw
    obtain_dep ⟨X,V,sub,cut'⟩ := rows.read z c N R f m a root base.source zf mm za
    exact (base.cut_unique_l Z sub cut cut').symm ▸ za
  refine_pack ⟨C,K,rows,small,start,⟨steps.1,?_⟩,lim,graph⟩
  intro i k hi ik
  obtain_dep ⟨u,iu,archive⟩ := steps.2 i k hi ik
  refine ⟨u,iu,?_⟩
  intro p ζ J' a X U b Y V l zp kζ jJ ka mX ib mY kl
  have hk := (small.model_domain k).mpr ⟨a,ka⟩
  obtain_dep ⟨n,N',R',kn,pre⟩ := diag.model_l Z hk
  obtain_dep ⟨e,B,W,ie,dst⟩ := diag.model_l Z hi
  obtain_dep ⟨q,zq⟩ := diag.map_l Z (small.map_bound_l Z zp)
  obtain_dep ⟨g,kg⟩ := diag.map_l Z (small.map_bound_l Z kl)
  have qN := diag.elementary z k q c N R n N' R' zq root kn base.source pre
  have pX := small.elementary z k p d D S a X U zp start ka base.target mX
  have lift x y := graph z k q p d D S zq zp start base.target x y
  have kq := (lift κ ζ).mp kζ |>.2
  have jq := (lift J J').mp jJ |>.2
  obtain_dep ⟨m',m'N,mm⟩ := qN.1.1.2.2 m hm
  obtain_dep ⟨P',_,pp⟩ := qN.1.1.2.2 P (base.subset P pD)
  obtain_dep ⟨D',S',left,cx⟩ := rows.read k n N' R' q m' a kn pre zq mm ka
  obtain_dep ⟨eD,eS⟩ := smdl_unique_l I mX left.target
  subst D' S'
  have exX := pX.extensional_l Z hw base.target mX exD
  have exN' := qN.extensional_l Z hw base.source pre exN
  have kpX := pX.native_models_l Z hw base.target mX kpD
  have kpN' := qN.native_models_l Z hw base.source pre kpN
  have θX := thD.map_l I Z hw base.target mX pX
  have θN := thN.map_l I Z hw base.source pre qN
  have uX := il_uniform_image_l Z hw base.target mX exD exX pX kζ uD
  have uN' := il_uniform_image_l Z hw base.source pre exN exN' qN kq uN
  have bd := il_native_budget_image_l Z hw base.source pre exN qN ⟨κ,base.subset κ kD⟩ ⟨m,hm⟩
    ⟨P,base.subset P pD⟩ kq mm pp budget
  have id' := il_native_ideal_image_l Z hw base.source pre qN kq jq ideal
  have pX' := (cx P').mpr bd.2.2.1
  have ζX := pX.1.1.output_mem_of_pairMember kζ
  have JX := pX.1.1.output_mem_of_pairMember jJ
  have gN := diag.elementary k i g n N' R' e B W kg kn ie pre dst
  obtain_dep ⟨m₀,_,mg⟩ := gN.1.1.2.2 m' m'N
  obtain ⟨q₀,zq₀⟩ := il_root_map_l Z diag linear hz zα hi
  have at_end := diag.comp z k i q g q₀ zq kg zq₀ m m' m₀ mm mg
  obtain_dep ⟨Y',V',right,cy⟩ := rows.read i e B W q₀ m₀ b ie dst zq₀ at_end ib
  have bigStep := archive q ζ J' n N' R' e B W g zq kq jq kn pre ie dst kg
  obtain_dep ⟨F,b',W',l',made,point,out,read⟩ := il_given_restriction_l Z hw left cx m'N ζX pX' JX
    kpX kpN' bd id' θX θN uX uN' bigStep mg
  have eb := made.cut_unique_l Z right point cy
  subst b'
  obtain_dep ⟨eF,eW⟩ := smdl_unique_l I made.target mY
  subst F W'
  have actual := small.elementary k i l a X U b Y V kl ka ib mX mY
  have same := actual.1.1.1.1.eq_of_pairMember_iff Z.1 (out.arrow_l Z).2.1.1.1.1 (fun x y =>
    (graph k i g l a X U kg kl ka mX x y).trans (read x y).symm)
  exact same.symm ▸ out

end YesMetaZFC.SetTheory.Pmax
end _merged_1_RelationCutHistory
