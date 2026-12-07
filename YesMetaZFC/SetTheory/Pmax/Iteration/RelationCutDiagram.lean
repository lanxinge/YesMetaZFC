import YesMetaZFC.SetTheory.Pmax.Iteration.RelationOrdinalHistory
import YesMetaZFC.Model.SetTheory.Embedding.RelationRestriction

section _merged_0_RelationCutRows
/-! # 沿整条原迭代收集根标记的成员截面 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}}

variable (kp : M.Models KP) in
private set_predicate Il_cut_row_d / il_cut_row_m (Q G z H i d) in M using (kp_pair_l kp), kp.1 :=
  ⟪∃ c N R p m D S, rd_entry0_sat_l(i,c,Q) ∧ It_map_d(G,z,i,p) ∧ rd_entry0_sat_l(H,m,p) ∧
    ssub_sat_l(c,d,N,R,D,S) ∧ ∀ x, x ∈ D ↔ rd_entry0_sat_l(x,m,R)⟫

/-- 模型表沿原根箭头固定标记。读取任意行时恢复其完整诱导关系及全部成员。 -/
structure Il_cut_rows_d (I : kpair_convention_l.Interpretation M) (α Q G z H C : M.Domain) : Prop where
  models : M.IsSetFunction I C
  domain : M.IsDomainOf I α C
  read : ∀ i c N R f m d, Rd_entry_d i c Q → Smdl_d I c N R → It_map_d G z i f → Rd_entry_d H m f →
    Rd_entry_d i d C → ∃ D S, Ssub_d I c d N R D S ∧ ∀ x, M.mem x D ↔ Rd_entry_d x m R

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "kp" => ZF.modelsKP Z
local_alias "I" => kp_pair_l kp

/-- 原史的每个根箭头给出实际的标记像。一次替换收集全长小行表，即使原史末端不良基。 -/
theorem il_cut_rows_l {ω α T Q G z c N R H : M.Domain} (hw : M.IsOmega ω)
    (diag : It_diagram_d I ω α T Q G) (linear : ∀ i j, M.mem j α → M.mem i j → Rd_entry_d i j T)
    (hz : ∀ x, ¬ M.mem x z) (root : Rd_entry_d z c Q) (src : Smdl_d I c N R)
    (nonempty : ∃ x, Rd_entry_d x H R) : ∃ C, Il_cut_rows_d I α Q G z H C := by
  let ρ : Env M 4 := ⟨fun i => [Q,G,z,H].get i,fun _ => H⟩
  let φ : BinarySchema 4 := {code := closedₛ il_cut_row_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 1) .newest}
  have sat i d : φ.denote ρ i d ↔ Il_cut_row_d kp Q G z H i d := readₛ il_cut_row_sat_l kp ..
  have zα := (diag.model_domain z).mpr ⟨c,root⟩
  have total i (hi : M.mem i α) : ∃ d, φ.denote ρ i d := by
    obtain_dep ⟨b,B,W,ib,dst⟩ := diag.model_l Z hi
    obtain_dep ⟨f,zf⟩ := il_root_map_l Z diag linear hz zα hi
    have ef := diag.elementary z i f c N R b B W zf root ib src dst
    obtain_dep ⟨x,xH⟩ := nonempty
    have factors := src.2.2.2 x H xH
    obtain_dep ⟨m,_,hm⟩ := ef.1.1.2.2 H factors.2
    obtain_dep ⟨y,_,xy⟩ := ef.1.1.2.2 x factors.1
    have ym := (ef.relation_l I Z hw src dst xy hm).mp xH
    obtain_dep ⟨D,d,S,sub,cut⟩ := il_cut_exists_l Z dst ⟨y,ym⟩
    exact ⟨d,(sat i d).mpr ⟨b,B,W,f,m,D,S,ib,zf,hm,sub,cut⟩⟩
  obtain_dep ⟨W,bound⟩ := ZF.collection_exists_d Z φ ρ α total
  obtain_dep ⟨C,fn,read⟩ := ZFC.uniformize_formula_l I CM φ ρ (X := α) (Y := W) bound
  refine ⟨C,fn.1,fn.2.1,fun i b B V f m d ib dst zf hm id => ?_⟩
  obtain_dep ⟨b',B',V',p,m',D,S,ib',zp,hm',sub,cut⟩ := (sat i d).mp (read i d id)
  have eb := diag.model_function.2 i b' b ib' ib
  subst b'
  obtain_dep ⟨eB,eV⟩ := smdl_unique_l I sub.source dst
  subst B' V'
  rw [diag.map_unique_l Z zp zf] at hm'
  have em := (diag.elementary z i f c N R b B V zf root ib src dst).1.1.1.2 H m' m hm' hm
  exact ⟨D,S,sub,em ▸ cut⟩

/-- 过渡箭头送标记像到下一标记像；这是原迭代图的复合律。 -/
theorem il_cut_marker_comm_l (Z₀ : M.Models ZF) {ω α T Q G z H i j f g h x y w : M.Domain}
    (diag : It_diagram_d (kp_pair_l (ZF.modelsKP Z₀)) ω α T Q G)
    (zi : It_map_d G z i f) (zj : It_map_d G z j g) (ij : It_map_d G i j h)
    (hx : Rd_entry_d H x f) (hy : Rd_entry_d H y g) (xw : Rd_entry_d x w h) : w = y := by
  obtain_dep ⟨c,N,R,zc,src⟩ := diag.model_l Z₀ (diag.order.bound z j (diag.map_bound_l Z₀ zj)).1
  obtain_dep ⟨d,D,S,jd,dst⟩ := diag.model_l Z₀ (diag.order.bound z j (diag.map_bound_l Z₀ zj)).2
  exact (diag.elementary z j g c N R d D S zj zc jd src dst).1.1.1.2 H w y
    (diag.comp z i j f h g zi ij zj H x w hx xw) hy

end YesMetaZFC.SetTheory.Pmax
end _merged_0_RelationCutRows

section _merged_1_RelationCutDiagram
/-! # 原迭代的截面图及极限覆盖 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}}

variable (kp : M.Models KP) in
private set_predicate Il_cut_edge_d / il_cut_edge_m (ω C G r l) in M using (kp_pair_l kp), kp.1 :=
  ⟪∃ i j f c d X R Y S, kpair0_sat_l(r,i,j) ∧ rd_entry0_sat_l(r,f,G) ∧ rd_entry0_sat_l(i,c,C) ∧ rd_entry0_sat_l(j,d,C) ∧
    Smdl_d(c,X,R) ∧ Smdl_d(d,Y,S) ∧ smap_sat_l(ω,c,d,X,Y,l) ∧
    ∀ x y, rd_entry0_sat_l(x,y,l) ↔ x ∈ X ∧ rd_entry0_sat_l(x,y,f)⟫

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "kp" => ZF.modelsKP Z
local_alias "I" => kp_pair_l kp

/-- 在同一阶段集和原边索引上收集实际限制图。恒等、复合和极限生成沿原边读取。 -/
theorem il_cut_diagram_l {ω α T Q G z c N R H : M.Domain}
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (diag : It_diagram_d I ω α T Q G)
    (linear : ∀ i j, M.mem j α → M.mem i j → Rd_entry_d i j T) (hz : ∀ x, ¬ M.mem x z)
    (root : Rd_entry_d z c Q) (src : Smdl_d I c N R) (ex : Rf_ext_d I N R)
    (hn : M.mem H N) (trans : (smdl_structure_l I (R := R) src.2.1).TransitiveSet ⟨H,hn⟩)
    (nonempty : ∃ x, Rd_entry_d x H R) (limits : Il_input_limits_d Z α Q G) :
    ∃ C K, Il_cut_rows_d I α Q G z H C ∧ It_diagram_d I ω α T C K ∧ Il_input_limits_d Z α C K ∧
      ∀ i j f l d D S, It_map_d G i j f → It_map_d K i j l → Rd_entry_d i d C → Smdl_d I d D S →
        ∀ x y, Rd_entry_d x y l ↔ M.mem x D ∧ Rd_entry_d x y f := by
  obtain_dep ⟨C,rows⟩ := il_cut_rows_l CM hw diag linear hz root src nonempty
  have zα := (diag.model_domain z).mpr ⟨c,root⟩
  have atrow {i b B W f m : M.Domain} (ib : Rd_entry_d i b Q) (dst : Smdl_d I b B W)
      (zf : It_map_d G z i f) (hm : Rd_entry_d H m f) :
      (smdl_structure_l I (R := W) dst.2.1).TransitiveSet
        ⟨m,(diag.elementary z i f c N R b B W zf root ib src dst).1.1.output_mem_of_pairMember hm⟩ ∧
      Rf_ext_d I B W := by
    have f₀ := diag.elementary z i f c N R b B W zf root ib src dst
    let a : (smdl_structure_l I (R := R) src.2.1).Domain := ⟨H,hn⟩
    let u : (smdl_structure_l I (R := W) dst.2.1).Domain := ⟨m,f₀.1.1.output_mem_of_pairMember hm⟩
    let ρ : Env _ 1 := ⟨fun _ => a,fun _ => a⟩
    let η : Env _ 1 := ⟨fun _ => u,fun _ => u⟩
    have tr := smap_source_l I Z hw src dst f₀ (Formula.isTransitive .newest)
      (by simp -implicitDefEqProofs [Formula.isTransitive,Definitional.Formula.FreeClosed]) ρ η (fun _ => hm)
    exact ⟨(Formula.satisfies_isTransitive_iff η .newest).mp
      (tr.mp ((Formula.satisfies_isTransitive_iff ρ .newest).mpr trans)),f₀.extensional_l Z hw src dst ex⟩
  let ρ : Env M 4 := ⟨fun i => [ω,C,G,z].get i,fun _ => H⟩
  let φ : BinarySchema 4 := {code := closedₛ il_cut_edge_m (.bound 2) (.bound 3) (.bound 4) (.bound 1) .newest}
  have sat r l : φ.denote ρ r l ↔ Il_cut_edge_d kp ω C G r l := readₛ il_cut_edge_sat_l kp ..
  have total r (rt : M.mem r T) : ∃ l, φ.denote ρ r l := by
    obtain_dep ⟨i,j,ij⟩ := diag.order.relation r rt
    obtain_dep ⟨hi,hj⟩ := diag.order.bound i j ⟨r,ij,rt⟩
    obtain_dep ⟨f,rf⟩ := (diag.map_domain r).mp rt
    obtain_dep ⟨b,B,W,ib,old⟩ := diag.model_l Z hi
    obtain_dep ⟨e,E,V,je,new⟩ := diag.model_l Z hj
    obtain_dep ⟨p,zp⟩ := il_root_map_l Z diag linear hz zα hi
    obtain_dep ⟨q,zq⟩ := il_root_map_l Z diag linear hz zα hj
    obtain_dep ⟨m,_,hm⟩ := (diag.elementary z i p c N R b B W zp root ib src old).1.1.2.2 H hn
    obtain_dep ⟨n,_,hn₀⟩ := (diag.elementary z j q c N R e E V zq root je src new).1.1.2.2 H hn
    obtain_dep ⟨b',ib'⟩ := (rows.domain i).mp hi
    obtain_dep ⟨e',je'⟩ := (rows.domain j).mp hj
    obtain_dep ⟨D,S,left,cx⟩ := rows.read i b B W p m b' ib old zp hm ib'
    obtain_dep ⟨F,U,right,cy⟩ := rows.read j e E V q n e' je new zq hn₀ je'
    have map := diag.elementary i j f b B W e E V ⟨r,ij,rf⟩ ib je old new
    obtain_dep ⟨w,_,mw⟩ := map.1.1.2.2 m
      ((diag.elementary z i p c N R b B W zp root ib src old).1.1.output_mem_of_pairMember hm)
    have eq := il_cut_marker_comm_l Z diag zp zq ⟨r,ij,rf⟩ hm hn₀ mw
    have mark : Rd_entry_d m n f := eq ▸ mw
    obtain_dep ⟨tx,ext⟩ := atrow ib old zp hm
    obtain_dep ⟨ty,ext'⟩ := atrow je new zq hn₀
    obtain_dep ⟨l,le,lg⟩ := map.cut_restrict_l Z wf hw left right mark cx cy tx ty ext ext'
    exact ⟨l,(sat r l).mpr ⟨i,j,f,b',e',D,S,F,U,ij,rf,ib',je',left.target,right.target,le,lg⟩⟩
  obtain_dep ⟨U,collect⟩ := ZF.collection_exists_d Z φ ρ T total
  obtain_dep ⟨K,fn,read⟩ := ZFC.uniformize_formula_l I CM φ ρ (X := T) (Y := U) collect
  have models i d (id : Rd_entry_d i d C) : ∃ D S, Smdl_d I d D S := by
    have hi := (rows.domain i).mpr ⟨d,id⟩
    obtain_dep ⟨b,B,W,ib,old⟩ := diag.model_l Z hi
    obtain_dep ⟨f,zf⟩ := il_root_map_l Z diag linear hz zα hi
    obtain_dep ⟨m,_,hm⟩ := (diag.elementary z i f c N R b B W zf root ib src old).1.1.2.2 H hn
    obtain_dep ⟨D,S,sub,_⟩ := rows.read i b B W f m d ib old zf hm id
    exact ⟨D,S,sub.target⟩
  have decoded {i j l : M.Domain} (edge : It_map_d K i j l) :
      ∃ f a b X R' Y S, It_map_d G i j f ∧ Rd_entry_d i a C ∧ Rd_entry_d j b C ∧
        Smdl_d I a X R' ∧ Smdl_d I b Y S ∧ Smap_d I ω a b X Y l ∧
        ∀ x y, Rd_entry_d x y l ↔ M.mem x X ∧ Rd_entry_d x y f := by
    obtain_dep ⟨r,ij,rl⟩ := edge
    obtain_dep ⟨i',j',f,a,b,X,R',Y,S,p,rf,ia,jb,left,right,h,g⟩ := (sat r l).mp (read r l rl)
    obtain_dep ⟨ei,ej⟩ := kpair_injective_l M p ij
    subst i' j'
    exact_pack ⟨f,a,b,X,R',Y,S,⟨r,ij,rf⟩,ia,jb,left,right,h,g⟩
  have graph i j f l d D S (edge : It_map_d G i j f) (leg : It_map_d K i j l)
      (id : Rd_entry_d i d C) (m : Smdl_d I d D S) :
      ∀ x y, Rd_entry_d x y l ↔ M.mem x D ∧ Rd_entry_d x y f := by
    obtain_dep ⟨f',a,b,X,R',Y,V,edge',ia,jb,left,right,em,g⟩ := decoded leg
    rw [rows.models.2 i a d ia id] at left
    obtain_dep ⟨eX,_⟩ := smdl_unique_l I left m
    rw [eX,diag.map_unique_l Z edge' edge] at g
    exact g
  have small : It_diagram_d I ω α T C K := by
    refine_pack ⟨diag.order,rows.models,rows.domain,models,fn.1,fn.2.1,?_,?_,?_⟩
    · intro i j l a X R' b Y S edge ia jb mx my
      obtain_dep ⟨_,a',b',X',R'',Y',S',_,ia',jb',left,right,em,_⟩ := decoded edge
      have ea := rows.models.2 i a' a ia' ia
      have eb := rows.models.2 j b' b jb' jb
      subst a' b'
      obtain_dep ⟨ex,_⟩ := smdl_unique_l I left mx
      obtain_dep ⟨ey,_⟩ := smdl_unique_l I right my
      exact ex ▸ ey ▸ em
    · intro i l il x y xy
      obtain_dep ⟨f,_,_,_,_,_,_,ii,_,_,_,_,_,g⟩ := decoded il
      exact diag.identity i f ii x y ((g x y).mp xy).2
    · intro i j k f g h ij jk ik x y z₀ xy yz
      obtain_dep ⟨f',a,b,X,R',Y,S,ij',ia,jb,mx,my,_,fread⟩ := decoded ij
      obtain_dep ⟨g',_,_,_,_,_,_,jk',_,_,_,_,_,gread⟩ := decoded jk
      obtain_dep ⟨h',_,_,_,_,_,_,ik',_,_,_,_,_,_⟩ := decoded ik
      obtain_dep ⟨hx,xy'⟩ := (fread x y).mp xy
      exact (graph i k h' h a X R' ik' ik ia mx x z₀).mpr
        ⟨hx,diag.comp i j k f' g' h' ij' jk' ik' x y z₀ xy' ((gread y z₀).mp yz).2⟩
  refine_pack ⟨C,K,rows,small,?_,graph⟩
  intro i a X S hi li ia mx y hy
  obtain_dep ⟨b,B,W,ib,dst⟩ := diag.model_l Z hi
  obtain_dep ⟨q,zq⟩ := il_root_map_l Z diag linear hz zα hi
  obtain_dep ⟨n,_,hn₀⟩ := (diag.elementary z i q c N R b B W zq root ib src dst).1.1.2.2 H hn
  obtain_dep ⟨D,V,sub,cut⟩ := rows.read i b B W q n a ib dst zq hn₀ ia
  have eqD := (smdl_unique_l I mx sub.target).1
  have yD : M.mem y D := eqD ▸ hy
  obtain_dep ⟨j,ji,f,x,jf,xy⟩ := limits i b B W hi li ib dst y (sub.subset y yD)
  have hj := diag.order.ordinal.transitive i hi j ji
  obtain_dep ⟨e,E,L,je,pre⟩ := diag.model_l Z hj
  obtain_dep ⟨p,zp⟩ := il_root_map_l Z diag linear hz zα hj
  obtain_dep ⟨m,_,hm⟩ := (diag.elementary z j p c N R e E L zp root je src pre).1.1.2.2 H hn
  have leg := diag.elementary j i f e E L b B W jf je ib pre dst
  obtain_dep ⟨w,_,mw⟩ := leg.1.1.2.2 m ((diag.elementary z j p c N R e E L zp root je src pre).1.1.output_mem_of_pairMember hm)
  have mark : Rd_entry_d m n f := (il_cut_marker_comm_l Z diag zp zq jf hm hn₀ mw) ▸ mw
  obtain_dep ⟨d,jd⟩ := (rows.domain j).mp hj
  obtain_dep ⟨F,T',low,read'⟩ := rows.read j e E L p m d je pre zp hm jd
  have xF := (read' x).mpr ((leg.relation_l I Z hw pre dst xy mark).mpr ((cut y).mp yD))
  obtain_dep ⟨l,jl⟩ := small.map_l Z (diag.map_bound_l Z jf)
  exact_pack ⟨j,ji,l,x,jl,(graph j i f l d F T' jf jl jd low.target x y).mpr ⟨xF,xy⟩⟩

end YesMetaZFC.SetTheory.Pmax
end _merged_1_RelationCutDiagram
