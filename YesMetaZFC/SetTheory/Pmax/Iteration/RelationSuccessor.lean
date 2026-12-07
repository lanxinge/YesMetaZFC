import YesMetaZFC.SetTheory.Pmax.Iteration.RelationRepresentatives
import YesMetaZFC.SetTheory.Pmax.Iteration.RelationGeneric
import YesMetaZFC.SetTheory.Pmax.Iteration.UniformTransport
import YesMetaZFC.Model.SetTheory.ReducedPower.RelationSuccessor
import YesMetaZFC.Model.SetTheory.Embedding.Theory
import YesMetaZFC.Model.SetTheory.Embedding.Range

/-! # 同一原理想泛型下的任意原关系后继提升 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project Internal InnerModel Ideal
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 真实函数投影和整份内部赋值的 Łoś 方程。此处的源与目标都只需要关系码。 -/
structure Il_rel_ult_d (ω E t U : M.Domain) {c X R κ : M.Domain}
    (src : Smdl_d I c X R) (k₀ : M.mem κ X) (a F p B T j : M.Domain) : Prop where
  family : Il_rel_family_d (E := E) (t := t) Z src k₀ F
  model : Rp_model_d I E X U R a F p B T
  elementary : Smap_d I ω c a X B j
  rows : ∀ x y, Rd_entry_d x y j ↔ M.mem x X ∧
    ∃ f, M.mem f F ∧ Rs_const_d E x f ∧ Rd_entry_d f y p
  los : ∀ A K s v z, Scode_d I ω A → M.IsFunctionSpace I K ω X → M.mem s K →
    M.IsSetFunctionFromTo I v ω B → Rc_eval_d I ω κ X R t p s v → M.mem z A →
    (Satisfies_d I ω a z v ↔ ∃ W, M.mem W U ∧ ∀ i x, M.mem i W → Rd_entry_d i x t →
      ∃ f, M.mem f K ∧ Pe_assign_d I ω κ X R s f x ∧ Satisfies_d I ω c z f)

/-- 未知良基性的大小源仍能提升原理想的小泛型。小商精确等于大商中内部小模型的成员结构。 -/
theorem il_relation_successor_l {ω c N R d D S m κ P J : M.Domain}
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
    (uD : Sc_uniform_d I ω D S κ) (uN : Sc_uniform_d I ω N R κ) :
    let L := smdl_structure_l I (R := S) sub.target.2.1
    let K := smdl_structure_l I (R := R) sub.source.2.1
    ∃ (E t A Q T₀ H₀ a₀ : M.Domain) (q₀ s₀ : L.Domain) (qN sN : K.Domain),
      (∀ x, M.mem x E ↔ Rd_entry_d x κ R) ∧
      Fn0_d E N t ∧
      (∀ x y, Rd_entry_d x y t ↔ M.mem x E ∧ x = y) ∧
      Rt_source_d I D S E t A ∧ Rt_source_d I N R E t A ∧
      Id_pos_carrier_d (M := L) ⟨κ,κD⟩ ⟨J,jD⟩ q₀ ∧
      (∀ x y, Entry_d L x y s₀ ↔ L.mem x q₀ ∧ L.mem y q₀ ∧ L.MemberSubset x y) ∧
      Id_pos_carrier_d (M := K) ⟨κ,sub.subset κ κD⟩ ⟨J,sub.subset J jD⟩ qN ∧
      (∀ x y, Entry_d K x y sN ↔ K.mem x qN ∧ K.mem y qN ∧ K.MemberSubset x y) ∧
      (∀ x, M.mem x Q ↔ Rd_entry_d x qN.val R) ∧ M.MemberSubset Q D ∧
      (∀ x y, Entry_d M x y T₀ ↔ M.mem x Q ∧ M.mem y Q ∧
        ∀ z, M.mem z E → Rd_entry_d z x R → Rd_entry_d z y R) ∧
      Cond_order_d M Q T₀ Q ∧ (∀ x y, Rd_entry_d x y a₀ ↔ M.mem x Q ∧ x = y) ∧
      Rt_source_d I D R Q a₀ H₀ ∧
      (∀ H, Gset_d Q T₀ Q H₀ H ↔ M.MemberSubset H D ∧ Generic_d L q₀ s₀ q₀ (fun x => M.mem x.val H)) ∧
      (∀ H, M.MemberSubset H N → Generic_d K qN sN qN (fun x => M.mem x.val H) → Gset_d Q T₀ Q H₀ H) ∧
      ∀ H, Gset_d Q T₀ Q H₀ H → Generic_d K qN sN qN (fun x => M.mem x.val H) ∧
        ∃ U, FilterZF.Rel_ultra_d (ℳ := M) E A U ∧
          (∀ W, M.mem W U ↔ ∃ x, M.mem x H ∧ Rt_trace_d I E t R x W) ∧
        ∃ F G a b p q B C T V j k l m',
          Il_rel_ult_d Z ω E t U sub.target κD a F p B T k ∧
          Il_rel_ult_d Z ω E t U sub.source (sub.subset κ κD) b G q C V l ∧
          (∀ f x y, Rd_entry_d f x p → Rd_entry_d f y q → Rd_entry_d x y j) ∧
          Rd_entry_d m m' l ∧
          (∀ x y z, Rd_entry_d x y k → Rd_entry_d x z l → Rd_entry_d y z j) ∧
          ∃ D' d' S', (∀ x, M.mem x D' ↔ Rd_entry_d x m' V) ∧
            ∃ sub' : Ssub_d I b d' C V D' S',
              M.IsSetBijectionFromTo I j B D' ∧ Smap_d I ω a d' B D' j ∧
              ∃ k' κ' P' J', Smap_d I ω d d' D D' k' ∧
                (∀ x y, Rd_entry_d x y k' ↔ M.mem x D ∧ ∃ z, Rd_entry_d x z k ∧ Rd_entry_d z y j) ∧
                Rd_entry_d κ κ' k' ∧ Rd_entry_d κ κ' l ∧ Rd_entry_d P P' l ∧ Rd_entry_d J J' l ∧
                Sc_theory_d I ω D' S' ∧ Sc_theory_d I ω C V ∧
                Sc_uniform_d I ω D' S' κ' ∧ Sc_uniform_d I ω C V κ' ∧
                (smdl_structure_l I (R := S') sub'.target.2.1).Models KP ∧
                (smdl_structure_l I (R := V) sub'.source.2.1).Models KP ∧
                ∃ (κD' : M.mem κ' D') (pD' : M.mem P' D') (jD' : M.mem J' D') (mC : M.mem m' C),
                  Il_budget_d (M := smdl_structure_l I (R := V) sub'.source.2.1)
                    ⟨κ',sub'.subset κ' κD'⟩ ⟨m',mC⟩ ⟨P',sub'.subset P' pD'⟩ ∧
                  Id_ideal_d (M := smdl_structure_l I (R := V) sub'.source.2.1)
                    ⟨κ',sub'.subset κ' κD'⟩ ⟨J',sub'.subset J' jD'⟩ := by
  let L := smdl_structure_l I (R := S) sub.target.2.1
  let K := smdl_structure_l I (R := R) sub.source.2.1
  let kD : L.Domain := ⟨κ,κD⟩
  let kN : K.Domain := ⟨κ,sub.subset κ κD⟩
  have extD : Rf_ext_d I D S := fun a ha b hb eq => congrArg (fun x : L.Domain => x.val)
    (kpD.1.eq_of_same_members ⟨a,ha⟩ ⟨b,hb⟩ (fun z => eq z.val z.property))
  have extN : Rf_ext_d I N R := fun a ha b hb eq => congrArg (fun x : K.Domain => x.val)
    (kpN.1.eq_of_same_members ⟨a,ha⟩ ⟨b,hb⟩ (fun z => eq z.val z.property))
  obtain_dep ⟨E,t,coords,fn,read⟩ := il_domain_coordinates_l Z (κ := κ) sub.source
  obtain_dep ⟨A,hA⟩ := rt_source_exists_l I Z N R E t
  have aD := il_cut_trace_l Z sub mN κD cut kpN budget.1 coords read (P := P) pD budget hA
  obtain_dep ⟨Q,T₀,H₀,a₀,q₀,s₀,qN,sN,pos₀,ord₀,posN,ordN,readQ,subQ,ord,order,ra,trace,g₀,down,generic⟩ :=
    il_relation_generic_l Z sub cut mN κD pD jD kpD kpN budget ideal coords read (fn0_function_l (ZF.modelsKP Z) fn) hA
  refine_pack ⟨E,t,A,Q,T₀,H₀,a₀,q₀,s₀,qN,sN,coords,fn,read,aD,hA,pos₀,ord₀,posN,ordN,readQ,subQ,ord,order,ra,trace,g₀,
    down,fun H g => ?_⟩
  obtain_dep ⟨gN,U,ultra,measure⟩ := generic H g
  refine ⟨gN,U,ultra,measure,?_⟩
  obtain_dep ⟨df,scope⟩ := il_cut_coordinates_l Z sub mN κD cut budget.1 coords read fn
  have bd i x (ix : Rd_entry_d i x t) : Rd_entry_d x κ R := by
    obtain ⟨hi,rfl⟩ := (read i x).mp ix
    exact (coords i).mp hi
  have bs i x (ix : Rd_entry_d i x t) : Rd_entry_d x κ S := by
    obtain ⟨hi,rfl⟩ := (read i x).mp ix
    exact scope i hi
  obtain_dep ⟨F,G,fs,gs,incl,recover⟩ := il_cut_representatives_l Z sub mN κD cut kpD kpN budget.1 coords read fn
  have sf g := (fs g).trans (and_congr_right fun hf => exists_congr fun B => exists_congr fun f =>
    and_congr_right fun _ => rc_graph_native_l I sub.target.2.1 kpD.1 df hf f)
  have sg g := (gs g).trans (and_congr_right fun hf => exists_congr fun B => exists_congr fun f =>
    and_congr_right fun _ => rc_graph_native_l I sub.source.2.1 kpN.1 fn hf f)
  let ρ : Env L 0 := ⟨Fin.elim0,fun _ => kD⟩
  obtain_dep ⟨B,f,ff,_⟩ := sc_constant_raw_l kpD.1 ρ (thD.algebra sub.target.2.1 ρ) kD kD
  obtain_dep ⟨g,hg,chart⟩ := smdl_function_l Z sub.target.2.1 kpD.1 kD B f ff df bs
  have fF := (sf g).mpr ⟨hg,B,f,ff,chart⟩
  obtain_dep ⟨a,p,B,T,rp⟩ := rp_model_exists_l I Z ultra.base (fun g h => ((fs g).mp h).1) ⟨g,fF⟩ S
  obtain_dep ⟨b,q,C,V,rq⟩ := rp_model_exists_l I Z ultra.base (fun g h => ((gs g).mp h).1) ⟨g,incl g fF⟩ R
  obtain_dep ⟨k,ke,kr⟩ := rc_constant_embedding_l Z hw sub.target extD thD kD uD df bs aD ultra sf rp
  obtain_dep ⟨l,le,lr⟩ := rc_constant_embedding_l Z hw sub.source extN thN kN uN fn bd hA ultra sg rq
  obtain_dep ⟨m',_,mm⟩ := le.1.1.2.2 m mN
  let ξ : Env M 0 := ⟨Fin.elim0,fun _ => κ⟩
  let φ : BinarySchema 0 := BinarySchema.identityValue
  have same x y : φ.denote ξ x y ↔ x = y := Formula.denote_identityValue_iff Z.1 ξ x y
  obtain_dep ⟨e,ef,es⟩ := ZF.exists_setFunctionFromTo_of_denote Z I φ ξ (source := F) (target := G)
    (fun x _ => ⟨x,(same x x).mpr rfl⟩)
    (fun x _ y z hy hz => ((same x y).mp hy).symm.trans ((same x z).mp hz))
    (fun x y hx hy => ((same x y).mp hy) ▸ incl x hx)
  have eq {f g} (hf : M.mem f F) : Rp_eq_d D U f g ↔ Rp_eq_d N U f g := by
    refine exists_congr fun W => and_congr_right fun _ => forall_congr' fun i => imp_congr_right fun _ => ?_
    exact ⟨fun ⟨x,hx,a,b⟩ => ⟨x,sub.subset x hx,a,b⟩,fun ⟨x,_,a,b⟩ =>
      ⟨x,((rp.map.functions f hf).bound_l a).2,a,b⟩⟩
  obtain_dep ⟨j,ji,lift⟩ := rp_lift_exists_l I Z ultra.base ultra.base rp.map rq.map ef (fun f g f' g' u v => by
    have a := (same f f').mp ((es f f').mp u).2
    have b := (same g g').mp ((es g g').mp v).2
    subst f'; subst g'
    exact eq (ef.input_mem_of_pairMember u))
  have line f x y (fx : Rd_entry_d f x p) (fy : Rd_entry_d f y q) : Rd_entry_d x y j :=
    lift f f x y ((es f f).mpr ⟨rp.map.projection.input_mem_of_pairMember fx,(same f f).mpr rfl⟩) fx fy
  have rep x y (xy : Rd_entry_d x y j) : ∃ f, Rd_entry_d f x p ∧ Rd_entry_d f y q := by
    obtain_dep ⟨f,fx⟩ := (rp.map.range x).mp (ji.1.input_mem_of_pairMember xy)
    obtain_dep ⟨z,_,fz⟩ := rq.map.projection.2.2 f (incl f (rp.map.projection.input_mem_of_pairMember fx))
    exact ⟨f,fx,ji.1.1.2 x z y (line f x z fx fz) xy ▸ fz⟩
  have rel {f g} (ff : M.mem f F) (gg : M.mem g F) : Rp_rel_d I D U S f g ↔ Rp_rel_d I N U R f g := by
    refine exists_congr fun W => and_congr_right fun _ => forall_congr' fun i => imp_congr_right fun _ => ?_
    exact ⟨fun ⟨x,xd,y,yd,ix,iy,xy⟩ =>
        ⟨x,sub.subset x xd,y,sub.subset y yd,ix,iy,((sub.relation x y).mp xy).2.2⟩,
      fun ⟨x,_,y,_,ix,iy,xy⟩ => by
        have xd := ((rp.map.functions f ff).bound_l ix).2
        have yd := ((rp.map.functions g gg).bound_l iy).2
        exact ⟨x,xd,y,yd,ix,iy,(sub.relation x y).mpr ⟨xd,yd,xy⟩⟩⟩
  have factor x y a b (xa : Rd_entry_d x a j) (yb : Rd_entry_d y b j) :
      Rd_entry_d x y T ↔ Rd_entry_d a b V := by
    obtain_dep ⟨f,fx,fa⟩ := rep x a xa
    obtain_dep ⟨g,gy,gb⟩ := rep y b yb
    exact (rp.relation f g x y fx gy).trans ((rel (rp.map.projection.input_mem_of_pairMember fx)
      (rp.map.projection.input_mem_of_pairMember gy)).trans (rq.relation f g a b fa gb).symm)
  have top := (lr m m').mp mm
  have cover y : Rd_entry_d y m' V ↔ ∃ x, Rd_entry_d x y j := by
    constructor
    · intro ym
      obtain_dep ⟨g,gg,gq,_,f,ff,chart⟩ := rc_bounded_representative_l Z hw sub.source extN thN kN fn bd ultra.base
        ultra.proper sg rq top ym
      have fD := (cut f.val).mpr (budget.2.2.2.2.2 f ff)
      have gf := recover g f gg fD ff chart
      obtain_dep ⟨x,_,gx⟩ := rp.map.projection.2.2 g gf
      exact ⟨x,line g x y gx gq⟩
    · rintro ⟨x,xy⟩
      obtain_dep ⟨f,fx,fy⟩ := rep x y xy
      obtain_dep ⟨_,g,_,constant,gm⟩ := top
      exact (rq.relation f g y m' fy gm).mpr ⟨E,ultra.base.top,fun i hi => by
        obtain_dep ⟨v,vd,iv⟩ := (rp.map.functions f (rp.map.projection.input_mem_of_pairMember fx)).2.1 i hi
        exact ⟨v,sub.subset v vd,m,mN,iv,constant i hi,(cut v).mp vd⟩⟩
  obtain_dep ⟨D',d',S',small,point⟩ := il_cut_exists_l Z rq.code (by
    obtain_dep ⟨x,xb⟩ := rp.code.2.1
    obtain_dep ⟨y,_,xy⟩ := ji.1.2.2 x xb
    exact ⟨y,(cover y).mpr ⟨x,xy⟩⟩)
  have jf : M.IsSetFunctionFromTo I j B D' := ⟨ji.1.1,ji.1.2.1,fun x hx => by
    obtain_dep ⟨y,_,xy⟩ := ji.1.2.2 x hx
    exact ⟨y,(point y).mpr ((cover y).mpr ⟨x,xy⟩),xy⟩⟩
  have bij : M.IsSetBijectionFromTo I j B D' := ⟨⟨jf,ji.2⟩,fun y hy => by
    obtain_dep ⟨x,xy⟩ := (cover y).mp ((point y).mp hy)
    exact ⟨x,jf.input_mem_of_pairMember xy,xy⟩⟩
  have iso := smap_of_iso_l I Z hw rp.code small.target bij (fun x y a b xa yb =>
    (factor x y a b xa yb).trans ((small.relation a b).trans
      ((and_iff_right (jf.output_mem_of_pairMember xa)).trans (and_iff_right (jf.output_mem_of_pairMember yb)))).symm)
  have ud : Il_rel_ult_d Z ω E t U sub.target κD a F p B T k := ⟨fs,rp,ke,kr,
    fun _ _ _ _ _ codes space hs hf he hz => rc_satisfies_l Z hw sub.target extD thD kD uD
      df bs aD ultra sf rp space codes hs hf he hz⟩
  have un : Il_rel_ult_d Z ω E t U sub.source (sub.subset κ κD) b G q C V l := ⟨gs,rq,le,lr,
    fun _ _ _ _ _ codes space hs hf he hz => rc_satisfies_l Z hw sub.source extN thN kN uN
      fn bd hA ultra sg rq space codes hs hf he hz⟩
  have commute x y z (xy : Rd_entry_d x y k) (xz : Rd_entry_d x z l) : Rd_entry_d y z j := by
    obtain_dep ⟨_,f,ff,hf,fp⟩ := (kr x y).mp xy
    obtain_dep ⟨_,g,gg,hg,gq⟩ := (lr x z).mp xz
    have eq := rs_const_unique_l Z.1 ((fs f).mp ff).1 ((gs g).mp gg).1 hf hg
    exact line f y z fp (eq.symm ▸ gq)
  obtain_dep ⟨k',h,graph⟩ := smap_comp_l I Z ke iso
  obtain_dep ⟨κ',_,kk⟩ := le.1.1.2.2 κ kN.property
  obtain_dep ⟨aκ,_,ka⟩ := ke.1.1.2.2 κ κD
  have kk' := (graph κ κ').mpr ⟨κD,aκ,ka,commute κ aκ κ' ka kk⟩
  obtain_dep ⟨P',_,pp⟩ := le.1.1.2.2 P (sub.subset P pD)
  obtain_dep ⟨J',_,jj⟩ := le.1.1.2.2 J (sub.subset J jD)
  have jD' := (point J').mpr ((le.relation_l I Z hw sub.source rq.code jj mm).mp ((cut J).mp jD))
  have clo := il_native_budget_image_l Z hw sub.source rq.code extN le kN ⟨m,mN⟩ ⟨P,sub.subset P pD⟩ kk mm pp budget
  have pD' := (point P').mpr clo.2.2.1
  have J'ideal := il_native_ideal_image_l Z hw sub.source rq.code le kk jj ideal
  have exD := h.extensional_l Z hw sub.target small.target extD
  have exN := le.extensional_l Z hw sub.source rq.code extN
  exact_pack ⟨F,G,a,b,p,q,B,C,T,V,j,k,l,m',ud,un,line,mm,commute,D',d',S',point,small,bij,iso,
    k',κ',P',J',h,graph,kk',kk,pp,jj,thD.map_l I Z hw sub.target small.target h,thN.map_l I Z hw sub.source rq.code le,
    il_uniform_image_l Z hw sub.target small.target extD exD h kk' uD,
    il_uniform_image_l Z hw sub.source rq.code extN exN le kk uN,
    h.native_models_l Z hw sub.target small.target kpD,le.native_models_l Z hw sub.source rq.code kpN,
    h.1.1.output_mem_of_pairMember kk',pD',jD',le.1.1.output_mem_of_pairMember mm,clo,J'ideal⟩

end YesMetaZFC.SetTheory.Pmax
