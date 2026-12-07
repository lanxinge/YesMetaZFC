import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.NormalSupportIteration
import YesMetaZFC.Model.SetTheory.ReducedPower.Copy
import YesMetaZFC.Model.SetTheory.Relations.Collapse

/-! # 沿吸收返回图复制后续的正规超幂 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 沿旧返回图把后继的内测度识别为同一种子在复合图上派生的滤子。 -/
theorem nm_tail_trace_pull_l {ω c d X R Y S π j h D D' u U a : M.Domain}
    (hw : M.IsOmega ω) (tx : M.TransitiveSet X) (ty : M.TransitiveSet Y)
    (src : Smem_d I c X R) (dst : Smem_d I d Y S) (ret : Smap_d I ω c d X Y π)
    (dd : Rd_entry_d D D' π) (uu : Rd_entry_d u U π) (trace : Ed_filter_d I j a D' U)
    (comp : ∀ x z, Rd_entry_d x z h ↔ M.mem x X ∧ ∃ y, Rd_entry_d x y π ∧ Rd_entry_d y z j) :
    Ed_filter_d I h a D u := by
  intro B
  constructor
  · intro hB
    have Bx := tx u (ret.1.1.input_mem_of_pairMember uu) B hB
    obtain_dep ⟨B',_,BB'⟩ := ret.1.1.2.2 B Bx
    obtain_dep ⟨sub,B'',BB'',aB⟩ := (trace B').mp ((ret.member_l I Z hw src dst BB' uu).mp hB)
    exact ⟨(ret.subset_l Z hw tx ty src dst BB' dd).mpr sub,B'',(comp B B'').mpr ⟨Bx,B',BB',BB''⟩,aB⟩
  · rintro ⟨sub,B'',Bh,aB⟩
    obtain_dep ⟨_,B',BB',BB''⟩ := (comp B B'').mp Bh
    exact (ret.member_l I Z hw src dst BB' uu).mpr ((trace B').mpr
      ⟨(ret.subset_l Z hw tx ty src dst BB' dd).mp sub,B'',BB'',aB⟩)

/-- 种子滤子在旧模型实际拥有的子集代数上是相对超滤。 -/
private theorem nm_tail_seed_relative_l {ω c d X R Y S j D D' a U : M.Domain}
    (hw : M.IsOmega ω) (tx : M.TransitiveSet X) (ty : M.TransitiveSet Y)
    (src : Smem_d I c X R) (dst : Smem_d I d Y S) (map : Smap_d I ω c d X Y j)
    (theory : Sc_theory_d I ω X R) (dd : Rd_entry_d D D' j) (ha : M.mem a D')
    (trace : Ed_filter_d I j a D U) :
    ∃ P, FilterZF.Source_d X D P ∧ FilterZF.Rel_ultra_d D P U := by
  let φ : UnarySchema 1 := {code := closedₛ Formula.subset .newest (.bound 1)}
  let ρ : Env M 1 := ⟨fun _ => D,fun _ => D⟩
  obtain_dep ⟨P,sep⟩ := ZF.separation_exists_d Z φ ρ X
  have spec : FilterZF.Source_d X D P := fun A => (sep A).trans (and_congr_right fun _ => readₛ Formula.satisfies_subset_iff ..)
  have dx := map.1.1.input_mem_of_pairMember dd
  have field : FilterZF.Field_d D P := by
    refine ⟨fun A hA => ((spec A).mp hA).2,(spec D).mpr ⟨dx,fun _ h => h⟩,?_,?_⟩
    · intro A hA
      let φ : UnarySchema 1 := {code := closedₛ .neg (.mem .newest (.bound 1))}
      obtain_dep ⟨C,hC,cs⟩ := sc_separate_source_l I Z hw tx src theory φ (.neg (.mem ..))
        ⟨fun _ => A,fun _ => A⟩ (fun _ => ((spec A).mp hA).1) dx
      exact ⟨C,(spec C).mpr ⟨hC,fun x hx => ((cs x).mp hx).1⟩,cs⟩
    · intro A C hA hC
      let φ : UnarySchema 1 := {code := closedₛ .mem .newest (.bound 1)}
      obtain_dep ⟨E,hE,es⟩ := sc_separate_source_l I Z hw tx src theory φ (.mem ..)
        ⟨fun _ => C,fun _ => C⟩ (fun _ => ((spec C).mp hC).1) ((spec A).mp hA).1
      exact ⟨E,(spec E).mpr ⟨hE,fun x hx => ((spec A).mp hA).2 x ((es x).mp hx).1⟩,es⟩
  obtain_dep ⟨o,empty⟩ := KP.exists_empty (ZF.modelsKP Z)
  have emb : Spred_emb_d I ω X o Y o j := ⟨c,R,d,S,src.empty_pred_l I empty,dst.empty_pred_l I empty,map⟩
  obtain_dep ⟨W,wt,rel⟩ := ed_trace_ultrafilter_l I Z hw emb tx ty field (fun s hs => ((spec s).mp hs).1) dd ha
  have eq := Z.1.eq_of_same_members W U (fun A => (wt A).trans ((Iff.intro
    (fun ⟨hA,B,ab,seed⟩ => ⟨((spec A).mp hA).2,B,ab,seed⟩)
    (fun ⟨sub,B,ab,seed⟩ => ⟨(spec A).mpr ⟨map.1.1.input_mem_of_pairMember ab,sub⟩,B,ab,seed⟩)).trans (trace A).symm))
  exact ⟨P,spec,eq ▸ rel⟩

/-- 目标后继已在原序数图上实现时，沿实际返回图复制它的正规超幂。
源的超幂只用它拥有的代表，良基性沿同一复制图回拉。 -/
theorem nm_tail_copy_l {ω c d e X R Y S Y' T π j D D' u U a : M.Domain}
    (hw : M.IsOmega ω) (tx : M.TransitiveSet X) (ty : M.TransitiveSet Y) (ty' : M.TransitiveSet Y')
    (src : Smem_d I c X R) (dst : Smem_d I d Y S) (next : Smem_d I e Y' T)
    (ret : Smap_d I ω c d X Y π) (step : Smap_d I ω d e Y Y' j)
    (dd : Rd_entry_d D D' π) (uu : Rd_entry_d u U π) (ord : M.IsOrdinal D')
    (theory : Sc_theory_d I ω X R) (collect : Sc_collection_d I ω X R)
    (target : Nm_normal_step_d Z ω Y S Y' e j D' U a) :
    ∃ b X' R' i π' G c₀ p C W s, Smem_d I b X' R' ∧ M.TransitiveSet X' ∧
      Smap_d I ω c b X X' i ∧ Smap_d I ω b e X' Y' π' ∧
      (∀ x y x' y', Rd_entry_d x y π → Rd_entry_d x x' i → Rd_entry_d y y' j → Rd_entry_d x' y' π') ∧
      (∀ f, M.mem f G ↔ M.mem f X ∧ Fn0_d D X f) ∧ Rp_model_d I D X u R c₀ G p C W ∧
      Wf_rel_d C W ∧ Wc_graph_d C W s ∧ M.IsSetBijectionFromTo I s C X' ∧
      (∀ x y, Rd_entry_d x y i ↔ M.mem x X ∧ ∃ f B, M.mem f G ∧ Rs_const_d D x f ∧ Rd_entry_d f B p ∧ Rd_entry_d B y s) ∧
      ∀ y, (∃ x, Rd_entry_d x y π') ↔ ∃ f g, M.mem f X ∧ Fn0_d D X f ∧ Rd_entry_d f g π ∧ Ee_value_d j a g y := by
  let kp := ZF.modelsKP Z
  obtain_dep ⟨tr,D'',D'D'',ha,H,c₁,q,C',W',s',owned',model',iso,wf',es',graph,read'⟩ := target
  have dx := ret.1.1.input_mem_of_pairMember dd
  have dy := ret.1.1.output_mem_of_pairMember dd
  have thy := theory.map_l I Z hw src.1 dst.1 ret
  have coly := Sc_collection_d.map_l I Z hw collect src.1 dst.1 (smem_ext_l I src.1 src.2 tx Z.1)
    (smem_ext_l I dst.1 dst.2 ty Z.1) ret
  have od : M.IsOrdinal D := by
    let φ : Formula 1 1 := KP.ord0_m .newest
    let ρ : Env M 1 := ⟨fun _ => D,fun _ => D⟩
    let η : Env M 1 := ⟨fun _ => D',fun _ => D'⟩
    have tr := smap_delta_l I Z hw tx ty src dst ret φ (by simp -implicitDefEqProofs [φ])
      (KP.ord0_delta_l ..) ρ η (fun _ => dd)
    exact (KP.ord0_sat_l kp ρ _).mp (tr.mpr ((KP.ord0_sat_l kp η _).mpr ord))
  have uniform {c X R D : M.Domain} (tx : M.TransitiveSet X) (src : Smem_d I c X R)
      (th : Sc_theory_d I ω X R) (cl : Sc_collection_d I ω X R) (dx : M.mem D X) (od : M.IsOrdinal D) :
      Sc_uniform_d I ω X R D := by
    obtain_dep ⟨f,hf,ff,read⟩ := sc_identity_l Z hw tx src th dx
    exact (sc_collection_mem_l I kp tx src).mp cl D dx ⟨D,f,dx,hf,⟨od,fun x hx => ⟨x,hx,(read x x).mpr ⟨hx,rfl⟩⟩,
      fun _ hx _ hb _ hc => ff.2.2 _ hx _ hb _ hc,
      fun x _ y _ z _ xz yz => ((read x z).mp xz).2.trans ((read y z).mp yz).2.symm⟩⟩
  have sx := uniform tx src theory collect dx od
  have sy := uniform ty dst thy coly dy ord
  obtain_dep ⟨h,eh,hc⟩ := smap_comp_l I Z ret step
  have Dh := (hc D D'').mpr ⟨dx,D',dd,D'D''⟩
  have tr₀ := nm_tail_trace_pull_l Z hw tx ty src dst ret dd uu tr hc
  obtain_dep ⟨P,ps,uf⟩ := nm_tail_seed_relative_l Z hw tx ty' src next eh theory Dh ha tr₀
  obtain_dep ⟨Q,qs,vf⟩ := nm_tail_seed_relative_l Z hw ty ty' dst next step thy D'D'' ha tr
  obtain_dep ⟨G,owned⟩ := rp_family_exists_l kp D X X
  obtain_dep ⟨f,hf,ff,_⟩ := sc_identity_l Z hw tx src theory dx
  obtain_dep ⟨c₀,p,C,W,model⟩ := rp_model_exists_l I Z uf.base (fun f hf => ((owned f).mp hf).2)
    ⟨f,(owned f).mpr ⟨hf,ff.mono_target_l (tx D dx)⟩⟩ R
  obtain_dep ⟨l,el,read⟩ := rs_constant_embedding_l Z hw tx src theory sx dx ps uf owned model
  obtain_dep ⟨K,u₀,fn,fr,eu,lift⟩ := rs_copy_embedding_l Z hw tx ty src dst ret theory sx sy dd ps qs uf vf
    (fun _ _ _ aa => ret.member_l I Z hw src dst aa uu) owned owned' model model'
  have wf := wf_of_map_l Z wf' (fn0_of_function_l kp eu.1.1)
    (fun x y a b xy xa yb => (eu.relation_l I Z hw model.code model'.code xa yb).mp xy)
  have ext : Wc_ext_d X R := by
    intro x hx y hy same
    apply Z.1.eq_of_same_members
    exact fun z => ⟨fun h => ((src.2 z y).mp ((same z (tx x hx z h)).mp
      ((src.2 z x).mpr ⟨tx x hx z h,hx,h⟩))).2.2,fun h => ((src.2 z x).mp ((same z (tx y hy z h)).mpr
      ((src.2 z y).mpr ⟨tx y hy z h,hy,h⟩))).2.2⟩
  obtain_dep ⟨X',s,B,b,R',tx',wc,bj,mx',es,_,inv,ei⟩ := wc_smaps_l Z hw model.code wf
    (el.extensional_l Z hw src.1 model.code ext)
  obtain_dep ⟨i,em,im⟩ := smap_comp_l I Z el es
  obtain_dep ⟨v,ev,vs⟩ := smap_comp_l I Z eu es'
  obtain_dep ⟨π',er,rs⟩ := smap_comp_l I Z ei ev
  have cin x y : Rd_entry_d x y i ↔ M.mem x X ∧ ∃ f B, M.mem f G ∧ Rs_const_d D x f ∧ Rd_entry_d f B p ∧ Rd_entry_d B y s := by
    refine (im x y).trans (and_congr_right fun hx => ?_)
    exact ⟨fun ⟨B,xB,By⟩ => by obtain_dep ⟨_,f,hf,cf,fB⟩ := (read x B).mp xB; exact ⟨f,B,hf,cf,fB,By⟩,
      fun ⟨f,B,hf,cf,fB,By⟩ => ⟨B,(read x B).mpr ⟨hx,f,hf,cf,fB⟩,By⟩⟩
  refine_pack ⟨b,X',R',i,π',G,c₀,p,C,W,s,mx',tx',em,er,?_,owned,model,wf,wc,bj,cin,?_⟩
  · intro x y x' y' xy xx yy
    obtain_dep ⟨_,f,B,hf,cf,fB,Bx⟩ := (cin x x').mp xx
    obtain_dep ⟨f',_,ff'⟩ := ret.1.1.2.2 f ((owned f).mp hf).1
    have kf := (fr f f').mpr ⟨hf,ff'⟩
    obtain_dep ⟨B',hB',fB'⟩ := model'.map.projection.2.2 f' (fn.output_mem_of_pairMember kf)
    have cf' : Rs_const_d D' y f' := by
      let φ : Formula 1 3 := rs_const_m (.bound 2) (.bound 1) .newest
      have tr := smap_delta_l I Z hw tx ty src dst ret φ (by simp -implicitDefEqProofs [φ,rs_const_m])
        (.forallMem _ (rd_entry0_delta_l ..))
        ⟨Fin.cases f (Fin.cases x (fun _ => D)),fun _ => D⟩ ⟨Fin.cases f' (Fin.cases y (fun _ => D')),fun _ => D'⟩
        (Fin.cases ff' (Fin.cases xy (fun _ => dd)))
      exact (rs_const_sat_l Z.1 _ _ _ _).mp (tr.mp ((rs_const_sat_l Z.1 _ _ _ _).mpr cf))
    obtain_dep ⟨z,_,B'z⟩ := iso.function.2.1 B' hB'
    have yz := (read' y z).mpr ⟨ret.1.1.output_mem_of_pairMember xy,f',B',fn.output_mem_of_pairMember kf,cf',fB',B'z⟩
    have B'y := step.1.1.1.2 y z y' yz yy ▸ B'z
    exact (rs x' y').mpr ⟨em.1.1.output_mem_of_pairMember xx,B,(inv B x').mpr Bx,
      (vs B y').mpr ⟨(model.map.projection.output_mem_of_pairMember fB),B',lift f f' B B' kf fB fB',B'y⟩⟩
  · intro y
    constructor
    · rintro ⟨x,xy⟩
      obtain_dep ⟨_,B,xB,By⟩ := (rs x y).mp xy
      obtain_dep ⟨_,A,BA,Ay⟩ := (vs B y).mp By
      obtain_dep ⟨f,fB⟩ := (model.map.range B).mp (eu.1.1.input_mem_of_pairMember BA)
      have hf := model.map.projection.input_mem_of_pairMember fB
      obtain_dep ⟨g,_,fg⟩ := ret.1.1.2.2 f ((owned f).mp hf).1
      have kg := (fr f g).mpr ⟨hf,fg⟩
      have hg := fn.output_mem_of_pairMember kg
      obtain_dep ⟨A',_,gA⟩ := model'.map.projection.2.2 g hg
      have eq := eu.1.1.1.2 B A' A (lift f g B A' kg fB gA) BA
      obtain_dep ⟨o,empty⟩ := KP.exists_empty kp
      have emb : Spred_emb_d I ω Y o Y' o j := ⟨d,S,e,T,dst.empty_pred_l I empty,next.empty_pred_l I empty,step⟩
      have gs := sc_function_domain_l (thy.algebra_l I kp ty dst) ((owned' g).mp hg).1 ((owned' g).mp hg).2
      obtain_dep ⟨v,_,ev,_⟩ := ed_evaluation_l Z hw emb ty ty' D'D'' ha gs
      have Av := (graph A v).mpr ⟨es'.1.1.input_mem_of_pairMember Ay,g,eq ▸ gA,ev⟩
      exact_pack ⟨f,g,((owned f).mp hf).1,((owned f).mp hf).2,fg,es'.1.1.1.2 A v y Av Ay ▸ ev⟩
    · rintro ⟨f,g,hf,ff,fg,gy⟩
      have fG := (owned f).mpr ⟨hf,ff⟩
      have kg := (fr f g).mpr ⟨fG,fg⟩
      obtain_dep ⟨B,hB,fB⟩ := model.map.projection.2.2 f fG
      obtain_dep ⟨A,hA,gA⟩ := model'.map.projection.2.2 g (fn.output_mem_of_pairMember kg)
      obtain_dep ⟨x,hx,Bx⟩ := bj.1.1.2.2 B hB
      have Ay := (graph A y).mpr ⟨hA,g,gA,gy⟩
      exact ⟨x,(rs x y).mpr ⟨hx,B,(inv B x).mpr Bx,
        (vs B y).mpr ⟨hB,A,lift f g B A kg fB gA,Ay⟩⟩⟩

end YesMetaZFC.SetTheory.LargeCardinal
