import YesMetaZFC.SetTheory.InnerModel.Relative.TruthSyntax
import YesMetaZFC.SetTheory.InnerModel.Relative.RealTemplateQuery
import YesMetaZFC.Model.SetTheory.Internal.FormulaFiniteRank
import YesMetaZFC.Model.SetTheory.Internal.TruthImage
import YesMetaZFC.Model.SetTheory.Images.RealSequenceImage

/-! # 一份相对构造实数集判定全部有限模板 -/
namespace YesMetaZFC.SetTheory.InnerModel.Relative
open Definitional.Project Internal Descriptive Model.Forcing.Internal
universe u
variable {M : Structure.{u}}

/-- 每个模板固定一张同长前缀函数。它读取有限实参数列的规范载荷，
    所有模板的输出都交给同一个实际真值集合。 -/
def Rt_codes_d (I : kpair_convention_l.Interpretation M) (ω B A D : M.Domain) : Prop :=
  ∃ V o d n E G, V_d I ω V ∧ M.mem o ω ∧ Num_d 0 o ∧ M.IsSingletonOf d o ∧ Rc_index_d I ω V n E G ∧
  ∀ k (φ : Rt_form_m k), ∃ c e g, M.mem c V ∧ M.IsSingletonOf e c ∧ M.IsSetFunctionFromTo I g B B ∧
    (∀ b y, Rd_entry_d b y g ↔ M.mem b B ∧ ∃ j, Rc_task_code_d I ω o c d e E G b y j) ∧
    (∀ x x' y y' h, Rd_entry_d x y g → Rd_entry_d x' y' g → M.mem h ω →
      (∀ i, M.mem i h → ∀ v, Rd_entry_d i v x ↔ Rd_entry_d i v x') →
      ∀ i, M.mem i h → ∀ v, Rd_entry_d i v y ↔ Rd_entry_d i v y') ∧
    ∀ v : Fin k → M.Domain, (∀ i, M.mem (v i) B) → ∃ s b, Wt_seq_d I v s ∧ M.mem b B ∧ Rs_pack_d I ω s b ∧
      ∀ r, Rd_entry_d b r g → (M.mem r D ↔ Rt_truth_d A B φ v)

variable (CM : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l CM
local notation "I" => kp_pair_l (ZF.modelsKP Z)

/-- 相对模型内一次分离得到统一真值集。每个有限模板的代码在其输入之前固定，
    参数变动只改变规范载荷；真实量词域通过满成员包含读取。 -/
theorem rt_query_set_l {ω B K A : M.Domain} (ba : Baire_d I ω B) (tc : Tc_d B K)
    (hA : La_d K A) : ∃ D, La_d K D ∧ M.MemberSubset D B ∧ Rt_codes_d I ω B A D := by
  let z := ZFC.models_zf_l CM
  let hK := ZF.models_kpi_l z
  let N := la_model_l K hK
  let zN := la_model_zf_l K z tc.1
  let kpN := ZF.modelsKP zN
  let J := kp_pair_l kpN
  let e : N.Domain → M.Domain := Subtype.val
  have ei : Function.Injective e := fun _ _ h => Subtype.ext h
  have ef (a : N.Domain) (x : M.Domain) : M.mem x (e a) ↔ ∃ b, N.mem b a ∧ e b = x :=
    ⟨fun h => ⟨⟨x,la_transitive_l K hK tc.1 a.property h⟩,h,rfl⟩,fun ⟨b,hb,h⟩ => h ▸ hb⟩
  let ωN : N.Domain := ⟨ω,la_ordinal_l K hK tc.1 (ba.1.isOrdinal (ZF.modelsKP z))⟩
  let BN : N.Domain := ⟨B,lr_reals_in_seed_l z ⟨ba,tc⟩⟩
  let AN : N.Domain := ⟨A,hA⟩
  have hwN : N.IsOmega ωN := la_omega_l K z tc.1 ba.1
  have baN : Baire_d J ωN BN := ⟨hwN,fun f => (ba.2 f.val).trans (la_function_l K z tc.1 ωN ωN f).symm⟩
  obtain ⟨α,X,layer,contains⟩ := la_finite_bound_l K hK (Fin.cases A (fun _ : Fin 1 => B))
    (Fin.cases hA (fun _ : Fin 1 => BN.property))
  let XN : N.Domain := ⟨X,la_layer_l K hK layer⟩
  have aX : N.mem AN XN := contains 0
  have bX : N.mem BN XN := contains 1
  have trN : N.TransitiveSet XN := fun a ha b hb => ja_transitive_l K hK tc.1 layer.2 a.val ha b.val hb
  obtain ⟨c,R,model,mem⟩ := smdl_membership_l J zN ⟨BN,bX⟩
  have src : Smem_d J c XN R := ⟨model,mem⟩
  obtain ⟨o,empty,ow⟩ := hwN.1.1
  let ρ : Env N 6 := ⟨fun i => [ωN,BN,AN,XN,c,o].get i,fun _ => o⟩
  let ψ : UnarySchema 6 := {code := closedₛ rt_query_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) .newest}
  obtain ⟨D,sep⟩ := ZF.separation_exists_d zN ψ ρ BN
  have accept (r : N.Domain) : N.mem r D ↔ N.mem r BN ∧ Rt_query_d J ωN BN AN XN c o r :=
    (sep r).trans (and_congr_right fun _ => readₛ rt_query_sat_l J zN.1 ..)
  let kp := ZF.modelsKP z
  have em {a b : N.Domain} : M.mem (e a) (e b) ↔ N.mem a b := image_member_l e ei ef
  have emptyM := image_num_l e ei ef zN.1 z.1 (show Num_d 0 o from empty)
  have owM : M.mem (e o) ω := em.mpr ow
  obtain ⟨V,rV⟩ := ZF.v_exists_l I z (ba.1.isOrdinal kp)
  obtain ⟨_,G,L,index⟩ := rc_index_exists_l CM ba.1 rV owM
  obtain ⟨o₁,so⟩ := KP.exists_singleton kp (e o)
  have lim : M.IsLimitOrdinal ω := ⟨ba.1.isOrdinal kp,⟨e o,owM⟩,fun n nw => by
    obtain ⟨s,ns,sw⟩ := ba.1.1.2 n nw
    exact ⟨s,sw,ns.predecessor_mem⟩⟩
  refine ⟨D.val,D.property,fun x hx => ?_,?_⟩
  · obtain ⟨x',hx',rfl⟩ := (ef D x).mp hx
    exact ((accept x').mp hx').1
  · refine ⟨V,e o,o₁,_,G,L,rV,owM,emptyM,so,index,fun d φ => ?_⟩
    obtain ⟨a,k,F,i,program,truth⟩ := rt_form_code_l zN hwN src trN aX bX φ
    obtain ⟨n,nd⟩ := num_exists_l kpN d
    have nw := num_mem_l zN.1 hwN nd
    have programM : Sformula_d I ω (e a) (e k) (e F) (e i) :=
      ⟨image_kpair_l e ef program.1,
        (Internal.image_sfm_l e ei ef zN z hwN ba.1).mp program.2.1,em.mpr program.2.2⟩
    obtain ⟨t,ta⟩ := J.total a n
    have taM := image_kpair_l e ef ta
    have aV := sformula_finite_rank_l z ba.1 rV programM
    have tV := ZF.v_kpair_mem_l z lim rV aV (ZF.v_ordinal_mem_l I z rV (em.mpr nw)) taM
    obtain ⟨t₁,st⟩ := KP.exists_singleton kp (e t)
    obtain ⟨g,fn,read,lip⟩ := rc_task_map_l z ba rV owM emptyM tV so st index
    refine ⟨e t,t₁,g,tV,st,fn,read,fun x x' y y' h xy xy' => lip x x' y y' xy xy' h,fun v vB => ?_⟩
    let vN (i : Fin d) : N.Domain := ⟨v i,la_transitive_l K hK tc.1 BN.property (vB i)⟩
    obtain ⟨s,ss⟩ := wt_seq_exists_l J kpN vN
    have fs : N.IsSetFunctionFromTo J s n BN := ss.function_l J kpN nd (fun i => vB i)
    obtain ⟨b,bB,pack,code⟩ := rs_pack_exists_l zN baN nw fs
    obtain ⟨f,fill⟩ := rt_assign_exists_l zN hwN aX bX (fun _ h => trN BN bX _ h) empty nw fs
    obtain ⟨ff,rows⟩ := fill.read_l zN hwN bX empty ss
    have result := (truth vN f (fun i => trN BN bX _ (vB i)) ff rows).trans
      (rt_truth_image_l zN.1 z.1 e ei ef φ AN BN vN)
    have packM := pack.image_l zN z e ei ef baN fs
    have bB₀ : M.mem (e b) B := bB
    have num {l : Nat} {x : N.Domain} (hx : Num_d l x) := image_num_l e ei ef zN.1 z.1 hx
    have en := image_entry_iff_l e ei ef (KP.exists_pair kpN) z.1
    have seqM : Wt_seq_d I v (e s) := by
      have fi := image_function_l (hEN := z.1) (hPN := KP.exists_pair kp) e ei ef fs
      refine ⟨fi.1.1,fun i a => ⟨?_,?_⟩⟩
      · intro ia
        obtain ⟨j,x,edge,rfl,rfl⟩ := (image_entries_l e ef fs.1.1 i a).mp ia
        obtain ⟨l,jl,rfl⟩ := (ss.entries j x).mp edge
        exact ⟨l,num jl,rfl⟩
      · rintro ⟨l,il,rfl⟩
        obtain ⟨j,jl⟩ := num_exists_l kpN l.val
        exact num_unique_l z.1 (num jl) il ▸ (en j (vN l) s).mp ((ss.entries j (vN l)).mpr ⟨l,jl,rfl⟩)
    refine ⟨e s,e b,seqM,bB₀,packM,fun r br => ?_⟩
    obtain ⟨h,pair⟩ := J.total o b
    obtain ⟨p,ps⟩ := KP.exists_singleton kpN h
    obtain ⟨j,jt⟩ := J.total t p
    have pay : Rt_payload_d o b p := ⟨h,pair,ps⟩
    have singleton : M.IsSingletonOf (e p) (e h) := by
      intro x
      constructor
      · intro hx
        obtain ⟨x',hx',rfl⟩ := (ef p x).mp hx
        exact congrArg e ((ps x').mp hx')
      · rintro rfl
        exact em.mpr ((ps h).mpr rfl)
    obtain ⟨p',j',y,hp',hj',root⟩ := rc_task_code_l z ba.1 rV owM emptyM tV so st index
      (fn0_of_function_l kp ((ba.2 (e b)).mp bB₀))
    have ep := (rc_singleton_seq_l z emptyM (image_kpair_l e ef pair) singleton).unique_l I z.1 hp'
    subst p'
    have ej := kpair_unique_l M z.1 (image_kpair_l e ef jt) hj'
    subst j'
    have by₀ := (read (e b) y).mpr ⟨bB₀,e j,root⟩
    have ry := fn.1.2 _ _ _ br by₀
    subst r
    let yN : N.Domain := ⟨y,la_transitive_l K hK tc.1 BN.property (fn.output_mem_of_pairMember by₀)⟩
    have ey : e yN = y := rfl
    obtain ⟨j₀,rd,je⟩ := rc_read_pull_l zN z e ei ef hwN (ey.symm ▸ root.read)
    have eq := ei je
    subst j₀
    have term := rt_query_exact_l zN baN rd ⟨t,ta,jt⟩ nw pay bB (c := c)
      (fn0_of_function_l kpN fs) code fill
    exact ((accept yN).trans (and_iff_right (show N.mem yN BN from fn.output_mem_of_pairMember by₀))).trans
      (term.trans result)

end YesMetaZFC.SetTheory.InnerModel.Relative
