import YesMetaZFC.SetTheory.LargeCardinal.Absorption.MeasuredTestRun
import YesMetaZFC.SetTheory.LargeCardinal.Absorption.CounterLimit
import YesMetaZFC.SetTheory.LargeCardinal.Absorption.MeasuredTail

/-! # 同一测度运行的返回极限与精确实数迹 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (hZFC : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l hZFC
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 成对记录和其相对低层原像对每个元素给出同一真实返回值。
用两列的锥覆盖识别返回像，再由传递性识别两个极限的载体和返回图。 -/
theorem ab_measured_limit_compare_l
    {ω T β V₀ d₀ S₀ P₀ c₀ R₀ π cV V W cU U κ μ F H D : M.Domain}
    {n} {v : Fin n → M.Domain} {Φ : List Lr_formula}
    (test : Rf_hull_d Z ω T Φ v β V₀ d₀ S₀ P₀ c₀ R₀ π)
    (hw : M.IsOmega ω) (hω : M.mem ω P₀) (target : Smem_d I cV V W)
    (fn : M.IsSetFunctionFromTo I F ω D)
    (rows : ∀ i r, Rd_entry_d i r F → (∃ z, Rd_entry_d z r π) ∧ ∃ x,
      Ab_measured_record_d Z ω cV V W cU U κ μ i x r)
    (low : ∀ i r, Rd_entry_d i r H ↔ M.mem i ω ∧ Ab_measured_low_d F π i r)
    {Q G J d N R η : M.Domain} (cone : It_cone_d I ω ω Q G d N R J)
    (mn : Smem_d I d N R) (nt : M.TransitiveSet N) (ret : Smap_d I ω d cV N V η)
    (law : ∀ i p r s (w : Fin 26 → M.Domain), Rd_entry_d i p F → KPair_d M p r s → Rt_tuple_d w r →
      Rd_entry_d i (w 0) Q ∧ ∃ j, Rd_entry_d i j J ∧ It_comp_d j η (w 3))
    {C Y C' T' d' N' R' J' σ A Q' U' χ η' : M.Domain}
    (lim : Ab_limit_d Z ω C Y H C' T' d' N' R' J' σ A Q' U') (hyP : M.mem Y P₀)
    (returned : Smap_d I ω d' cV N' V η') (uncollapse : M.IsRestrictionOf I χ π Y)
    (square : It_comp_d σ χ η') : N = N' ∧ η = η' := by
  have vt := v_transitive_l I test.rank
  have matchrow i (hi : M.mem i ω) :
      ∃ j j', Rd_entry_d i j J ∧ Rd_entry_d i j' J' ∧
        (∀ t, (∃ x y, Rd_entry_d x y j ∧ Rd_entry_d y t η) ↔
          (∃ x y, Rd_entry_d x y j' ∧ Rd_entry_d y t η')) := by
    obtain_dep ⟨p,_,ip⟩ := fn.2.2 i hi
    obtain_dep ⟨⟨q,qp⟩,_,r,s,ps,w,⟨wr,machine,_,_⟩,_⟩ := rows i p ip
    obtain_dep ⟨a,b,_,_,ab,ar,_⟩ := test.map.kpair_preimage_l Z hw test.transitive vt test.model test.target qp ps
    obtain_dep ⟨u,ua,images⟩ := test.map.tuple_preimage_l Z hw test.transitive vt test.model test.target ar wr
    have ia := (low i a).mpr ⟨hi,p,q,b,ip,qp,ab⟩
    have frame := machine.queue.frame
    obtain_dep ⟨_,fixed,point⟩ := test.model_fixed_l Z hw hω (images 0) frame.model frame.transitive frame.count
    have eq : u 1 = w 1 := test.map.1.2 _ _ _ (images 1) fixed
    obtain_dep ⟨_,j,ij,jπ⟩ := law i p r s w ip ps wr
    obtain_dep ⟨j',ij'⟩ := (lim.domain i).mp hi
    obtain_dep ⟨root,sσ,_,_⟩ := lim.rows i a u j' ia ua ij'
    have both : ∀ t, (∃ x, Rd_entry_d x t (w 3)) ↔ ∃ x y, Rd_entry_d x y (u 3) ∧ Rd_entry_d y t χ := by
      intro t
      constructor
      · rintro ⟨x,xt⟩
        have hx := frame.returns.1.1.input_mem_of_pairMember xt
        obtain_dep ⟨y,hy,xy⟩ := root.1.1.2.2 x (eq.symm ▸ hx)
        obtain_dep ⟨c,hc,yc⟩ := lim.returns.1.1.2.2 y hy
        have xc := (sσ.2 x c).mpr ⟨y,xy,yc⟩
        obtain_dep ⟨d,_,cd⟩ := test.map.1.1.2.2 c (test.transitive Y hyP c hc)
        have xd := (test.map.entry_l Z hw test.transitive vt test.model test.target
          (point x hx) cd (images 3)).mp xc
        have ed := frame.returns.1.1.1.2 x d t xd xt
        exact ⟨x,c,xc,(uncollapse.2 c t).mpr ⟨hc,ed ▸ cd⟩⟩
      · rintro ⟨x,y,xy,yt⟩
        obtain_dep ⟨z,xz,zy⟩ := (sσ.2 x y).mp xy
        have hx := eq ▸ root.1.1.input_mem_of_pairMember xz
        exact ⟨x,(test.map.entry_l Z hw test.transitive vt test.model test.target
          (point x hx) ((uncollapse.2 y t).mp yt).2 (images 3)).mp xy⟩
    refine ⟨j,j',ij,ij',fun t => ⟨?_,?_⟩⟩
    · rintro ⟨x,y,xy,yt⟩
      obtain_dep ⟨a,b,ab,bt⟩ := (both t).mp ⟨x,(jπ.2 x t).mpr ⟨y,xy,yt⟩⟩
      obtain_dep ⟨z,az,zb⟩ := (sσ.2 a b).mp ab
      exact ⟨a,z,az,(square.2 z t).mpr ⟨b,zb,bt⟩⟩
    · rintro ⟨x,y,xy,yt⟩
      obtain_dep ⟨b,yb,bt⟩ := (square.2 y t).mp yt
      obtain_dep ⟨a,ha⟩ := (both t).mpr ⟨x,b,(sσ.2 x b).mpr ⟨y,xy,yb⟩,bt⟩
      obtain_dep ⟨z,az,zt⟩ := (jπ.2 a t).mp ha
      exact ⟨a,z,az,zt⟩
  have same t : (∃ a, Rd_entry_d a t η) ↔ ∃ a, Rd_entry_d a t η' := by
    constructor
    · rintro ⟨a,ha⟩
      obtain_dep ⟨i,j,x,ij,xa⟩ := cone.cover a (ret.1.1.input_mem_of_pairMember ha)
      obtain_dep ⟨f,f',if₀,_,compare⟩ := matchrow i ((cone.domain i).mpr ⟨j,ij⟩)
      have eq := cone.function.2 i j f ij if₀
      obtain_dep ⟨_,a',_,a't⟩ := (compare t).mp ⟨x,a,eq ▸ xa,ha⟩
      exact ⟨a',a't⟩
    · rintro ⟨a,ha⟩
      obtain_dep ⟨i,j,x,ij,xa⟩ := lim.cover a (returned.1.1.input_mem_of_pairMember ha)
      obtain_dep ⟨f,f',_,if₁,compare⟩ := matchrow i ((lim.domain i).mpr ⟨j,ij⟩)
      have eq := lim.function.2 i j f' ij if₁
      obtain_dep ⟨_,a',_,a't⟩ := (compare t).mpr ⟨x,a,eq ▸ xa,ha⟩
      exact ⟨a',a't⟩
  obtain_dep ⟨A,ra⟩ := ZF.exists_range_of_setFunction Z I ret.1.1.1 ret.1.1.2.1
  exact nm_range_return_unique_l Z hw mn lim.model target nt lim.transitive ret returned ra
    (fun t => (ra t).trans (same t))

/-- 零轮实际映射到吸收极限，限定同一返回方块和乘积参数。 -/
noncomputable def Ab_measured_root_leg_d (ω F d N A Q G η : M.Domain) : Prop :=
  ∀ i p r s (v : Fin 26 → M.Domain), (∀ z, ¬ M.mem z i) → Rd_entry_d i p F → KPair_d M p r s →
    Rt_tuple_d v r → M.mem (v 4) (v 1) → M.mem (v 5) (v 1) → M.mem (v 6) (v 1) →
    ∃ q, Smap_d I ω (v 0) d (v 1) N q ∧ It_comp_d q η (v 3) ∧
      Rd_entry_d (v 4) A q ∧ Rd_entry_d (v 5) Q q ∧ Rd_entry_d (v 6) G q

/-- 原实数迹和携带测度的返回极限共用同一条测度历史。 -/
noncomputable def Ab_measured_final_d (ω P C Y W₀ π cV V cU U κ μ F B ℓ : M.Domain) : Prop :=
    ∃ H R₁ R₂ d N R J σ A Q G H₀ η,
      Ab_run_d I P ω C Y W₀ H ∧
      (∀ i r, Rd_entry_d i r H ↔ M.mem i ω ∧ Ab_measured_low_d F π i r) ∧
    ∃ lim : Ab_limit_d Z ω C Y H R₁ R₂ d N R J σ A Q G,
      Gset_d Q G Q N H₀ ∧ (∀ x, Ab_limit_real_d Z lim H₀ x ↔ M.mem x B) ∧ Smap_d I ω d cV N V η ∧
      Ab_measured_root_leg_d hZFC ω F d N A Q G η ∧
    ∃ c Y₁ S₁ τ, ∃ model : Smem_d I c Y₁ S₁, M.TransitiveSet Y₁ ∧ M.mem N Y₁ ∧
      Smap_d I ω c cU Y₁ U τ ∧ M.IsRestrictionOf I η τ N ∧ Rd_entry_d N V τ ∧
    ∃ k u : (smdl_structure_l I (R := S₁) model.1.2.1).Domain,
      Rd_entry_d k.val κ τ ∧ Rd_entry_d u.val μ τ ∧ Vr_d Y₁ k.val N ∧ Nm_measure_d k u ∧
    ∃ n₁ N₁ D₁ f, Nm_tail_step_d hZFC ω c Y₁ cU U τ k.val u.val d N n₁ N₁ D₁ f κ μ ℓ ∧
    ∃ n₂ N₂ D₂ f₂, ∃ model₂ : Smem_d I n₂ N₂ D₂,
      M.TransitiveSet N₂ ∧ M.MemberSubset ℓ N₂ ∧ Smap_d I ω d n₂ N N₂ f₂ ∧
      (∀ x, M.mem x N → Rd_entry_d x x f₂) ∧
    ∃ theory : Zc_model_d I ω n₂ N₂ D₂,
    ∃ w a q g : (smdl_structure_l I (R := D₂) model₂.1.2.1).Domain,
      w.val = ω ∧ a.val = A ∧ q.val = Q ∧ g.val = G ∧
      let native := ZFC.models_zf_l (theory.native_l I Z lim.omega)
      Fp_product_d native w a q g ∧ (∃ s, Rp_name_d native w a q s) ∧ Gset_d Q G Q N₂ H₀ ∧
      ∀ x, Rp_bg_d Z model₂ native w a g H₀ x ↔ M.mem x B

/-- 原泛型极限的全部实数恰为测试壳的实数。携带正规测度的高层极限
包含该原载体作秩段，且高层返回图限制为该原载体的真实返回图。 -/
theorem ab_measured_real_limit_l
    {ω T β V₀ d₀ S₀ P c₀ R₀ π cV V W cU U κ μ α S F E B D ℓ : M.Domain}
    {n m} {v : Fin m → M.Domain} {φ : Formula 1 n} {hc : φ.FreeClosed}
    (test : Rf_hull_d Z ω T (ab_test_queries_l φ hc ++ ab_measured_queries_l) v β V₀ d₀ S₀ P c₀ R₀ π)
    (hw : M.IsOmega ω) (hω : M.mem ω P)
    {C Y W₀ : (smdl_structure_l I (R := R₀) test.model.1.2.1).Domain}
    (cC : Rd_entry_d C.val cV π) (yV : Rd_entry_d Y.val V π) (sW : Rd_entry_d W₀.val W π)
    (mv : Smem_d I cV V W) (rankV : V_d I κ V) (regκ : M.IsRegularCardinal I κ)
    (mt : Smem_d I cU U S) (rankU : V_d I α U) (regU : M.IsRegularCardinal I α)
    (measure : Nm_measure_d κ μ)
    (ordinal : M.IsLimitOrdinal ℓ) (support : Nm_trans_limit_d Z ω κ ℓ μ U)
    (space : Rb_reals_d P ω B) (enum : M.IsSetFunctionFromTo I E ω B) (onto : M.IsSetSurjectiveOnto I E ω B)
    (fn : M.IsSetFunctionFromTo I F ω D)
    (rows : ∀ i r, Rd_entry_d i r F → (∃ z, Rd_entry_d z r π) ∧ ∃ x, Rd_entry_d i x E ∧
      Ab_measured_record_d Z ω cV V W cU U κ μ i x r)
    (steps : ∀ i j p q x, M.SuccessorOf j i → Rd_entry_d i p F → Rd_entry_d j q F → Rd_entry_d j x E →
      Ab_measured_step_d Z ω p q x) :
    Ab_measured_final_d hZFC ω P C.val Y.val W₀.val π cV V cU U κ μ F B ℓ := by
  obtain_dep ⟨H,run,graph⟩ := ab_measured_low_run_l hZFC test hw hω rankV mv cC yV sW space enum onto fn rows steps
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,common,_⟩ :=
    run.finish_l Z test.model test.transitive (ω := ⟨ω,hω⟩) hw
  obtain_dep ⟨_,⟨w,_⟩,B',ew,reals,_,R₁,R₂,_,d,N,R,J,σ,A,Q,G,H₀,_,_,_,lim,generic,_,same,_⟩ := common
  change w = ω at ew
  subst w
  have eqB := Z.1.eq_of_same_members B'.val B (fun x => (reals x).trans (space x).symm)
  obtain_dep ⟨χ,uncollapse,cut⟩ := test.restrict_l Z hw hω run.target.1 mv.1 yV sW
  obtain_dep ⟨η,ret,comp⟩ := it_comp_elementary_l Z lim.returns uncollapse
  have rootLeg : Ab_measured_root_leg_d hZFC ω F d N A Q G η := by
    intro i p r s v empty ip ps vr av qv gv
    obtain_dep ⟨⟨u,up⟩,_,_,r',s',ps',w,⟨wr,machine,_,_⟩,_⟩ := rows i p ip
    obtain_dep ⟨er,es⟩ := kpair_injective_l M ps' ps
    subst r' s'
    have ev := rt_tuple_inj_l wr vr
    change w = v at ev
    subst w
    have fm := machine.queue.frame
    have vt := v_transitive_l I test.rank
    obtain_dep ⟨r₀,s₀,_,_,us,ur,_⟩ :=
      test.map.kpair_preimage_l Z hw test.transitive vt test.model test.target up ps
    obtain_dep ⟨a,ra,images⟩ := test.map.tuple_preimage_l Z hw test.transitive vt test.model test.target ur vr
    have hi := fn.input_mem_of_pairMember ip
    have row₀ := (graph i r₀).mpr ⟨hi,p,u,s₀,ip,up,us⟩
    obtain_dep ⟨q,iq⟩ := (lim.domain i).mp hi
    obtain_dep ⟨root,square,qq,gg⟩ := lim.rows i r₀ a q row₀ ra iq
    have aa := lim.zero_alphabet i r₀ a q empty row₀ ra iq
    obtain_dep ⟨code,fixed,points⟩ := test.model_fixed_l Z hw hω (images 0) fm.model fm.transitive fm.count
    have e (j : Fin 26) (h : M.mem (v j) (v 1)) : a j = v j := test.map.1.2 _ _ _ (images j) (points _ h)
    have ec := test.map.1.2 _ _ _ (images 0) code
    have eX := test.map.1.2 _ _ _ (images 1) fixed
    change a 0 = v 0 at ec
    change a 1 = v 1 at eX
    have initial : It_comp_d (a 3) χ (v 3) := by
      refine ⟨fm.returns.1.1.1.1,fun x t => ⟨?_,?_⟩⟩
      · intro xt
        have hx := fm.returns.1.1.input_mem_of_pairMember xt
        obtain_dep ⟨y,hy,xy⟩ := root.1.1.2.2 x (eX.symm ▸ hx)
        obtain_dep ⟨z,hz,yz⟩ := lim.returns.1.1.2.2 y hy
        have xz₀ := (square.2 x z).mpr ⟨y,xy,yz⟩
        obtain_dep ⟨t',_,zt'⟩ := uncollapse.1.1.2.2 z hz
        have xt' := (test.map.entry_l Z hw test.transitive vt test.model test.target
          (points x hx) ((cut.2 z t').mp zt').2 (images 3)).mp xz₀
        exact ⟨z,xz₀,fm.returns.1.1.1.2 x t' t xt' xt ▸ zt'⟩
      · rintro ⟨z,xz,zt⟩
        obtain_dep ⟨y,xy,yz⟩ := (square.2 x z).mp xz
        have hx : M.mem x (v 1) := eX ▸ root.1.1.input_mem_of_pairMember xy
        exact (test.map.entry_l Z hw test.transitive vt test.model test.target
          (points x hx) ((cut.2 z t).mp zt).2 (images 3)).mp xz
    obtain_dep ⟨j,_,js⟩ := it_comp_elementary_l Z root ret
    have eq := (square.assoc_l comp js).unique_l Z.1 initial
    exact_pack ⟨q,ec ▸ eX ▸ root,eq ▸ js,e 4 av ▸ aa,e 5 qv ▸ qq,e 6 gv ▸ gg⟩
  obtain_dep ⟨_,Q₁,G₁,_,d',N',R',J',η',_,cone,mn,nt,ret',law,high⟩ :=
    ab_measured_run_limit_l hZFC hw mv rankV mt rankU regU regκ measure
      ⟨hw.isOrdinal (ZF.modelsKP Z),fn.1,fn.2.1⟩ enum (fun i p ip => (rows i p ip).2) steps
  have ⟨eN,eη⟩ := ab_measured_limit_compare_l hZFC test hw hω mv fn
    (fun i p ip => by obtain_dep ⟨pre,x,_,row⟩ := rows i p ip; exact ⟨pre,x,row⟩) graph
    cone mn nt ret' (fun i p r s a ip ps ar => by
      obtain_dep ⟨iq,_,j,ij,commute⟩ := law i p r s a ip ps ar
      exact ⟨iq,j,ij,commute⟩) lim Y.property ret cut comp
  subst N' η'
  obtain_dep ⟨c,Y₁,S₁,τ,model,trans,mem,back,restriction,nV,k,u,kk,uu,rk,nm⟩ := high
  have wV := ret.1.1.output_mem_of_pairMember
    (ret.omega_l I Z hw lim.transitive (v_transitive_l I rankV) lim.model mv lim.inside.1)
  have wκ := ZF.v_ordinal_height_l Z rankV (hw.isOrdinal (ZF.modelsKP Z)) wV
  obtain_dep ⟨n₁,N₁,D₁,f,tail⟩ := nm_tail_step_l hZFC hw model trans mt lim.model lim.inside.1
    rankU regU rankV regκ wκ measure back kk uu nV rk ordinal support
  have ⟨β,F₀,H₁,K,U₀,b₀,P₁,S₀,r,e,W₁,dW,T₁,p,g,k₀,u₀,N₂,n₂,D₂,f₂,
    bs,seq,lH,good,mW,mP,tP,er,rr,ee,ke,ue,kr,ur,nN,hN,vr,height,mN,tN,elem,cut₂,fix⟩ := tail.1
  obtain_dep ⟨tc,w,a,q,g,ew,ea,eq,eg,prod,name,gen,reals⟩ :=
    ab_tail_reals_l hZFC lim generic mN tN elem fix
  exact_pack ⟨H,R₁,R₂,d,N,R,J,σ,A,Q,G,H₀,η,run,graph,lim,generic,fun x => (same x).trans (eqB ▸ Iff.rfl),ret,rootLeg,
    c,Y₁,S₁,τ,model,trans,mem,back,restriction,nV,k,u,kk,uu,rk,nm,n₁,N₁,D₁,f,tail,
    n₂,N₂,D₂,f₂,mN,tN,height,elem,fix,tc,w,a,q,g,ew,ea,eq,eg,prod,name,gen,
    fun x => (reals x).symm.trans ((same x).trans (eqB ▸ Iff.rfl))⟩

end YesMetaZFC.SetTheory.LargeCardinal
