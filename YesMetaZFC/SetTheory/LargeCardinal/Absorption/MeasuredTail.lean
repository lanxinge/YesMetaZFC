import YesMetaZFC.SetTheory.LargeCardinal.Absorption.MeasuredMachineLimit
import YesMetaZFC.SetTheory.LargeCardinal.Absorption.OldProduct
import YesMetaZFC.SetTheory.LargeCardinal.Absorption.Realization
import YesMetaZFC.SetTheory.LargeCardinal.Absorption.MeasuredTailStable

/-! # 吸收之后的正规测度尾后继 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (hZFC : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l hZFC
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 原吸收高层的末序数阶段及其实际临界秩段。 -/
noncomputable def Nm_tail_high_d (ω ℓ c X k μ n N : M.Domain) : Prop :=
  ∃ β F H K U₀ b Y S r i W d T p g k' u' N' n' R' f,
    M.SuccessorOf β ℓ ∧ M.IsSequenceOfLength I F β ∧ Rd_entry_d ℓ H F ∧
    (∀ j P, Rd_entry_d j P F → Nm_tail_valid_d I ω ℓ d W p g F K U₀ j P) ∧
    Smem_d I d W T ∧ Smem_d I b Y S ∧ M.TransitiveSet Y ∧ Smap_d I ω b d Y W r ∧ M.IsRangeOf I H r ∧
    Smap_d I ω c b X Y i ∧ Rd_entry_d k k' i ∧ Rd_entry_d μ u' i ∧ Rd_entry_d k' K r ∧ Rd_entry_d u' U₀ r ∧
    Rd_entry_d N N' i ∧ M.mem N' Y ∧ Vr_d Y k' N' ∧ M.MemberSubset ℓ N' ∧
    Smem_d I n' N' R' ∧ M.TransitiveSet N' ∧ Smap_d I ω n n' N N' f ∧ M.IsRestrictionOf I f i N ∧
    ∀ x, M.mem x N → Rd_entry_d x x f

/-- 吸收高层和真实目标使用同一正规测度复制方块。旧低秩段逐点固定，
新临界点的秩段包含旧秩高。 -/
noncomputable def Nm_tail_step_d (ω c X d Y π k μ n N n₁ N₁ D₁ f κ U ℓ : M.Domain) : Prop :=
    Nm_tail_high_d hZFC ω ℓ c X k μ n N ∧
    Smem_d I n₁ N₁ D₁ ∧ M.TransitiveSet N₁ ∧ Smap_d I ω n n₁ N N₁ f ∧
      (∀ x, M.mem x N → Rd_entry_d x x f) ∧ M.mem k N₁ ∧
    ∃ a X₁ R₁ b Y₁ S₁ i j π₁,
      ∃ mx₁ : Smem_d I a X₁ R₁, M.TransitiveSet X₁ ∧ Smem_d I b Y₁ S₁ ∧ M.TransitiveSet Y₁ ∧
      Smap_d I ω c a X X₁ i ∧ Smap_d I ω d b Y Y₁ j ∧ Smap_d I ω a b X₁ Y₁ π₁ ∧
      (∀ x y x' y', Rd_entry_d x y π → Rd_entry_d x x' i → Rd_entry_d y y' j → Rd_entry_d x' y' π₁) ∧
      Rd_entry_d N N₁ i ∧ M.mem N₁ X₁ ∧ M.IsRestrictionOf I f i N ∧
    ∃ k₁ u₁ : (smdl_structure_l I (R := R₁) mx₁.1.2.1).Domain,
      Rd_entry_d k k₁.val i ∧ Rd_entry_d μ u₁.val i ∧ M.mem k k₁.val ∧ Vr_d X₁ k₁.val N₁ ∧ Nm_measure_d k₁ u₁ ∧
    Nm_tail_chart_d Z ω κ ℓ U d Y Y₁ j ∧ Nm_tail_next_d Z ω κ ℓ U d Y a X₁ R₁ b Y₁ π₁ k₁.val u₁.val

private theoremₛ nm_vr_map_l {ω c X R d Y S j k k' N N'}
    (hw : M.IsOmega ω) (src : Smem_d I c X R) (ts : M.TransitiveSet X)
    (dst : Smem_d I d Y S) (td : M.TransitiveSet Y) (map : Smap_d I ω c d X Y j)
    (kk : Rd_entry_d k k' j) (nn : Rd_entry_d N N' j) (rank : Vr_d X k N) :
    Vr_d Y k' N' := by
  have r := (rr_rank_mem_l I (ZF.modelsKP Z) src ts
    (map.1.1.input_mem_of_pairMember kk) (map.1.1.input_mem_of_pairMember nn)).mpr rank
  have r' := ((rr_rank_truth_l I).mp r).map_l I Z hw src.1 dst.1 map
    (w := Fin.cases N' (fun _ : Fin 1 => k'))
    (v_sigma_m_freeClosed (.bound 1 : Term 2) .newest rfl rfl) (Fin.cases nn (fun _ => kk))
  exact (rr_rank_mem_l I (ZF.modelsKP Z) dst td
    (map.1.1.output_mem_of_pairMember kk) (map.1.1.output_mem_of_pairMember nn)).mp ((rr_rank_truth_l I).mpr r')

/-- 真目标的全部临界点子集为超幂复制提供良基性。源模型所需的分离、
收集和相对幂集均沿吸收高层的实际返回图回收。 -/
theoremₛ nm_tail_step_l {ω c X R d Y S π k u n N D κ μ V α ℓ} (hw : M.IsOmega ω)
    (mx : Smem_d I c X R) (xt : M.TransitiveSet X) (my : Smem_d I d Y S)
    (mn : Smem_d I n N D) (wN : M.mem ω N)
    (rankY : V_d I α Y) (regY : M.IsRegularCardinal I α)
    (rankV : V_d I κ V) (regκ : M.IsRegularCardinal I κ) (wκ : M.mem ω κ)
    (measure : Nm_measure_d κ μ) (ret : Smap_d I ω c d X Y π)
    (kk : Rd_entry_d k κ π) (uu : Rd_entry_d u μ π) (nV : Rd_entry_d N V π)
    (rankN : Vr_d X k N) (lim : M.IsLimitOrdinal ℓ) (limit : Nm_trans_limit_d Z ω κ ℓ μ Y) :
    ∃ n₁ N₁ D₁ f, Nm_tail_step_d hZFC ω c X d Y π k u n N n₁ N₁ D₁ f κ μ ℓ := by
  let kp := ZF.modelsKP Z
  have yt := v_transitive_l I rankY
  have ex := (rf_ext_mem_l I Z.1 xt mx).native_l I mx.1.2.1
  have ey := (rf_ext_mem_l I Z.1 yt my).native_l I my.1.2.1
  have targetTheory := sc_v_theory_l hZFC regY.isLimitOrdinal rankY ω S my
  have targetCollection := sc_v_collection_l hZFC regY rankY ω S my
  have theory := targetTheory.pull_l I Z hw mx.1 my.1 ret
  have collect := targetCollection.pull_l I Z hw mx.1 my.1 ex ey ret
  have power := (sc_power_iff_l Z hw xt yt mx my ret).mpr (sc_v_power_l kp regY.isLimitOrdinal rankY)
  have subsets A (sub : M.MemberSubset A κ) : M.mem A Y :=
    v_subset_mem_l I rankY (ret.1.1.output_mem_of_pairMember kk) sub
  obtain_dep ⟨a,X₁,R₁,b,Y₁,S₁,i,j,π₁,mx₁,xt₁,my₁,yt₁,hi,hj,ret₁,square,⟨k₁,u₁,ki,ui,lt,nm⟩,fixed,
    H,t,p,C,T,F,l,owned,rp,collapse,bij,cl,cj⟩ :=
    nm_copy_step_l hZFC hw wκ regκ.isCardinal.1 xt yt mx my ret kk uu theory collect power subsets measure
  have κY := ret.1.1.output_mem_of_pairMember kk
  have κα := ZF.v_ordinal_height_l Z rankY regκ.isCardinal.1 κY
  letₛ _f := ⟪idₛ(κ)⟫ using I with id
  have functions : M.IsFunctionSpace I H κ Y := fun f => (owned f).trans ⟨
    fun h => fn0_function_l kp h.2,fun ff => ⟨
      (ZF.v_small_function_l Z regY κα ⟨_,id.1⟩ κY rankY ff).choose_spec.2.2,fn0_of_function_l kp ff⟩⟩
  have chart := nm_support_first_limit_l Z hZFC hw regκ.isCardinal.1 wκ lim measure κY my regY rankY
    (ret.1.1.output_mem_of_pairMember uu) functions rp collapse bij hj.1.1 cl cj limit
  have nx := ret.1.1.input_mem_of_pairMember nV
  obtain_dep ⟨N₁,nx₁,nn⟩ := hi.1.1.2.2 N nx
  have rn := nm_vr_map_l hZFC hw mx xt mx₁ xt₁ hi ki nn rankN
  have point x (hx : M.mem x N) : Rd_entry_d x x i := by
    obtain_dep ⟨y,_,xy⟩ := ret.1.1.2.2 x (xt N nx x hx)
    exact fixed V rankV x y xy ((ret.member_l I Z hw mx my xy nV).mp hx)
  have wk := regY.isCardinal.1.transitive κ κα ω wκ
  obtain_dep ⟨_,S',full⟩ := ic_regular_model_l hZFC hw wk regY rankY
  obtain_dep ⟨_,target⟩ := full.source.code
  obtain_dep ⟨_,eq⟩ := smem_unique_l I Z.1 target my
  subst S'
  have wx := xt N nx ω wN
  obtain_dep ⟨_,source⟩ := full.source.pull_l Z xt wx mx my ret wx (hw.isOrdinal kp) (fun _ h => h)
  have wx₁ := hi.1.1.output_mem_of_pairMember (hi.omega_l I Z hw xt xt₁ mx mx₁ wx)
  have th := theory.map_l I Z hw mx.1 mx₁.1 hi
  have cl := Sc_collection_d.map_l I Z hw collect mx.1 mx₁.1 ex
    ((rf_ext_mem_l I Z.1 xt₁ mx₁).native_l I mx₁.1.2.1) hi
  obtain_dep ⟨κ₁,_,κj⟩ := hj.1.1.2.2 κ κY
  obtain_dep ⟨U₁,_,Uj⟩ := hj.1.1.2.2 μ (ret.1.1.output_mem_of_pairMember uu)
  have copied := nm_tail_next_l Z hw lim regκ.isCardinal.1 κY my yt mx₁ xt₁ my₁ yt₁ hj ret₁
    (square k κ k₁.val κ₁ kk ki κj) (square u μ u₁.val U₁ uu ui Uj) κj Uj th cl chart
  obtain ⟨_,source₁⟩ := source.successor_l Z mx mx₁ xt₁ hi wx₁ (fun _ h => h)
    (sc_ordinal_small_l Z hw xt₁ mx₁ th wx₁ (hw.isOrdinal kp))
  have kn₁ := rn.ordinal_subset_l Z xt₁ nx₁ k lt
  obtain_dep ⟨n₁,D₁,mn₁⟩ := smdl_membership_l I Z ⟨k,kn₁⟩
  obtain_dep ⟨f,cut,elem⟩ := ep_set_restriction_l Z source source₁ mx mx₁ hi mn.1 mn₁.1 nn
    (ep_set_membership_l Z source source₁ mx mx₁ hi mn mn₁ nn)
  have high : Nm_tail_high_d hZFC ω ℓ c X k u n N := by
    have ⟨L,B,p,F,V₀,g,W,T,A,dW,J,n₀,m₀,c₀,A₀,T₀,c₁,A₁,T₁,h₀,h₁,d₂,Y₂,T₂,j₂,
      b₂,X₂,R₂,i₂,π₂,G₂,c₂,q₂,C₂,Q₂,s₂,frame,_⟩ := copied
    obtain_dep ⟨β,F₀,H₀,H,K,U₀,j₀,b₀,P,S₀,e,r,k₀,u₀,s,bs,seq,lH,kJ,uJ,ej₀,rj₀,rs₀,base,next,atLimit,good,
      mP,tP,er,rr,ee,comm,ke,ue,kr,ur,ok,high,_,_,_⟩ :=
      nm_tail_end_l Z hw lim regκ.isCardinal.1 my yt mx xt ret kk uu targetTheory targetCollection frame
    obtain_dep ⟨N₀,hN₀,nN⟩ := ee.1.1.2.2 N nx
    have vr := (ee.hierarchy_l Z hw xt tP mx mP ke nN).mp rankN
    have ωe := ee.omega_l I Z hw xt tP mx mP wx
    have ωP := ee.1.1.output_mem_of_pairMember ωe
    have ωN := (ee.member_l I Z hw mx mP ωe nN).mp wN
    obtain_dep ⟨cN,RN,mN⟩ := smdl_membership_l I Z ⟨ω,ωN⟩
    have thP := theory.map_l I Z hw mx.1 mP.1 ee
    obtain_dep ⟨_,sourceP⟩ := source.successor_l Z mx mP tP ee ωP (fun _ h => h)
      (sc_ordinal_small_l Z hw tP mP thP ωP (hw.isOrdinal kp))
    obtain_dep ⟨f₀,cut₀,elem₀⟩ := ep_set_restriction_l Z source sourceP mx mP ee mn.1 mN.1 nN
      (ep_set_membership_l Z source sourceP mx mP ee mn mN nN)
    have vY := ret.1.1.output_mem_of_pairMember nV
    have uY := ret.1.1.output_mem_of_pairMember uu
    let Dg : (smdl_structure_l I (R := S) my.1.2.1).Domain := ⟨κ,κY⟩
    let Ug : (smdl_structure_l I (R := S) my.1.2.1).Domain := ⟨μ,uY⟩
    let Vg : (smdl_structure_l I (R := S) my.1.2.1).Domain := ⟨V,vY⟩
    have small : Nm_small_fibers_d Dg Ug Vg := by balance [nm_fibers_ground_l Z, Eq.refl, regκ.isCardinal.1]
    obtain_dep ⟨V',_,vV⟩ := frame.origin.1.1.2.2 V vY
    have nV' := (rs₀ N V').mpr ⟨nx,V,nV,vV⟩
    have pred := nm_tail_predecessors_l Z hw lim regκ.isCardinal.1 my yt frame (Dₛ := Dg) (Uₛ := Ug) (Vₛ := Vg)
      rfl rfl vV small targetTheory kJ uJ ((rj₀ V').mpr ⟨N,nV'⟩) bs seq base next atLimit good ℓ H lH
    have fix := nm_tail_fixed_l Z hw mx mP frame.terminal xt tP (rankN.transitive_l xt nx) nx ej₀ er ee rj₀ rr nV' comm pred
    exact_pack ⟨β,F₀,H,K,U₀,b₀,P,S₀,r,e,W,dW,T,p,g,k₀,u₀,N₀,cN,RN,f₀,bs,seq,lH,good,
      frame.terminal,mP,tP,er,rr,ee,ke,ue,kr,ur,nN,hN₀,vr,
      (fun x hx => vr.ordinal_subset_l Z tP hN₀ x (high x hx)),mN,vr.transitive_l tP hN₀,elem₀,cut₀,
      fun x hx => (cut₀.2 x x).mpr ⟨hx,fix x hx⟩⟩
  exact_pack ⟨n₁,N₁,D₁,f,high,mn₁,rn.transitive_l xt₁ nx₁,elem,(fun x hx => (cut.2 x x).mpr ⟨hx,point x hx⟩),kn₁,
    a,X₁,R₁,b,Y₁,S₁,i,j,π₁,mx₁,xt₁,my₁,yt₁,hi,hj,ret₁,square,nn,nx₁,cut,k₁,u₁,ki,ui,lt,rn,nm,chart,copied⟩

/-- 尾嵌入固定旧低层的全部元素，因而保持原全乘积、同一泛型滤子和
规范并实数名字的精确实数迹。 -/
theoremₛ ab_tail_reals_l {ω C Y F R₁ R₂ d N R J σ A Q G H c₁ N₁ S₁ f}
    (lim : Ab_limit_d Z ω C Y F R₁ R₂ d N R J σ A Q G) (generic : Gset_d Q G Q N H)
    (target : Smem_d I c₁ N₁ S₁) (trans : M.TransitiveSet N₁) (map : Smap_d I ω d c₁ N N₁ f)
    (fixed : ∀ x, M.mem x N → Rd_entry_d x x f) :
    ∃ theory : Zc_model_d I ω c₁ N₁ S₁,
    ∃ w a q g : (smdl_structure_l I (R := S₁) target.1.2.1).Domain,
      w.val = ω ∧ a.val = A ∧ q.val = Q ∧ g.val = G ∧
      let native := ZFC.models_zf_l (theory.native_l I Z lim.omega)
      Fp_product_d native w a q g ∧ (∃ s, Rp_name_d native w a q s) ∧ Gset_d Q G Q N₁ H ∧
      ∀ x, Ab_limit_real_d Z lim H x ↔ Rp_bg_d Z target native w a g H x := by
  let kp := ZF.modelsKP Z
  let L := smdl_structure_l I (R := R) lim.model.1.2.1
  let native := ZFC.models_zf_l (lim.theory.native_l I Z lim.omega)
  let K := kp_pair_l (ZF.modelsKP native)
  let w : L.Domain := ⟨ω,lim.inside.1⟩
  let a : L.Domain := ⟨A,lim.inside.2.1⟩
  let q : L.Domain := ⟨Q,lim.inside.2.2.1⟩
  let g : L.Domain := ⟨G,lim.inside.2.2.2⟩
  letₛ B := ⟪ranₛ(a)⟫ via lim.alphabet.function, lim.alphabet.domain with range
  have fa : L.IsSetFunctionFromTo K a w B := ⟨lim.alphabet.function,lim.alphabet.domain,fun j hj =>
    ((lim.alphabet.domain j).mp hj).imp fun x jx => ⟨(range x).mpr ⟨j,jx⟩,jx⟩⟩
  obtain_dep ⟨s,name⟩ := rp_name_exists_l native lim.clock fa lim.product
  obtain_dep ⟨B,_,all⟩ := ZF.finite_params_l K native lim.clock (fun i : Fin 3 => [w,q,s].get i)
  obtain_dep ⟨δ,U,rank,bu⟩ := ZF.v_cover_l K native B
  have inside x (hx : x ∈ [w,q,s]) : L.mem x U := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    exact v_transitive_l K rank B bu x ((all x).mpr (by
      rcases hx with rfl | rfl | rfl <;> first | exact ⟨0,rfl⟩ | exact ⟨1,rfl⟩ | exact ⟨2,rfl⟩))
  have oldRank := (rr_rank_mem_l I kp lim.model lim.transitive δ.property U.property).mp
    ((rr_rank_native_l I lim.model.1.2.1 (ZF.modelsKP native) δ U).mpr rank)
  have ff := fixed δ.val δ.property
  have fu := fixed U.val U.property
  have u₁ := map.1.1.output_mem_of_pairMember fu
  have newRank := nm_vr_map_l hZFC lim.omega lim.model lim.transitive target trans map ff fu oldRank
  have tc := lim.theory.map_l Z lim.omega target.1 map
  let h₁ := ZFC.models_zf_l (tc.native_l I Z lim.omega)
  obtain_dep ⟨e,_,values,_,prod,names,_,gen,reals⟩ := map.old_product_l Z lim.omega lim.model lim.transitive
    target trans native h₁ oldRank u₁ newRank ff
    (fun x hx => fixed x (lim.transitive U.val U.property x hx)) lim.clock inside fa lim.product name generic
  have eq x : (e x).val = x.val := map.1.1.1.2 _ _ _ (values x) (fixed x.val x.property)
  change Gset_d (e q).val (e g).val (e q).val N₁ H at gen
  rw [eq q,eq g] at gen
  exact_pack ⟨tc,e w,e a,e q,e g,eq w,eq a,eq q,eq g,prod,⟨e s,names⟩,gen,reals⟩

end YesMetaZFC.SetTheory.LargeCardinal
