import YesMetaZFC.SetTheory.Pmax.Hull.TaskHull
import YesMetaZFC.Model.SetTheory.Embedding.ElementaryTrace
import YesMetaZFC.SetTheory.Card.FiniteParameters
import YesMetaZFC.SetTheory.Card.BoundedComparison

/-! # 从实际可数树族一次构造全部实数任务及其扩壳 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project Internal InnerModel LargeCardinal Descriptive
universe u
variable {M : Structure.{u}}

section
variable (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

private set_predicate Mh_family_task_d / mh_family_task_m (ω Q F W A u) in M using I, Z.1 :=
  ⟪∃ T ∈ W, ∃ x ∈ A, kpair0_sat_l(u,T,x) ∧ Tp_projection_d(ω,ω,Q,F,T,x)⟫

end

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 从给定正则 H(χ) 中取得实际可数初始壳，再对原树族的全部实数投影执行同一递归。 -/
theorem mh_tree_family_hull_l {ω χ H c R W P Q F U_t A C S σ μ ν k : M.Domain}
    (hw : M.IsOmega ω) (reg : M.IsRegularCardinal I χ) (wχ : M.mem ω χ) (hH : H_d I χ H)
    (model : Smem_d I c H R) (wH : M.mem ω H) (pH : M.mem P H) (qH : M.mem Q H) (cH : M.mem C H)
    (seed : M.MemberSubset S H) (smallS : M.CardinalLessOrEqual I S ω)
    (family : M.MemberSubset W H) (smallW : M.CardinalLessOrEqual I W ω)
    (uH : M.MemberSubset U_t H) (smallU : M.CardinalLessOrEqual I U_t ω)
    (pair : M.IsCartesianProduct I Q ω P) (words : Fseq_space_d I ω Q F) (reals : Baire_d I ω A)
    (pool : Rq_complete_pool_d ω P σ U_t)
    (repr : ∀ T, M.mem T W → ∀ x, Tp_projection_d I ω ω Q F T x → Td_measured_projection_d ω P Q T U_t x)
    (inf : M.IsInfiniteCardinal I ω μ) (μσ : M.mem μ σ) (νσ : M.mem ν σ)
    (smallA : M.CardinalLessOrEqual I A μ) (smallC : M.IsSetInjectionFromTo I k C ν) :
    ∃ B d R₀ Y e R₁, Ssub_d I c d H R B R₀ ∧ Selem_d I ω c d ∧ M.CardinalLessOrEqual I B ω ∧
      Ssub_d I c e H R Y R₁ ∧ Selem_d I ω c e ∧ M.CardinalLessOrEqual I Y μ ∧
      M.mem ω B ∧ M.mem C B ∧ M.mem Q B ∧ M.MemberSubset S B ∧ M.MemberSubset W B ∧ M.MemberSubset B Y ∧
      (∀ x, M.mem x C → (M.mem x Y ↔ M.mem x B)) ∧
      ∀ T, M.mem T W → ∀ x, Tp_projection_d I ω ω Q F T x → ∃ q,
        M.IsSetFunctionFromTo I q ω Q ∧ M.IsLeftFunctionProjection I x q ω ω ∧
        ∀ n, M.mem n ω → ∃ t, M.mem t Y ∧ M.mem t T ∧ M.IsRestrictionOf I t q n := by
  let kp := ZF.modelsKP Z
  let tr := ZF.h_transitive_l I Z hH
  obtain_dep ⟨L,ls⟩ := ZF.fseq_space_exists_l I Z hw ω
  obtain_dep ⟨i,ii⟩ := ZF.exists_identityBijection Z I ω
  have lH : M.MemberSubset L H := by
    intro f fl
    obtain_dep ⟨n,nw,ff⟩ := (ls f).mp fl
    exact ZFC.h_function_l CM hw reg wχ hH (tr ω wH n nw) (ff.mono_target_l I (tr ω wH))
  obtain_dep ⟨D,df,read⟩ := ZF.finite_params_l I Z hw (fun i : Fin 4 => [ω,P,Q,C].get i)
  have dH : M.MemberSubset D H := by
    intro x dx
    obtain ⟨i,rfl⟩ := (read x).mp dx
    exact Fin.cases wH (Fin.cases pH (Fin.cases qH (Fin.cases cH (fun i => Fin.elim0 i)))) i
  obtain ⟨S₀,s₀⟩ := KP.exists_unionOfTwo kp S W
  obtain ⟨S₁,s₁⟩ := KP.exists_unionOfTwo kp L U_t
  obtain ⟨S₂,s₂⟩ := KP.exists_unionOfTwo kp S₀ S₁
  obtain_dep ⟨E,es⟩ := KP.exists_unionOfTwo kp S₂ D
  have small : M.CardinalLessOrEqual I E ω := ZF.countable_union_two_l I Z hw
    (ZF.countable_union_two_l I Z hw (ZF.countable_union_two_l I Z hw smallS smallW s₀)
      (ZF.countable_union_two_l I Z hw (ZF.countable_fseq_l I Z hw ⟨i,ii.1⟩ ls) smallU s₁) s₂)
    (ZF.finite_countable_l I Z hw df) es
  have eH : M.MemberSubset E H := fun x hx => ((es x).mp hx).elim
    (fun h => ((s₂ x).mp h).elim (fun h => ((s₀ x).mp h).elim (seed x) (family x))
      (fun h => ((s₁ x).mp h).elim (lH x) (uH x))) (dH x)
  obtain_dep ⟨B,d,R₀,bs,old,bc,be⟩ := selem_hull_l I CM hw model.1 eH small
  have e₂ x (hx : M.mem x S₂) := old x ((es x).mpr (.inl hx))
  have dB i := old _ ((es _).mpr (.inr ((read _).mpr ⟨i,rfl⟩)))
  have sB : M.MemberSubset S B := fun x hx => e₂ x ((s₂ x).mpr (.inl ((s₀ x).mpr (.inl hx))))
  have WB : M.MemberSubset W B := fun x hx => e₂ x ((s₂ x).mpr (.inl ((s₀ x).mpr (.inr hx))))
  have lB : M.MemberSubset L B := fun x hx => e₂ x ((s₂ x).mpr (.inr ((s₁ x).mpr (.inl hx))))
  have uB : M.MemberSubset U_t B := fun x hx => e₂ x ((s₂ x).mpr (.inr ((s₁ x).mpr (.inr hx))))
  obtain_dep ⟨j,jf⟩ := inf.2
  obtain_dep ⟨g,gf⟩ := bc
  have base : Mh_hull_d Z ω μ c H R C B B :=
    ⟨fun _ h => h,d,R₀,bs,be,ZF.exists_compositionInjection Z I gf jf,fun _ _ => Iff.rfl⟩
  obtain ⟨P₀,prod⟩ := ZF.exists_cartesianProduct Z I W A
  let ρ : Env M 5 := ⟨fun i => [A,W,F,Q,ω].get i,fun _ => A⟩
  let φ : UnarySchema 5 := {code := closedₛ mh_family_task_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest}
  have sat t : φ.denote ρ t ↔ Mh_family_task_d Z ω Q F W A t := readₛ mh_family_task_sat_l Z ..
  obtain_dep ⟨J,sep⟩ := ZF.separation_exists_d Z φ ρ P₀
  obtain_dep ⟨a,af⟩ := smallW
  have pμ := ZF.infinite_product_l I Z hw inf (ZF.exists_compositionInjection Z I af jf) smallA prod
  obtain_dep ⟨f,ff⟩ := ZF.exists_inclusionInjection Z I (fun x hx => ((sep x).mp hx).1)
  obtain_dep ⟨τ,G,card,bj⟩ := ZF.bounded_cardinal_l I Z inf.1.1 (by
    obtain_dep ⟨e,ee⟩ := pμ
    exact ZF.exists_compositionInjection Z I ff ee)
  have τμ : M.MemberSubset τ μ := by
    rcases card.1.trichotomy Z.1 inf.1.1 (KP.difference_exists_d kp) (KP.intersection_exists_d kp τ μ) with eq | lt | gt
    · exact fun x hx => (eq x).mp hx
    · exact inf.1.1.transitive.memberSubset lt
    · obtain_dep ⟨o,ofn⟩ := pμ
      obtain_dep ⟨a,af⟩ := ZF.exists_compositionInjection Z I bj.1 ff
      exact (ZF.cardinal_not_le_member_l I Z card gt (ZF.exists_compositionInjection Z I af ofn)).elim
  have task i p (ip : Rd_entry_d i p G) :
      ∃ T x, KPair_d M p T x ∧ Fn0_d ω ω x ∧ Td_measured_projection_d ω P Q T U_t x := by
    obtain_dep ⟨T,tW,x,xA,px,h⟩ := (sat p).mp ((sep p).mp (bj.1.1.output_mem_of_pairMember ip)).2
    exact ⟨T,x,px,fn0_of_function_l kp ((reals.2 x).mp xA),repr T tW x h⟩
  obtain_dep ⟨_,_,Y,_,_,_,good,capture⟩ := mh_task_hull_l CM hw reg wχ hH model base (dB 0) (dB 1) (dB 2) (dB 3)
    ls lB uB pair words pool inf μσ νσ smallC card.1 τμ bj.1.1 task
  obtain_dep ⟨by₀,e,R₁,ys,ye,yμ,trace⟩ := good
  refine_pack ⟨B,d,R₀,Y,e,R₁,bs,be,⟨g,gf⟩,ys,ye,yμ,dB 0,dB 3,dB 2,sB,WB,by₀,trace,fun T tW x hx => ?_⟩
  have hx' := hx
  obtain_dep ⟨q,_,_,fx⟩ := hx'
  have xA := (reals.2 x).mpr fx.1
  obtain_dep ⟨p,px⟩ := (I).total T x
  have pJ := (sep p).mpr ⟨(prod p).mpr ⟨T,tW,x,xA,px⟩,(sat p).mpr ⟨T,tW,x,xA,px,hx⟩⟩
  obtain_dep ⟨i,it,ip⟩ := bj.2 p pJ
  obtain_dep ⟨p',T',x',ip',px',b,v,fb,fv,zip,cap⟩ := capture i it
  have eq := bj.1.1.1.2 i p' p ip' ip
  subst p'
  obtain_dep ⟨te,xe⟩ := kpair_injective_l M px' px
  subst T' x'
  have f := fn0_function_l kp fv
  have cap' n (nw : M.mem n ω) : ∃ t, M.mem t Y ∧ M.mem t T ∧ M.IsRestrictionOf I t v n := by
    obtain_dep ⟨t,tY,tT,ft,tv⟩ := cap n nw
    exact ⟨t,tY,tT,(ds_restrict_iff_l I (fn0_function_l kp ft) f.1).mpr tv⟩
  refine ⟨v,f,⟨fx.1,fun i a => ⟨?_,?_⟩⟩,cap'⟩
  · intro ia
    obtain_dep ⟨u,_,iu⟩ := fb.2.1 i (fx.1.input_mem_of_pairMember ia)
    obtain_dep ⟨z,az⟩ := (I).total a u
    exact ⟨z,u,(zip i z).mpr ⟨a,u,ia,iu,az⟩,az⟩
  · rintro ⟨z,u,iz,az⟩
    obtain_dep ⟨a',_,ia,_,az'⟩ := (zip i z).mp iz
    exact (kpair_injective_l M az' az).1 ▸ ia

end YesMetaZFC.SetTheory.Pmax
