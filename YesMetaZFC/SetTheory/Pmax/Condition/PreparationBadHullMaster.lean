import YesMetaZFC.SetTheory.Pmax.Condition.PreparationLevyFactor
import YesMetaZFC.Model.Forcing.Reflection.Criterion
import YesMetaZFC.SetTheory.Pmax.Condition.PreparationBadHullBudget
import YesMetaZFC.SetTheory.Pmax.Condition.PreparationMasterPool

section _merged_0_PreparationPrefixForce
/-! # 将两个首段名称的真实隶属力迫降回首段 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Prep Model.Forcing.Internal
universe u
variable {M : Structure.{u}}

private set_predicate Co_lcoll_coordinate_d / co_lcoll_coordinate_m (δ x) in M using (Extensional M) :=
  ⟪∃ u y ξ γ, kpair0_sat_l(x,u,y) ∧ kpair0_sat_l(u,ξ,γ) ∧ ξ ∈ δ⟫

/-- 实际集合 (u) 恰由原条件在首段坐标上的条目组成。 -/
noncomputable def Co_lcoll_prefix_d (δ p u : M.Domain) : Prop :=
  ∀ x, M.mem x u ↔ M.mem x p ∧ Co_lcoll_coordinate_d δ x

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- 首段任一加强可原样合入全条件，保留全条件的每个尾部条目。 -/
theorem co_lcoll_prefix_l {ω κ δ Λ B R P Q p : M.Domain}
    (hw : M.IsOmega ω) (sub : M.MemberSubset δ Λ)
    (early : Lcoll_d I ω κ δ B R) (whole : Lcoll_d I ω κ Λ P Q) (pP : M.mem p P) :
    ∃ v, M.mem v B ∧ Co_lcoll_prefix_d δ p v ∧
      ∀ u, Below_d M B R B u v → ∃ r, Below_d M P Q P r p ∧ Below_d M P Q P r u := by
  let ρ : Env M 1 := ⟨fun _ => δ,fun _ => δ⟩
  let φ : UnarySchema 1 := {code := closedₛ co_lcoll_coordinate_m (.bound 1) .newest}
  obtain_dep ⟨v,hv⟩ := ZF.separation_exists_d Z φ ρ p
  have cut : Co_lcoll_prefix_d δ p v :=
    fun x => (hv x).trans (and_congr_right fun _ => readₛ co_lcoll_coordinate_sat_l Z.1 (ρ.push x) (.bound 1) .newest)
  have vsub : M.MemberSubset v p := fun x h => ((cut x).mp h).1
  have pc := (whole.1 p).mp pP
  have vB : M.mem v B := by
    refine (early.1 v).mpr ⟨
      ⟨fun w hw => pc.1.1 w (vsub w hw),fun x y z ⟨a,axy,av⟩ ⟨b,bxz,bv⟩ =>
        pc.1.2 x y z ⟨a,axy,vsub a av⟩ ⟨b,bxz,vsub b bv⟩⟩,?_,?_⟩
    · rintro x y ⟨w,wxy,wv⟩
      obtain_dep ⟨_,u,z,ξ,γ,wu,uz,ξδ⟩ := (cut w).mp wv
      obtain_dep ⟨η,ν,hx,_,νκ,yη⟩ := pc.2.1 x y ⟨w,wxy,vsub w wv⟩
      have eq := (kpair_injective_l M wu wxy).1
      exact_pack ⟨η,ν,hx,(kpair_injective_l M (eq ▸ uz) hx).1 ▸ ξδ,νκ,yη⟩
    · obtain_dep ⟨_,i⟩ := ZF.exists_inclusionInjection Z I vsub
      obtain_dep ⟨_,j⟩ := pc.2.2
      exact ZF.exists_compositionInjection Z I i j
  refine ⟨v,vB,cut,fun u uv => ?_⟩
  have uc := (early.1 u).mp uv.1
  have uP := (lcoll_on_sub_l K sub early whole).1 u uv.1
  have vu : M.MemberSubset v u := ((early.2.2 u v).mp uv.2.2).2.2
  obtain_dep ⟨r,hr⟩ := KP.exists_unionOfTwo K p u
  have cross x y z a b (axy : KPair_d M a x y) (bxz : KPair_d M b x z)
      (ap : M.mem a p) (bu : M.mem b u) : y = z := by
    obtain_dep ⟨ξ,γ,hx,ξδ,_,_⟩ := uc.2.1 x z ⟨b,bxz,bu⟩
    have au := vu a ((cut a).mpr ⟨ap,x,y,ξ,γ,axy,hx,ξδ⟩)
    exact uc.1.2 x y z ⟨a,axy,au⟩ ⟨b,bxz,bu⟩
  have graph : M.IsSetFunction I r := by
    refine ⟨fun w hw => ((hr w).mp hw).elim (pc.1.1 w) (uc.1.1 w),?_⟩
    rintro x y z ⟨a,axy,ar⟩ ⟨b,bxz,br⟩
    rcases (hr a).mp ar with ap | au <;> rcases (hr b).mp br with bp | bu
    · exact pc.1.2 x y z ⟨a,axy,ap⟩ ⟨b,bxz,bp⟩
    · exact cross x y z a b axy bxz ap bu
    · exact (cross x z y b a bxz axy bp au).symm
    · exact uc.1.2 x y z ⟨a,axy,au⟩ ⟨b,bxz,bu⟩
  have rP : M.mem r P := (whole.1 r).mpr ⟨graph,fun x y ⟨w,wxy,wr⟩ => by
    rcases (hr w).mp wr with wp | wu
    · exact pc.2.1 x y ⟨w,wxy,wp⟩
    · obtain_dep ⟨ξ,γ,hx,ξδ,γκ,yξ⟩ := uc.2.1 x y ⟨w,wxy,wu⟩
      exact ⟨ξ,γ,hx,sub ξ ξδ,γκ,yξ⟩,
    lcoll_card_union_two_omega_l CM hw pc.2.2 uc.2.2 hr⟩
  have rn : r ≠ P := fun e => KP.mem_irrefl_d K P (e ▸ rP)
  exact ⟨r,⟨rP,rn,(whole.2.2 r p).mpr ⟨rP,pP,fun x h => (hr x).mpr (.inl h)⟩⟩,
    ⟨rP,rn,(whole.2.2 r u).mpr ⟨rP,uP,fun x h => (hr x).mpr (.inr h)⟩⟩⟩

section
variable (J : kpair_convention_l.Interpretation M)

private set_predicate Co_lcoll_mem_conflict_d / co_lcoll_mem_conflict_m
    (ω κ δ Λ B R P Q s t p u r) in M using J, (Extensional M) :=
  ⟪Formula.satisfies_isOmega_iff(ω) ∧ Hartogs_d(κ,ω) ∧ δ ⊆ Λ ∧
    lcoll_on_sat_l(ω,κ,δ,B,R) ∧ lcoll_on_sat_l(ω,κ,Λ,P,Q) ∧
    name_sat_l(B,s) ∧ name_sat_l(B,t) ∧ u ∈ B ∧ p ∈ P ∧
    below_sat_l(P,Q,P,r,p) ∧ below_sat_l(P,Q,P,r,u) ∧
    mem_force_sat_l(P,Q,P,p,s,t) ∧
    ∀ a, below_sat_l(B,R,B,a,u) → ¬ mem_force_sat_l(B,R,B,a,s,t)⟫

end

/-- 同一实际泛型的首段与全段逐名一致，排除两个原名称的相反隶属证书。 -/
private theorem co_lcoll_mem_conflict_l {ω κ δ Λ B R P Q s t p u r : M.Domain}
    (data : Co_lcoll_mem_conflict_d I ω κ δ Λ B R P Q s t p u r)
    {G : M.Domain → Prop} (g : Generic_d M P Q P G) (rg : G r) : False := by
  obtain_dep ⟨hw,hκ,sub,early,whole,ns,nt,uB,pP,rp,ru,yes,no⟩ := data
  let O := (lcoll_on_order_l Z whole).1
  let O₀ := (lcoll_on_order_l Z early).1
  have incl := lcoll_on_sub_l K sub early whole
  have pg := g.upward r p rg pP rp.2.2
  have ug := g.upward r u rg (incl.1 u uB) ru.2.2
  obtain_dep ⟨U,gu,_,_,_,_,j,_,_,agree,_,_,_,_,_,_,ji,jf,_,_,vals⟩ :=
    co_lcoll_factor_over_l CM hw hκ sub early whole g
  have uu := (agree u uB).mpr ug
  obtain_dep ⟨x,vx⟩ := name_value_l (R := R) (z := B) (U := U) ns
  obtain_dep ⟨y,vy⟩ := name_value_l (R := R) (z := B) (U := U) nt
  have value k x' (v : Qval_d M B R B U k x') : Qval_d M P Q P G k (j x') := by
    obtain_dep ⟨a,va⟩ := name_value_l (R := Q) (z := P) (U := G) (incl.2.2.2.2 k (qval_name_l v))
    exact (vals k x' a v va).symm ▸ va
  have h := (qval_mem_forcing_l O Z g (value s x vx) (value t y vy)).mp ⟨p,pg,yes⟩
  have xy := (image_member_l j ji jf).mp h
  obtain_dep ⟨a,au,mem⟩ := (qval_mem_forcing_l O₀ Z gu vx vy).mpr xy
  obtain_dep ⟨d,du,da,du'⟩ := gu.directed a u au uu
  have dB := gu.proper d du
  exact no d ⟨dB.1,dB.2,du'⟩ ((regular_mem_l O₀ s t).1 a d (gu.proper a au).1 ⟨dB.1,dB.2,da⟩ mem)

/-- 地面主条件对两个首段名称的隶属力迫降为其真实首段限制上的力迫。 -/
theorem co_lcoll_prefix_mem_l {ω κ δ Λ B R P Q p s t : M.Domain}
    (hw : M.IsOmega ω) (hκ : M.IsHartogsNumber I κ ω) (sub : M.MemberSubset δ Λ)
    (early : Lcoll_d I ω κ δ B R) (whole : Lcoll_d I ω κ Λ P Q)
    (pP : M.mem p P) (ns : Name_d M B s) (nt : Name_d M B t)
    (yes : Mem_force_d M P Q P p s t) :
    ∃ v, M.mem v B ∧ Co_lcoll_prefix_d δ p v ∧ Mem_force_d M B R B v s t := by
  obtain_dep ⟨v,vB,cut,join⟩ := co_lcoll_prefix_l CM hw sub early whole pP
  refine ⟨v,vB,cut,?_⟩
  apply Classical.byContradiction
  intro no
  let O₀ := (lcoll_on_order_l Z early).1
  obtain_dep ⟨u,uv,neg⟩ := regular_neg_witness_l (regular_mem_l O₀ s t) vB
    (fun e => KP.mem_irrefl_d K B (e ▸ vB)) no
  obtain_dep ⟨r,rp,ru⟩ := join u uv
  let ρ : Env M 13 := ⟨fun i => [ω,κ,δ,Λ,B,R,P,Q,s,t,p,u,r].get i,fun _ => r⟩
  let φ : Formula 1 13 := co_lcoll_mem_conflict_m (.bound 0) (.bound 1) (.bound 2) (.bound 3)
    (.bound 4) (.bound 5) (.bound 6) (.bound 7) (.bound 8) (.bound 9) (.bound 10) (.bound 11) (.bound 12)
  have closed : φ.FreeClosed :=
    co_lcoll_mem_conflict_m_freeClosed _ _ _ _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have bad : Formula.satisfies ρ φ := (co_lcoll_mem_conflict_sat_l I Z.1 ρ
    (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6)
    (.bound 7) (.bound 8) (.bound 9) (.bound 10) (.bound 11) (.bound 12)).mpr
      ⟨hw,hκ,sub,early,whole,ns,nt,uv.1,pP,rp,ru,yes,neg⟩
  exact source_of_generics_theory_l (Γ := ZFC) φ .falsum closed trivial (.bound 6) (.bound 7)
    (.bound 6) (.bound 12) rfl rfl rfl rfl (fun N ZN CN η _ h G g rg => by
      have data := (co_lcoll_mem_conflict_sat_l (kp_pair_l (ZF.modelsKP ZN)) ZN.1 η
        (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6)
        (.bound 7) (.bound 8) (.bound 9) (.bound 10) (.bound 11) (.bound 12)).mp h
      exact (Formula.satisfies_falsum_iff η).mpr (co_lcoll_mem_conflict_l CN data g rg))
    Z CM ρ (lcoll_on_order_l Z whole).1 rp.1 rp.2.1 bad

end YesMetaZFC.SetTheory.Pmax
end _merged_0_PreparationPrefixForce

section _merged_1_PreparationBadHullRecovery
/-! # 在接受预算条件的泛型中恢复原坏壳投影 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Ideal Prep Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 中段的原投影和预算段的平稳交可在任意接受 q 的实际泛型中同时求值。
    由此取得同一扩张中的平稳交子集，每一点都读取原坏壳名称的实际值。 -/
theorem co_lcoll_bad_proj_recover_l {ω κ γ ζ C S L Q b c μ s ν σ τ r q : M.Domain}
    (hw : M.IsOmega ω) (hκ : M.IsHartogsNumber I κ ω) (sub : M.MemberSubset γ ζ)
    (middle : Lcoll_d I ω κ γ C S) (bounded : Lcoll_d I ω κ ζ L Q)
    (empty : ∀ x, ¬ M.mem x b) (check : Check_d M b κ c)
    (nμ : Name_d M C μ) (ns : Name_d M C s) (nν : Name_d M C ν) (nσ : Name_d M C σ)
    (nτ : Name_d M L τ) (rC : M.mem r C)
    (proj : Forces_d M C S C co_bad_proj_m (co_bad_proj_env_l c μ s ν σ) r)
    (qr : Below_d M L Q L q r)
    (hit : Forces_d M L Q L (ns_inter_stat_m (.bound 0) (.bound 1) (.bound 2) : Formula 1 3)
      ⟨Fin.cases c (Fin.cases σ (fun _ => τ)),fun _ => L⟩ q)
    {G : M.Domain → Prop} (g : Generic_d M L Q L G) (qG : G q) :
    let E := extension_l M Z L Q L G
    let IE := kp_pair_l (ZF.modelsKP (preserves_zf_l (lcoll_on_order_l Z bounded).1 Z g))
    ∃ (e : M.Domain → E.Domain) (H D f T Y X : E.Domain),
      Qval_d M L Q L G c (e κ) ∧
      Qval_d M L Q L G μ H ∧ Qval_d M L Q L G s D ∧ Qval_d M L Q L G ν f ∧
      Qval_d M L Q L G σ T ∧ Qval_d M L Q L G τ Y ∧
      Co_bad_projection_d IE (e κ) H D f T ∧
      Oc_stationary_d (e κ) X ∧ E.MemberSubset X T ∧ E.MemberSubset X Y := by
  let Oγ := (lcoll_on_order_l Z middle).1
  let O := (lcoll_on_order_l Z bounded).1
  let E := extension_l M Z L Q L G
  let ZE := preserves_zf_l O Z g
  have incl := lcoll_on_sub_l (ZF.modelsKP Z) sub middle bounded
  obtain_dep ⟨U,gu,d,p,a,e,j,du,pg,agree,av,ev,_,_,_,_,ji,jf,jc,keep,values⟩ :=
    co_lcoll_factor_over_l CM hw hκ sub middle bounded g
  let F := extension_l M Z C S C U
  let ZF₀ := preserves_zf_l Oγ Z gu
  obtain_dep ⟨_,bγ,ebγ,bγC,top⟩ := lcoll_on_order_l Z middle
  have beq : bγ = b := Z.1.eq_of_same_members _ _ fun x =>
    ⟨fun h => (ebγ x h).elim,fun h => (empty x h).elim⟩
  have bU : U b := beq ▸ gu.upward d bγ du bγC (top d (gu.proper d du).1)
  have rU := (agree r rC).mpr (g.upward q r qG (incl.1 r rC) qr.2.2)
  have cv := check_map_change_l Oγ Z gu du bU a av κ c check
  obtain_dep ⟨H,vH⟩ := name_value_l (R := S) (z := C) (U := U) nμ
  obtain_dep ⟨D,vD⟩ := name_value_l (R := S) (z := C) (U := U) ns
  obtain_dep ⟨f,vf⟩ := name_value_l (R := S) (z := C) (U := U) nν
  obtain_dep ⟨T,vT⟩ := name_value_l (R := S) (z := C) (U := U) nσ
  have image t X (v : Qval_d M C S C U t X) : Qval_d M L Q L G t (j X) := by
    obtain_dep ⟨Y,hY⟩ := name_value_l (R := Q) (z := L) (U := G) (incl.2.2.2.2 t (qval_name_l v))
    exact (values t X Y v hY).symm ▸ hY
  have cv' : Qval_d M L Q L G c (e κ) := jc κ ▸ image c (a κ) cv
  let ξ := co_bad_proj_env_l (N := F) (a κ) H D f T
  have read : ∀ i, Qval_d M C S C U ((co_bad_proj_env_l c μ s ν σ).bound i) (ξ.bound i) :=
    Fin.cases cv (Fin.cases vH (Fin.cases vD (Fin.cases vf (fun _ => vT))))
  have closed : co_bad_proj_m.FreeClosed := co_bad_projection_m_freeClosed _ _ _ _ _ rfl rfl rfl rfl rfl
  have sat := (forcing_closed_truth_l Z Oγ gu co_bad_proj_m closed (co_bad_proj_env_l c μ s ν σ)
    ξ read).mp ⟨r,rU,proj⟩
  have d : Co_bad_projection_d (kp_pair_l (ZF.modelsKP ZF₀)) (a κ) H D f T :=
    (co_bad_projection_sat_l (kp_pair_l (ZF.modelsKP ZF₀)) ZF₀.1 ξ
      (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)).mp sat
  have kept := (keep T).mp d.2.1
  rw [← jc κ] at kept
  have d' : Co_bad_projection_d (kp_pair_l (ZF.modelsKP ZE)) (e κ) (j H) (j D) (j f) (j T) :=
    jc κ ▸ co_bad_projection_image_l ZF₀ ZE j ji jf d kept
  obtain_dep ⟨Y,vY⟩ := name_value_l (R := Q) (z := L) (U := G) nτ
  let φ : Formula 1 3 := ns_inter_stat_m (.bound 0) (.bound 1) (.bound 2)
  let ρ : Env M 3 := ⟨Fin.cases c (Fin.cases σ (fun _ => τ)),fun _ => L⟩
  let ξ' : Env E 3 := ⟨Fin.cases (e κ) (Fin.cases (j T) (fun _ => Y)),fun _ => Y⟩
  have h := (forcing_closed_truth_l Z O g φ (ns_inter_stat_closed_l _ _ _ rfl rfl rfl) ρ ξ'
    (Fin.cases cv' (Fin.cases (image σ T vT) (fun _ => vY)))).mp ⟨q,qG,hit⟩
  obtain_dep ⟨X,st,sT,sY⟩ := (ns_inter_stat_sat_l ξ' (.bound 0) (.bound 1) (.bound 2)).mp h
  exact_pack ⟨e,j H,j D,j f,j T,Y,X,cv',image μ H vH,image s D vD,image ν f vf,image σ T vT,vY,d',st,sT,sY⟩

/-- 在任意较长的实际坍缩中恢复同一个坏壳投影和有界平稳交。
    全程沿同一个真实限制，逐名识别其值。 -/
theorem co_lcoll_bad_proj_over_l {ω κ γ ζ Λ C S L Q P R b c μ s ν σ τ r q : M.Domain}
    (hw : M.IsOmega ω) (hκ : M.IsHartogsNumber I κ ω)
    (sub : M.MemberSubset γ ζ) (sub' : M.MemberSubset ζ Λ)
    (middle : Lcoll_d I ω κ γ C S) (bounded : Lcoll_d I ω κ ζ L Q)
    (whole : Lcoll_d I ω κ Λ P R) (empty : ∀ x, ¬ M.mem x b) (check : Check_d M b κ c)
    (nμ : Name_d M C μ) (ns : Name_d M C s) (nν : Name_d M C ν) (nσ : Name_d M C σ)
    (nτ : Name_d M L τ) (rC : M.mem r C)
    (proj : Forces_d M C S C co_bad_proj_m (co_bad_proj_env_l c μ s ν σ) r)
    (qr : Below_d M L Q L q r)
    (hit : Forces_d M L Q L (ns_inter_stat_m (.bound 0) (.bound 1) (.bound 2) : Formula 1 3)
      ⟨Fin.cases c (Fin.cases σ (fun _ => τ)),fun _ => L⟩ q)
    {G : M.Domain → Prop} (g : Generic_d M P R P G) (qg : G q) (bg : G b)
    (e : M.Domain → (extension_l M Z P R P G).Domain)
    (ev : ∀ x t, Check_d M b x t → Qval_d M P R P G t (e x)) :
    let E := extension_l M Z P R P G
    let IE := kp_pair_l (ZF.modelsKP (preserves_zf_l (lcoll_on_order_l Z whole).1 Z g))
    ∃ H D f T Y X : E.Domain,
      Qval_d M P R P G μ H ∧ Qval_d M P R P G s D ∧ Qval_d M P R P G ν f ∧
      Qval_d M P R P G σ T ∧ Qval_d M P R P G τ Y ∧
      Co_bad_projection_d IE (e κ) H D f T ∧
      Oc_stationary_d (e κ) X ∧ E.MemberSubset X T ∧ E.MemberSubset X Y := by
  let O := (lcoll_on_order_l Z whole).1
  let OL := (lcoll_on_order_l Z bounded).1
  let E := extension_l M Z P R P G
  have incl := lcoll_on_sub_l (ZF.modelsKP Z) sub' bounded whole
  obtain_dep ⟨U,gu,d,p,a,e₀,j,du,pg,agree,av,ev₀,_,_,_,_,ji,jf,jc,keep,values⟩ :=
    co_lcoll_factor_over_l CM hw hκ sub' bounded whole g
  have qb := (agree q qr.1).mpr qg
  obtain_dep ⟨a₀,H,D,f,T,Y,X,vκ,vH,vD,vf,vT,vY,old,stat,sT,sY⟩ :=
    co_lcoll_bad_proj_recover_l CM hw hκ sub middle bounded empty check nμ ns nν nσ nτ rC proj qr hit gu qb
  obtain_dep ⟨_,b₀,eb,b₀L,top⟩ := lcoll_on_order_l Z bounded
  have beq : b₀ = b := Z.1.eq_of_same_members _ _ fun x => ⟨fun h => (eb x h).elim,fun h => (empty x h).elim⟩
  have bu : U b := beq ▸ gu.upward d b₀ du b₀L (top d (gu.proper d du).1)
  have kEq : a₀ κ = a κ := qval_unique_l vκ (check_map_change_l OL Z gu du bu a av κ c check)
  have eEq : e₀ κ = e κ := (gval_check_map_l O Z g pg e₀ ev₀ κ (e κ)).mp
    ((gval_check_map_l O Z g bg e ev κ (e κ)).mpr rfl)
  have jk : j (a κ) = e κ := (jc κ).trans eEq
  have eval t A (v : Qval_d M L Q L U t A) : Qval_d M P R P G t (j A) := by
    obtain_dep ⟨A',v'⟩ := name_value_l (R := R) (z := P) (U := G) (incl.2.2.2.2 t (qval_name_l v))
    exact (values t A A' v v').symm ▸ v'
  have old' : Co_bad_projection_d (kp_pair_l (ZF.modelsKP (preserves_zf_l OL Z gu))) (a κ) H D f T :=
    kEq ▸ old
  have stT := (keep T).mp old'.2.1
  rw [← jc κ] at stT
  have proj' := co_bad_projection_image_l (preserves_zf_l OL Z gu) (preserves_zf_l O Z g) j ji jf old' stT
  have submap {A B} (h : (extension_l M Z L Q L U).MemberSubset A B) : E.MemberSubset (j A) (j B) := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := (jf A x).mp hx
    exact (jf B (j y)).mpr ⟨y,h y hy,rfl⟩
  exact_pack ⟨j H,j D,j f,j T,j Y,j X,eval μ H vH,eval s D vD,eval ν f vf,eval σ T vT,eval τ Y vY,
    jk ▸ proj',eEq ▸ (keep X).mp (kEq ▸ stat),submap sT,submap sY⟩

end YesMetaZFC.SetTheory.Pmax
end _merged_1_PreparationBadHullRecovery

section _merged_2_PreparationBadHullMaster
/-! # 反例主条件同时力迫原壳的坏性与命中见证 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Ideal Prep Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 较长坍缩中的同一个主条件固定两个原关系：首段名字池属于坏壳目录，
    壳的地面迹属于对应的原阵列名称。 -/
theorem co_lcoll_bad_master_l {ω κ δ γ ζ Λ B R C S L Q P J b c μ s ν σ τ r q V K : M.Domain}
    (hw : M.IsOmega ω) (hκ : M.IsHartogsNumber I κ ω)
    (δγ : M.MemberSubset δ γ) (γζ : M.MemberSubset γ ζ) (ζΛ : M.MemberSubset ζ Λ)
    (early : Lcoll_d I ω κ δ B R) (middle : Lcoll_d I ω κ γ C S)
    (bounded : Lcoll_d I ω κ ζ L Q) (whole : Lcoll_d I ω κ Λ P J)
    (empty : ∀ x, ¬ M.mem x b) (check : Check_d M b κ c)
    (nμ : Ng_name_d M B V μ) (ns : Name_d M B s)
    (nν : Name_d M C ν) (nσ : Name_d M C σ) (nτ : Name_d M L τ) (rC : M.mem r C)
    (proj : Forces_d M C S C co_bad_proj_m (co_bad_proj_env_l c μ s ν σ) r)
    (qr : Below_d M L Q L q r)
    (hit : Forces_d M L Q L (ns_inter_stat_m (.bound 0) (.bound 1) (.bound 2) : Formula 1 3)
      ⟨Fin.cases c (Fin.cases σ (fun _ => τ)),fun _ => L⟩ q)
    (κK : M.MemberSubset κ K) (PK : M.MemberSubset P K) (VK : M.MemberSubset V K)
    {G : M.Domain → Prop} (g : Generic_d M P J P G) (qg : G q) (bg : G b)
    (e : M.Domain → (extension_l M Z P J P G).Domain) (ei : Function.Injective e)
    (ef : ∀ a y, (extension_l M Z P J P G).mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    (ev : ∀ a t, Check_d M b a t → Qval_d M P J P G t (e a))
    {C₀ : (extension_l M Z P J P G).Domain}
    (club : Cc_club_d (kp_pair_l (ZF.modelsKP (preserves_zf_l (lcoll_on_order_l Z whole).1 Z g)))
      (e ω) (e K) C₀) :
    ∃ α X X₀ A p₂ p₀ μ₀ a, M.mem α κ ∧ M.MemberSubset X K ∧ M.CardinalLessOrEqual I X ω ∧
      (extension_l M Z P J P G).mem (e X) C₀ ∧ M.mem q X ∧
      (∀ β, M.mem β κ → (M.mem β X ↔ M.mem β α)) ∧
      (∀ x, M.mem x X₀ ↔ M.mem x X ∧ M.mem x V) ∧ M.CardinalLessOrEqual I X₀ ω ∧
      (∀ p, M.mem p A ↔ M.mem p X ∧ G p) ∧ M.CardinalLessOrEqual I A ω ∧
      Below_d M P J P p₂ q ∧ Mstr_d M P J P X p₂ ∧
      (∀ p, M.mem p A → Below_d M P J P p₂ p) ∧
      Ng_name_d M B X₀ μ₀ ∧ Check_d M b α a ∧
      Mem_force_d M P J P p₂ μ₀ s ∧ Mem_force_d M P J P p₂ a τ ∧
      M.mem p₀ B ∧ Co_lcoll_prefix_d δ p₂ p₀ ∧ Mem_force_d M B R B p₀ μ₀ s := by
  let O := (lcoll_on_order_l Z whole).1
  let E := extension_l M Z P J P G
  let K₀ := ZF.modelsKP Z
  have inC := lcoll_on_sub_l K₀ δγ early middle
  obtain_dep ⟨H,D,f,T,Y,U,vH,vD,_,_,vY,pr,stat,sT,sY⟩ :=
    co_lcoll_bad_proj_over_l CM hw hκ γζ ζΛ middle bounded whole empty check
      (inC.2.2.2.2 μ nμ.1) (inC.2.2.2.2 s ns) nν nσ nτ rC proj qr hit g qg bg e ev
  obtain_dep ⟨_,b₀,eb,b₀B,_⟩ := lcoll_on_order_l Z early
  have bB : M.mem b B := (Z.1.eq_of_same_members b₀ b
    (fun x => ⟨fun h => (eb x h).elim,fun h => (empty x h).elim⟩)) ▸ b₀B
  have δΛ : M.MemberSubset δ Λ := fun x hx => ζΛ x (γζ x (δγ x hx))
  obtain_dep ⟨α,X,X₀,A,Bad,ακ,αY,bD,xK,xsmall,xC,qX,tr,read₀,small₀,pool,readA,smallA,master⟩ :=
    co_lcoll_master_bad_pool_l CM hw hκ δΛ early whole bB κK PK VK g bg qg e ei ef ev nμ vH pr stat sT sY club
  obtain ⟨μ₀,nμ₀⟩ := ng_name_exists_l M Z B X₀
  have nt := (lcoll_on_sub_l K₀ δΛ early whole).2.2.2.2 μ₀ nμ₀.1
  obtain ⟨Z₀,vZ₀⟩ := name_value_l (R := J) (z := P) (U := G) nt
  have eq : Z₀ = Bad := (preserves_zf_l O Z g).1.eq_of_same_members _ _ fun x =>
    (co_lcoll_pool_val_l CM O g bB bg nμ₀ vZ₀ x).trans (pool x).symm
  have vBad : Qval_d M P J P G μ₀ Bad := eq ▸ vZ₀
  obtain_dep ⟨a,ha,_,_⟩ := zf_check_l M Z (g.proper b bg).1 α
  have va := ev α a ha
  let φ : Formula 1 4 := .conj (.mem (.bound 0) (.bound 1)) (.mem (.bound 2) (.bound 3))
  have closed : φ.FreeClosed := ⟨⟨rfl,rfl⟩,rfl,rfl⟩
  let ρ : Env M 4 := ⟨Fin.cases μ₀ (Fin.cases s (Fin.cases a (fun _ => τ))),fun _ => μ₀⟩
  let ξ : Env E 4 := ⟨Fin.cases Bad (Fin.cases D (Fin.cases (e α) (fun _ => Y))),fun _ => Bad⟩
  have vals : ∀ i, Qval_d M P J P G (ρ.bound i) (ξ.bound i) :=
    Fin.cases vBad (Fin.cases vD (Fin.cases va (fun _ => vY)))
  have sat : Formula.satisfies ξ φ := (Formula.satisfies_conj_iff ..).mpr
    ⟨(Formula.satisfies_mem_iff ..).mpr bD,(Formula.satisfies_mem_iff ..).mpr αY⟩
  obtain_dep ⟨p,pg,force⟩ := (forcing_closed_truth_l Z O g φ closed ρ ξ vals).mpr sat
  obtain_dep ⟨p₂,p₂p,p₂q,pm,lower⟩ := master p pg
  have names : ∀ t : Term 4, Name_d M P (t.eval ρ) := fun t => by
    cases t with
    | free _ => exact nt
    | bound i => exact Fin.cases nt (Fin.cases (qval_name_l vD)
        (Fin.cases (qval_name_l va) (fun _ => qval_name_l vY))) i
  have fv := (forces_regular_l O Z φ ρ names).1 p p₂ (g.proper p pg).1 p₂p force
  obtain_dep ⟨m,n⟩ := (forces_conj_l (.mem (.bound 0) (.bound 1)) (.mem (.bound 2) (.bound 3)) ρ p₂).mp fv
  have m₂ : Mem_force_d M P J P p₂ μ₀ s := (forces_mem_l Z.1 (.bound 0) (.bound 1) ρ p₂).mp m
  obtain_dep ⟨p₀,p₀B,cut,force₀⟩ := co_lcoll_prefix_mem_l CM hw hκ δΛ early whole p₂q.1 nμ₀.1 ns m₂
  exact_pack ⟨α,X,X₀,A,p₂,p₀,μ₀,a,ακ,xK,xsmall,xC,qX,tr,read₀,small₀,readA,smallA,p₂q,pm,lower,nμ₀,ha,m₂,
    (forces_mem_l Z.1 (.bound 2) (.bound 3) ρ p₂).mp n,p₀B,cut,force₀⟩

end YesMetaZFC.SetTheory.Pmax
end _merged_2_PreparationBadHullMaster
