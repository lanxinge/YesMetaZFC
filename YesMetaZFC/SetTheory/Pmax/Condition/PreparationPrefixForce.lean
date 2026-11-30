import YesMetaZFC.SetTheory.Pmax.Condition.PreparationLevyFactor
import YesMetaZFC.Model.Forcing.Reflection.Criterion

/-! # 将两个首段名称的真实隶属力迫降回首段 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Prep Model.Forcing.Internal
universe u
variable {M : Structure.{u}}

private set_predicate Co_lcoll_coordinate_d / co_lcoll_coordinate_m (δ x) in M using (Extensional M) :=
  ⟪∃ u y ξ γ, kpair0_sat_l(x,u,y) ∧ kpair0_sat_l(u,ξ,γ) ∧ ξ ∈ δ⟫

/-- 实际集合 (u) 恰由原条件在首段坐标上的条目组成。 -/
def Co_lcoll_prefix_d (δ p u : M.Domain) : Prop :=
  ∀ x, M.mem x u ↔ M.mem x p ∧ Co_lcoll_coordinate_d δ x

variable (CM : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l CM
local notation "K" => ZF.modelsKP Z
local notation "I" => kp_pair_l K

/-- 首段任一加强可原样合入全条件，保留全条件的每个尾部条目。 -/
theorem co_lcoll_prefix_l {ω κ δ Λ B R P Q p : M.Domain}
    (hw : M.IsOmega ω) (sub : M.MemberSubset δ Λ)
    (early : Lcoll_d I ω κ δ B R) (whole : Lcoll_d I ω κ Λ P Q) (pP : M.mem p P) :
    ∃ v, M.mem v B ∧ Co_lcoll_prefix_d δ p v ∧
      ∀ u, Below_d M B R B u v → ∃ r, Below_d M P Q P r p ∧ Below_d M P Q P r u := by
  let ρ : Env M 1 := ⟨fun _ => δ,fun _ => δ⟩
  let φ : UnarySchema 1 := {code := closedₛ co_lcoll_coordinate_m (.bound 1) .newest}
  obtain ⟨v,hv⟩ := ZF.separation_exists_d Z φ ρ p
  have cut : Co_lcoll_prefix_d δ p v :=
    fun x => (hv x).trans (and_congr_right fun _ => readₛ co_lcoll_coordinate_sat_l Z.1 (ρ.push x) (.bound 1) .newest)
  have vsub : M.MemberSubset v p := fun x h => ((cut x).mp h).1
  have pc := (whole.1 p).mp pP
  have vB : M.mem v B := by
    refine (early.1 v).mpr ⟨
      ⟨fun w hw => pc.1.1 w (vsub w hw),fun x y z ⟨a,axy,av⟩ ⟨b,bxz,bv⟩ =>
        pc.1.2 x y z ⟨a,axy,vsub a av⟩ ⟨b,bxz,vsub b bv⟩⟩,?_,?_⟩
    · rintro x y ⟨w,wxy,wv⟩
      obtain ⟨_,u,z,ξ,γ,wu,uz,ξδ⟩ := (cut w).mp wv
      obtain ⟨η,ν,hx,_,νκ,yη⟩ := pc.2.1 x y ⟨w,wxy,vsub w wv⟩
      have eq := (kpair_injective_l M wu wxy).1
      exact ⟨η,ν,hx,(kpair_injective_l M (eq ▸ uz) hx).1 ▸ ξδ,νκ,yη⟩
    · obtain ⟨_,i⟩ := ZF.exists_inclusionInjection Z I vsub
      obtain ⟨_,j⟩ := pc.2.2
      exact ZF.exists_compositionInjection Z I i j
  refine ⟨v,vB,cut,fun u uv => ?_⟩
  have uc := (early.1 u).mp uv.1
  have uP := (lcoll_on_sub_l K sub early whole).1 u uv.1
  have vu : M.MemberSubset v u := ((early.2.2 u v).mp uv.2.2).2.2
  obtain ⟨r,hr⟩ := KP.exists_unionOfTwo K p u
  have cross x y z a b (axy : KPair_d M a x y) (bxz : KPair_d M b x z)
      (ap : M.mem a p) (bu : M.mem b u) : y = z := by
    obtain ⟨ξ,γ,hx,ξδ,_,_⟩ := uc.2.1 x z ⟨b,bxz,bu⟩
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
    · obtain ⟨ξ,γ,hx,ξδ,γκ,yξ⟩ := uc.2.1 x y ⟨w,wxy,wu⟩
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
  obtain ⟨hw,hκ,sub,early,whole,ns,nt,uB,pP,rp,ru,yes,no⟩ := data
  let O := (lcoll_on_order_l Z whole).1
  let O₀ := (lcoll_on_order_l Z early).1
  have incl := lcoll_on_sub_l K sub early whole
  have pg := g.upward r p rg pP rp.2.2
  have ug := g.upward r u rg (incl.1 u uB) ru.2.2
  obtain ⟨U,gu,_,_,_,_,j,_,_,agree,_,_,_,_,_,_,ji,jf,_,_,vals⟩ :=
    co_lcoll_factor_over_l CM hw hκ sub early whole g
  have uu := (agree u uB).mpr ug
  obtain ⟨x,vx⟩ := name_value_l (R := R) (z := B) (U := U) ns
  obtain ⟨y,vy⟩ := name_value_l (R := R) (z := B) (U := U) nt
  have value k x' (v : Qval_d M B R B U k x') : Qval_d M P Q P G k (j x') := by
    obtain ⟨a,va⟩ := name_value_l (R := Q) (z := P) (U := G) (incl.2.2.2.2 k (qval_name_l v))
    exact (vals k x' a v va).symm ▸ va
  have h := (qval_mem_forcing_l O Z g (value s x vx) (value t y vy)).mp ⟨p,pg,yes⟩
  have xy := (image_member_l j ji jf).mp h
  obtain ⟨a,au,mem⟩ := (qval_mem_forcing_l O₀ Z gu vx vy).mpr xy
  obtain ⟨d,du,da,du'⟩ := gu.directed a u au uu
  have dB := gu.proper d du
  exact no d ⟨dB.1,dB.2,du'⟩ ((regular_mem_l O₀ s t).1 a d (gu.proper a au).1 ⟨dB.1,dB.2,da⟩ mem)

/-- 地面主条件对两个首段名称的隶属力迫降为其真实首段限制上的力迫。 -/
theorem co_lcoll_prefix_mem_l {ω κ δ Λ B R P Q p s t : M.Domain}
    (hw : M.IsOmega ω) (hκ : M.IsHartogsNumber I κ ω) (sub : M.MemberSubset δ Λ)
    (early : Lcoll_d I ω κ δ B R) (whole : Lcoll_d I ω κ Λ P Q)
    (pP : M.mem p P) (ns : Name_d M B s) (nt : Name_d M B t)
    (yes : Mem_force_d M P Q P p s t) :
    ∃ v, M.mem v B ∧ Co_lcoll_prefix_d δ p v ∧ Mem_force_d M B R B v s t := by
  obtain ⟨v,vB,cut,join⟩ := co_lcoll_prefix_l CM hw sub early whole pP
  refine ⟨v,vB,cut,?_⟩
  apply Classical.byContradiction
  intro no
  let O₀ := (lcoll_on_order_l Z early).1
  obtain ⟨u,uv,neg⟩ := regular_neg_witness_l (regular_mem_l O₀ s t) vB
    (fun e => KP.mem_irrefl_d K B (e ▸ vB)) no
  obtain ⟨r,rp,ru⟩ := join u uv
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
