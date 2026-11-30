import YesMetaZFC.SetTheory.Pmax.Condition.PreparationWoodinRows
import YesMetaZFC.SetTheory.Pmax.Condition.PreparationPartitionNames
import YesMetaZFC.SetTheory.Pmax.Condition.PreparationReflectedPartition
import YesMetaZFC.SetTheory.Pmax.Condition.LevyMAPreparation
import YesMetaZFC.SetTheory.Ideal.CCCPrecipitous

/-! # Woodin 坍缩后的实际非平稳理想是 precipitous -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Ideal Prep LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l CM
local notation "K" => ZF.modelsKP Z
local notation "I" => kp_pair_l K

/-- 一个低秩 nice 名称的每个支撑坐标都低于同一个较早秩段。
    因而这个名称本身在任何覆盖该段的初段坍缩中仍然是 nice 名称。 -/
private theorem co_nice_early_l {ω κ η V B R b s : M.Domain}
    (reg : M.IsLimitOrdinal η) (rank : V_d I η V) (col : Lcoll_d I ω κ η B R)
    (sV : M.mem s V) (nice : Lcoll_nice_sub_d M b κ B s) :
    ∃ ν, M.mem ν η ∧ ∀ δ B₀ R₀, M.IsOrdinal δ → M.mem ν δ →
      Lcoll_d I ω κ δ B₀ R₀ → Lcoll_nice_sub_d M b κ B₀ s := by
  obtain ⟨ν,W,νη,rankν,sW⟩ := (ZF.v_limit_mem_l I Z rank reg.2.2 s).mp sV
  have tr := v_transitive_l I rankν
  refine ⟨ν,νη,fun δ B₀ R₀ oδ νδ early q qs => ?_⟩
  obtain ⟨α,c,p,ακ,cc,pB,_,pair⟩ := nice q qs
  have pW := (pair.mem_l M tr (tr _ sW q qs)).2
  have pCond := (col.1 p).mp pB
  have pB₀ : M.mem p B₀ := (early.1 p).mpr ⟨pCond.1,fun u y uy => by
    obtain ⟨ξ,γ,int,ξη,γκ,yξ⟩ := pCond.2.1 u y uy
    have ξW := (int.mem_l M tr (rd_entry_transitive_l tr pW uy).1).1
    have ξν := ZF.v_ordinal_height_l Z rankν (reg.1.mem ξη) ξW
    exact ⟨ξ,γ,int,oδ.transitive ν νδ ξ ξν,γκ,yξ⟩,pCond.2.2⟩
  exact ⟨α,c,p,ακ,cc,pB₀,fun h => KP.mem_irrefl_d K B₀ (h ▸ pB₀),pair⟩

/-- 任意实际 Lévy 泛型中的非平稳理想满足分割列刻画。
    对起始正集和整列分割统一选取中间坍缩，捕获的成员沿原名称回到外层分割。 -/
theorem co_lcoll_precipitous_l {ω κ η V B R b : M.Domain}
    (hw : M.IsOmega ω) (hκ : M.IsHartogsNumber I κ ω) (wd : Woodin_d I η)
    (rank : V_d I η V) (col : Lcoll_d I ω κ η B R)
    (empty : ∀ x, ¬ M.mem x b) {G : M.Domain → Prop} (g : Generic_d M B R B G)
    (bg : G b)
    (e : M.Domain → (extension_l M Z B R B G).Domain) (ei : Function.Injective e)
    (ef : ∀ a y, (extension_l M Z B R B G).mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    (ev : ∀ a t, Check_d M b a t → Qval_d M B R B G t (e a))
    {J : (extension_l M Z B R B G).Domain} (ns : Ns_ideal_d (e κ) J) :
    Id_precipitous_d (e ω) (e κ) J := by
  let O := (lcoll_on_order_l Z col).1
  let E := extension_l M Z B R B G
  let ZE := preserves_zf_l O Z g
  obtain ⟨wη,rη,sη,_,_,κη⟩ := woodin_inaccessible_above_omega1_l CM hw hκ wd
  let oη := rη.isCardinal.1
  have bB := (g.proper b bg).1
  obtain ⟨_,b₀,emp,_,top₀⟩ := lcoll_on_order_l Z col
  have eqb := Z.1.eq_of_same_members b₀ b (fun x => iff_of_false (emp x) (empty x))
  have top : ∀ p, M.mem p B → Entry_d M p b R := eqb ▸ top₀
  intro S F seq
  obtain ⟨s,A,ns₀,sV,sS,array,exactRow⟩ := co_lcoll_partition_names_l CM hw wη hκ κη rη sη
    rank col O bB empty top g bg e ei ef ev ns seq
  obtain ⟨ν,νη,earlier⟩ := co_nice_early_l CM rη.isLimitOrdinal rank col sV ns₀
  obtain ⟨k,ck,_,_⟩ := zf_check_l M Z bB κ
  obtain ⟨δ,δη,κδ,νδ,rδ,_,B₀,R₀,early,rows⟩ :=
    co_lcoll_woodin_semiproper_l CM hw hκ wd rank νη col empty ck array
  have sub := oη.transitive.memberSubset δη
  let O₀ := (lcoll_on_order_l Z early).1
  obtain ⟨G₀,g₀,t,p,a,d,j,tg,pg,agree,av,dv,ai,af,di,df,ji,jf,ground,stat,value⟩ :=
    co_lcoll_factor_over_l CM hw hκ sub early col g
  let D := extension_l M Z B₀ R₀ B₀ G₀
  obtain ⟨_,u,eu,ub,ut⟩ := lcoll_on_order_l Z early
  have uEq : u = b := Z.1.eq_of_same_members u b (fun x => iff_of_false (eu x) (empty x))
  have Otop : ∀ q, M.mem q B₀ → Entry_d M q b R₀ := uEq ▸ ut
  have bB₀ : M.mem b B₀ := uEq ▸ ub
  have bg₀ := g₀.upward t b tg bB₀ (Otop t (g₀.proper t tg).1)
  have av₀ := check_map_change_l O₀ Z g₀ tg bg₀ a av
  have dv₀ := check_map_change_l O Z g pg bg d dv
  have de x : d x = e x := by
    obtain ⟨c,cc,_,_⟩ := zf_check_l M Z bB x
    exact qval_unique_l (dv₀ x c cc) (ev x c cc)
  have je x : j (a x) = e x := (ground x).trans (de x)
  have ns₁ := earlier δ B₀ R₀ rδ.isCardinal.1 νδ early
  have nsName := lcoll_nice_sub_name_l Z bB₀ ns₁
  obtain ⟨S₀,s₀⟩ := name_value_l (R := R₀) (z := B₀) (U := G₀) nsName
  have js : j S₀ = S := value s S₀ S s₀ sS
  have sp : Oc_stationary_d (a κ) S₀ := (stat S₀).mpr (by
    rw [js,de]; exact (ns_pos_iff_stationary_l ns S).mp seq.1)
  obtain ⟨CD,wa,ka,_,_⟩ := lcoll_on_preserves_omega1_stationary_l CM O₀ hw hκ
    (lcoll_on_closed_l CM hw early).1 g₀ bg₀ a ai af av₀
  let ZD := ZFC.models_zf_l CD
  let JD := kp_pair_l (ZF.modelsKP ZD)
  obtain ⟨ℓ,H,c,T,add,lim,kℓ,rH,model⟩ := sp_core_exists_l CD wa ka.1
  have total n nω : ∃ U, Rd_entry_d n U A := (array.2.1 n).mp nω
  obtain ⟨L,lf,read⟩ := co_safe_rows_array_l CM rows total O₀ g₀ bg₀ ck a ai af av₀ lim kℓ rH
  have seq' : Id_part_seq_d (j (a ω)) (j (a κ)) J (j S₀) F := by
    rw [je,je,js]
    exact seq
  have ns' : Ns_ideal_d (j (a κ)) J := by rw [je]; exact ns
  have keep X (h : Oc_stationary_d (a κ) X) : Oc_stationary_d (j (a κ)) (j X) := by
    rw [ground]
    exact (stat X).mp h
  have mono := lcoll_on_sub_l K sub early col
  have exactRows n U x (nU : Rd_entry_d n U L) (xU : D.mem x U) :
      (∃ Y, Rd_entry_d (j n) Y F ∧ E.mem (j x) Y) ∨
        (∀ z, E.mem z (j x) → ¬ E.mem z (j S₀)) := by
    obtain ⟨_,_,m,V₀,mω,rfl,mV,read₀⟩ := read n U nU
    obtain ⟨β,τ,βδ,βτ,vx⟩ := (read₀ x).mp xU
    obtain ⟨x',vx'⟩ := name_value_l (R := R) (z := B) (U := G) (mono.2.2.2.2 τ (qval_name_l vx))
    have eqv : j x = x' := value τ x x' vx vx'
    rw [je,eqv,js]
    exact exactRow m V₀ β τ x' mω mV (sub β βδ) βτ vx'
  obtain ⟨T,branch⟩ := co_reflected_partition_branch_l CD ZE wa ka sp add rH model lf
    (fun n Y edge => ⟨(read n Y edge).1.1,(read n Y edge).2.1⟩) j ji jf keep ns' seq' exactRows
  exact ⟨T,je ω ▸ branch⟩

/-- 同一个已构造的 MA 二步偏序保持真实非平稳理想的 precipitous 性，
    并沿实际二步商同构把非平稳理想和两个检查坐标一并送回。 -/
theorem co_levy_ma_order_precipitous_l {ω κ η C S : M.Domain} (wd : Woodin_d I η)
    (data : Co_levy_ma_order_d I ω κ η C S) (L : Cond_order_d M C S C)
    {U : M.Domain → Prop} (g : Generic_d M C S C U) :
    let F := extension_l M Z C S C U
    ∃ w k NS : F.Domain, Gval_d M C S C U ω w ∧ Gval_d M C S C U κ k ∧
      Ns_ideal_d k NS ∧ Id_precipitous_d w k NS := by
  intro F
  obtain ⟨V,B,R,b,a,T,W,w,k,t,⟨hw,hκ,_,_,_,_,rank,coll,empty,_,_,ca,_⟩,step,nT,force⟩ := data
  let O := (lcoll_on_order_l Z coll).1
  have f : Forces_d M B R B co_ma_tail_s.code.erase ((co_ma_tail_env_l w k a t).push T) b :=
    (forces_env_l (B := B) (R := R) (z := B) Z.1 co_ma_tail_s.code.erase co_ma_tail_s.code.closed _ _
      (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
        (Fin.cases rfl (fun j => Fin.elim0 j)))))) b).mp force
  obtain ⟨pre,ccc,_⟩ := co_ma_tail_structure_l Z.1 f
  obtain ⟨g₀,bg,Q,D,J,va,vt,edges,O₁,g₁,e,ev,ef,ei,iso⟩ :=
    two_step_factors_over_l O Z step L nT pre g
  let G₀ := First_generic_d M B R U
  let E₀ := extension_l M Z B R B G₀
  obtain ⟨C₀,wE,kE,_,_⟩ := lcoll_on_preserves_omega1_stationary_l CM O hw hκ
    (lcoll_on_closed_l CM hw coll).1 g₀ bg e ei ef ev
  let Z₀ := ZFC.models_zf_l C₀
  let I₀ := kp_pair_l (ZF.modelsKP Z₀)
  have qEq := qval_unique_l va (ev η a ca)
  subst Q
  let H := Second_generic_d M Z B R B G₀ U (e η) D
  let E₁ := extension_l E₀ Z₀ (e η) J (e η) H
  let Z₁ := preserves_zf_l O₁ Z₀ g₁
  let ξ := ord_env_l E₀ (e η) D
  have sat := (forcing_closed_truth_l Z O g₀ (ccc_exists_m .newest (.bound 1))
    (ccc_exists_m_freeClosed _ _ rfl rfl) (ord_env_l M a T) ξ
    (Fin.cases (ev _ _ ca) (fun _ => vt))).mp ⟨b,bg,ccc⟩
  obtain ⟨ω',w',cd⟩ := (ccc_exists_sat_l I₀ C₀.1 ξ .newest (.bound 1)).mp sat
  have wEq : ω' = e ω := C₀.1.eq_of_same_members _ _ (fun x => ⟨w'.2 _ wE.1 x,wE.2 _ w'.1 x⟩)
  have cccJ : Ccc_d E₀ I₀ (e ω) (e η) J (e η) := by
    intro A ant
    have antD : Antichain_d E₀ (e η) D (e η) A := by
      refine ⟨ant.1,fun p q pA qA ⟨r,rp,rq⟩ => ?_⟩
      exact ant.2 p q pA qA ⟨r,⟨rp.1,rp.2.1,(edges r p).mpr ⟨rp.1,(ant.1 p pA).1,rp.2.2⟩⟩,
        (edges r q).mpr ⟨rp.1,(ant.1 q qA).1,rq⟩⟩
    exact wEq ▸ cd A antD
  obtain ⟨_,_,_,_,wκ,_⟩ := woodin_inaccessible_above_omega1_l CM hw hκ wd
  have wκE := (image_member_l e ei ef).mpr wκ
  obtain ⟨j,jj⟩ := ZF.exists_identityBijection Z₀ I₀ (e ω)
  have kReg := ZFC.hartogs_regular_l I₀ C₀ wE ⟨ZF.omega_cardinal_l I₀ Z₀ wE,j,jj.1⟩ kE
  obtain ⟨NS₀,ns₀⟩ := ns_ideal_exists_l Z₀ (e κ)
  have prec₀ := co_lcoll_precipitous_l CM hw hκ wd rank coll empty g₀ bg e ei ef ev ns₀
  obtain ⟨s₁,hs₁⟩ := g₁.inhabited
  obtain ⟨e₁,hv,hf,hi⟩ := check_map_l O₁ Z₀ g₁ hs₁
  obtain ⟨NS₁,ns₁⟩ := ns_ideal_exists_l Z₁ (e₁ (e κ))
  have prec₁ := ccc_ns_precipitous_l O₁ C₀ g₁ wE wκE cccJ hs₁ e₁ hi hf hv kReg ns₀ prec₀ ns₁
  obtain ⟨j,jm,_,jo,over⟩ := iso.symm_l
  let σ := (⟨fun n => [e₁ (e ω),e₁ (e κ),NS₁].get n,fun _ => NS₁⟩ : Env E₁ 3)
  let φ : Formula 1 3 := .conj (ns_ideal_m (.bound 1) (.bound 2))
    (id_precipitous_m (.bound 0) (.bound 1) (.bound 2))
  have stmt : Formula.satisfies σ φ := (Formula.satisfies_conj_iff ..).mpr
    ⟨(ns_ideal_sat_l σ (.bound 1) (.bound 2)).mpr ns₁,
      (id_precipitous_sat_l Z₁.1 σ (.bound 0) (.bound 1) (.bound 2)).mpr prec₁⟩
  have transported : Formula.satisfies (image_env_l j σ) φ :=
    (formula_image_l j jo jm φ σ).mp stmt
  have parts := (Formula.satisfies_conj_iff (image_env_l j σ) (ns_ideal_m (.bound 1) (.bound 2))
    (id_precipitous_m (.bound 0) (.bound 1) (.bound 2))).mp transported
  have ground x : Gval_d E₀ (e η) J (e η) H (e x) (e₁ (e x)) := by
    obtain ⟨c,cc,_,_⟩ := zf_check_l E₀ Z₀ (g₁.proper s₁ hs₁).1 (e x)
    exact ⟨s₁,c,hs₁,cc,hv _ _ cc⟩
  exact ⟨j (e₁ (e ω)),j (e₁ (e κ)),j NS₁,(over ω _).mp (ground ω),(over κ _).mp (ground κ),
    (ns_ideal_sat_l (image_env_l j σ) (.bound 1) (.bound 2)).mp parts.1,
    (id_precipitous_sat_l (preserves_zf_l L Z g).1 (image_env_l j σ) (.bound 0) (.bound 1) (.bound 2)).mp parts.2⟩

/-- 大小恰为 Woodin 高度的同一个实际偏序给出 MA 与真实 NS 的 precipitous 性。
    两个结论共用原二步泛型和同一组规范检查坐标。 -/
theorem co_woodin_ma_preparation_l {ω κ η : M.Domain} (hw : M.IsOmega ω)
    (hκ : M.IsHartogsNumber I κ ω) (wd : Woodin_d I η) :
    ∃ C S d, ∃ O : Cond_order_d M C S C,
      Top_d C S d ∧ M.Equinumerous I C η ∧ Co_cut_order_d I ω C S C ∧
      Co_levy_ma_order_d I ω κ η C S ∧
      (∀ χ H, M.IsRegularCardinal I χ → M.mem η χ → H_d I χ H → M.mem C H ∧ M.mem S H) ∧
      ∀ {G : M.Domain → Prop} (g : Generic_d M C S C G),
        let E := extension_l M Z C S C G
        let J := kp_pair_l (ZF.modelsKP (preserves_zf_l O Z g))
        ∃ w k a NS : E.Domain, Gval_d M C S C G ω w ∧ Gval_d M C S C G κ k ∧
          Gval_d M C S C G η a ∧ Co_levy_ma_result_d J w k a ∧
          Ns_ideal_d k NS ∧ Id_precipitous_d w k NS := by
  obtain ⟨wη,reg,strong,_,_,κη⟩ := woodin_inaccessible_above_omega1_l CM hw hκ wd
  obtain ⟨V,rank⟩ := ZF.v_exists_l I Z reg.isCardinal.1
  obtain ⟨B,R,col⟩ := lcoll_on_exists_l Z ω κ η
  obtain ⟨C,S,d,_,_,_,_,_,_,_,O,top,size,cut,cert,_,_,_,_,_,bound,ma⟩ :=
    co_levy_ma_preparation_l CM hw wη hκ κη reg strong rank col
  refine ⟨C,S,d,O,top,size,cut,cert,bound,?_⟩
  intro G g
  obtain ⟨w,k,a,hw',hk',ha,ma'⟩ := ma g
  obtain ⟨w',k',NS,vo,vk,ns,prec⟩ := co_levy_ma_order_precipitous_l CM wd cert O g
  have wEq : w' = w := vo.unique_l O Z g hw'
  have kEq : k' = k := vk.unique_l O Z g hk'
  exact ⟨w,k,a,NS,hw',hk',ha,ma',kEq ▸ ns,wEq ▸ kEq ▸ prec⟩

end YesMetaZFC.SetTheory.Pmax
