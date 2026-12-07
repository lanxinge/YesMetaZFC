import YesMetaZFC.SetTheory.Pmax.Condition.LevyMAExtension
import YesMetaZFC.SetTheory.Pmax.Condition.PreparationPreservationForce
import YesMetaZFC.Model.Forcing.TwoStep.Embedding
import YesMetaZFC.SetTheory.Card.InfiniteBound
import YesMetaZFC.SetTheory.HereditaryAlgebra
import YesMetaZFC.SetTheory.Pmax.Condition.PreparationWoodinSemiproper
import YesMetaZFC.SetTheory.Pmax.Condition.PreparationPartitionNames
import YesMetaZFC.SetTheory.Pmax.Condition.PreparationReflectedPartition
import YesMetaZFC.SetTheory.Ideal.CCCPrecipitous

section _merged_0_LevyMAPreparation
/-! # 大小恰为 η 的实际二步准备 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Ideal Prep Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- 在传递索引集上作内部成员归纳，把实际检查表收入同一个正则遗传片段。 -/
private theorem co_check_table_hchi_l {ω η χ H X b W G : M.Domain} (hw : M.IsOmega ω)
    (inf : M.IsInfiniteCardinal I ω η) (reg : M.IsRegularCardinal I χ) (wχ : M.mem ω χ)
    (ηχ : M.mem η χ) (hH : H_d I χ H) (bH : M.mem b H)
    (tr : M.TransitiveSet X) (tab : Check_table_d M I b X W G) (size : M.CardinalLessOrEqual I W η) :
    M.mem W H := by
  obtain_dep ⟨U,hU⟩ := KP.exists_singleton K b
  obtain_dep ⟨D,hD⟩ := ZF.exists_cartesianProduct Z I W U
  have small : M.CardinalLessOrEqual I U η := by
    obtain_dep ⟨e,he⟩ := KP.exists_empty K
    exact ZF.infinite_insert_l I Z hw inf (ZF.exists_inclusionInjection Z I (source := e) (fun x hx => (he x hx).elim))
      (fun x => (hU x).trans (or_iff_right (he x)).symm)
  obtain_dep ⟨f,hf⟩ := ZF.infinite_product_l I Z hw inf size small hD
  let ρ : Env M 3 := ((⟨fun _ => b,fun _ => b⟩ : Env M 1).push H).push X
  let φ : UnarySchema 3 := {
    code := closedₛ .imp (.mem .newest (.bound 1))
      (.forallE (.imp (check_m (.bound 4) (.bound 1) .newest) (.mem .newest (.bound 3)))) }
  have read x : φ.denote ρ x ↔ M.mem x X → ∀ s, Check_d M b x s → M.mem s H := by
    simp only [φ,schema_eval,Formula.satisfies_imp_iff,Formula.satisfies_mem_iff,
      Formula.satisfies_forall_iff,check_sat_l M Z.1]
    rfl
  have step (x : M.Domain) (ih : ∀ y, M.mem y x → φ.denote ρ y) : φ.denote ρ x := by
    apply (read x).mpr
    intro xX s cs
    have rows {p} (hp : M.mem p s) := (check_mem_l M Z.1 (check_ind_l M Z) cs p).mp hp
    obtain ⟨g,hg⟩ := ZF.exists_inclusionInjection Z I (source := s) (target := D) (fun p hp => by
      obtain_dep ⟨y,r,yx,cr,code⟩ := rows hp
      exact (hD p).mpr ⟨r,(tab.1 r).mpr ⟨y,tr x xX y yx,cr⟩,b,(hU b).mpr rfl,code⟩)
    apply ZFC.h_small_closed_l I CM hw reg wχ hH _ ηχ (ZF.exists_compositionInjection Z I hg hf)
    intro p hp
    obtain_dep ⟨y,r,yx,cr,code⟩ := rows hp
    exact ZFC.h_kpair_l CM hw reg wχ hH code ((read y).mp (ih y yx) (tr x xX y yx) r cr) bH
  apply ZFC.h_small_closed_l I CM hw reg wχ hH _ ηχ size
  intro s hs
  obtain_dep ⟨x,xX,cs⟩ := (tab.1 s).mp hs
  exact (read x).mp (check_ind_l M Z φ ρ step x) xX s cs

/-- 二步条件只用 `η+1` 上的检查名称。保留原坍缩和尾项的名称证书，
    使同一个二步偏序可直接用于原片段的旧非平稳理想保持。 -/
theorem co_levy_ma_preparation_l {ω κ η V B R : M.Domain} (hw : M.IsOmega ω)
    (wη : M.mem ω η) (hκ : M.IsHartogsNumber I κ ω) (κη : M.mem κ η)
    (reg : M.IsRegularCardinal I η) (strong : M.IsStrongLimitCardinal I η)
    (rank : V_d I η V) (coll : Lcoll_d I ω κ η B R) :
    ∃ C S d b a T W w k t, ∃ L : Cond_order_d M C S C, Top_d C S d ∧ M.Equinumerous I C η ∧
      Co_cut_order_d I ω C S C ∧ Co_levy_ma_order_d I ω κ η C S ∧ (∀ x, ¬ M.mem x b) ∧ Check_d M b η a ∧
      Two_step_d M B R B b a T W C S ∧ Name_d M B T ∧
      Forces_d M B R B co_ma_tail_s.code.erase ((co_ma_tail_env_l w k a t).push T) b ∧
      (∀ χ H, M.IsRegularCardinal I χ → M.mem η χ → H_d I χ H → M.mem C H ∧ M.mem S H) ∧
      ∀ {U : M.Domain → Prop} (g : Generic_d M C S C U),
        let E := extension_l M Z C S C U
        let J := kp_pair_l (ZF.modelsKP (ZFC.models_zf_l (preserves_zfc_l L CM g)))
        ∃ ω' κ' η' : E.Domain, Gval_d M C S C U ω ω' ∧ Gval_d M C S C U κ κ' ∧ Gval_d M C S C U η η' ∧
          Co_levy_ma_result_d J ω' κ' η' := by
  obtain_dep ⟨O,b,empty,bB,top⟩ := lcoll_on_order_l Z coll
  obtain_dep ⟨w,k,a,t,T,cw,ck,ca,ct,_,_,nT,force⟩ := co_levy_ma_tail_name_l CM hw wη hκ κη reg strong rank coll O bB empty
  obtain_dep ⟨pre,ccc,tailtop⟩ := co_ma_tail_structure_l Z.1 force
  have nz {p} (hp : M.mem p B) : p ≠ B := fun eq => KP.mem_irrefl_d K B (eq ▸ hp)
  obtain_dep ⟨X,hX⟩ := KP.exists_insert K η η
  obtain_dep ⟨W,G,tab⟩ := check_image_exists_l Z b X
  have tr : M.TransitiveSet X := fun x hx y hy => (hX y).mpr (.inl (by
    rcases (hX x).mp hx with xη | rfl
    · exact reg.isCardinal.1.transitive x xη y hy
    · exact hy))
  have supp : Supp_d M B W := fun s hs p hp => by
    obtain_dep ⟨x,hx,cx⟩ := (tab.1 s).mp hs
    obtain_dep ⟨y,r,hy,cy,hr⟩ := (check_mem_l M Z.1 (check_ind_l M Z) cx p).mp hp
    exact ⟨r,b,hr,(tab.1 r).mpr ⟨y,tr x hx y hy,cy⟩,bB⟩
  have aW := (tab.1 a).mpr ⟨η,(hX η).mpr (.inr rfl),ca⟩
  obtain_dep ⟨u,eu,uω⟩ := hw.1.1
  have bu := Z.1.eq_of_same_members b u (fun x => iff_of_false (empty x) (eu x))
  have bη : M.mem b η := bu.symm ▸ reg.isCardinal.1.transitive ω wη u uω
  have tW := (tab.1 t).mpr ⟨b,(hX b).mpr (.inl bη),ct⟩
  obtain_dep ⟨C,S,step,L⟩ := two_step_on_l O Z supp aW nT bB pre
  obtain_dep ⟨d,_,dC,dtop⟩ := two_step_top_l O Z step nT tW (nz bB) tailtop
  obtain_dep ⟨P,F,hP,_,emb⟩ := two_step_embed_l O Z step L nT tW tailtop
  have PB : P = B := Z.1.eq_of_same_members P B fun p => (hP p).trans ⟨And.left,fun hp => ⟨hp,nz hp,top p hp⟩⟩
  subst P
  have inj : M.IsSetInjectionFromTo I F B C := by
    refine ⟨⟨⟨emb.graph,emb.functional⟩,?_,?_⟩,emb.injective⟩
    · exact fun p => ⟨fun hp => emb.total p hp (nz hp),fun ⟨x,hx⟩ => (emb.domain p x hx).1⟩
    · intro p hp
      obtain_dep ⟨x,hx⟩ := emb.total p hp (nz hp)
      exact ⟨x,(emb.domain p x hx).2.2.1,hx⟩
  obtain_dep ⟨BV,f,hf⟩ := lcoll_v_eta_equinum_l CM hw wη hκ κη reg strong rank coll
  obtain_dep ⟨f',hf'⟩ := ZF.exists_inverseBijection Z I hf
  obtain_dep ⟨G',hG'⟩ := ZF.exists_inverseBijection Z I tab.2.1
  obtain_dep ⟨i,hi⟩ := ZF.exists_identityBijection Z I η
  have inf : M.IsInfiniteCardinal I ω η := ⟨reg.isCardinal,
    ZF.exists_inclusionInjection Z I (reg.isCardinal.1.transitive ω wη)⟩
  obtain_dep ⟨g,hg⟩ := ZF.infinite_insert_l I Z hw inf ⟨i,hi.1⟩ hX
  have Wη := ZF.exists_compositionInjection Z I hG'.1 hg
  obtain_dep ⟨D,hD⟩ := ZF.exists_cartesianProduct Z I B W
  have sub : M.MemberSubset C D := fun x hx => by
    obtain_dep ⟨p,s,hps,hs,hp,_⟩ := (step.conditions x).mp hx
    exact (hD x).mpr ⟨p,hp.1,s,hs,hps⟩
  obtain_dep ⟨j,hj⟩ := ZF.exists_inclusionInjection Z I sub
  obtain_dep ⟨l,hl⟩ := ZF.infinite_product_l I Z hw inf ⟨f,hf.1⟩ Wη hD
  have eq := ZF.equinumerous_of_cardinalLessOrEqual Z I
    (ZF.exists_compositionInjection Z I hj hl) (ZF.exists_compositionInjection Z I hf'.1 inj)
  have cut : Co_cut_order_d I ω C S C := .inr ⟨rfl,B,R,B,b,a,T,W,O,
    (lcoll_on_closed_l CM hw coll).2.2,step,nT,
    (forces_env_l Z.1 _ (preord_m_freeClosed _ _ rfl rfl) _ _ (Fin.cases rfl (fun _ => rfl)) _).mp pre,
    (forces_env_l Z.1 _ (ccc_exists_m_freeClosed _ _ rfl rfl) _ _ (Fin.cases rfl (fun _ => rfl)) _).mp ccc⟩
  have cert : Co_levy_ma_order_d I ω κ η C S := ⟨V,B,R,b,a,T,W,w,k,t,
    ⟨hw,hκ,wη,κη,reg,strong,rank,coll,empty,cw,ck,ca,ct⟩,step,nT,
    (forces_env_l Z.1 _ co_ma_tail_s.code.closed _ _ (Fin.cases rfl (Fin.cases rfl
      (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => Fin.elim0 i)))))) b).mpr force⟩
  refine_pack ⟨C,S,d,b,a,T,W,w,k,t,L,⟨dC,dtop⟩,eq,cut,cert,empty,ca,step,nT,force,?_,
    co_levy_ma_extension_l CM hw wη hκ κη reg strong rank coll cw ck ca ct step L nT force⟩
  intro χ H rχ ηχ hH
  have wχ := rχ.isCardinal.1.transitive η ηχ ω wη
  have bH := ZF.h_transitive_l I Z hH η (ZF.h_ordinal_l I Z rχ.isLimitOrdinal hH ηχ) b bη
  have WH := co_check_table_hchi_l CM hw inf rχ wχ ηχ hH bH tr tab Wη
  obtain_dep ⟨e,he⟩ := ZFC.inaccessible_enumeration_l I CM hw wη reg strong rank
  obtain_dep ⟨e',he'⟩ := ZF.exists_inverseBijection Z I he
  have BH := (hH B).mpr (ZF.hmem_of_subset_l I Z rχ.isLimitOrdinal (v_transitive_l I rank) BV ηχ ⟨e',he'.1⟩)
  have DH := ZFC.h_product_l CM hw rχ wχ hH BH WH hD
  have CH := ZF.h_subsets_l I Z rχ.isLimitOrdinal hH DH C sub
  refine ⟨CH,ZFC.h_relation_l CM hw rχ wχ hH CH CH ?_⟩
  intro p ps
  obtain_dep ⟨x,y,xy⟩ := step.graph p ps
  have h := (step.relation x y).mp ⟨p,xy,ps⟩
  exact ⟨x,h.1,y,h.2.1,xy⟩

end YesMetaZFC.SetTheory.Pmax
end _merged_0_LevyMAPreparation

section _merged_1_PreparationWoodinRows
/-! # 将安全首段的全部行求值为实际可数列 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Ideal Prep LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}}

variable (J : kpair_convention_l.Interpretation M) in
private set_predicate Co_safe_select_d / co_safe_select_m (ω κ b k δ E B R A n t) in M
    using J, (Extensional M) :=
  ⟪∃ U, rd_entry0_sat_l(n,U,A) ∧ Co_safe_name_d(ω,κ,b,k,δ,E,B,R,U,t)⟫

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 地面实际选择图与首段的名称求值图合成。每个值落在半适当性核中，
    且逐成员仍读取原阵列的同一条首段名称。 -/
theorem co_safe_rows_array_l {ω κ b k δ E B R A : M.Domain}
    (rows : Co_safe_rows_d I ω κ b k δ E B R A)
    (total : ∀ n, M.mem n ω → ∃ U, Rd_entry_d n U A)
    (O : Cond_order_d M B R B) {G : M.Domain → Prop} (g : Generic_d M B R B G) (bg : G b)
    (ck : Check_d M b κ k)
    (e : M.Domain → (extension_l M Z B R B G).Domain) (ei : Function.Injective e)
    (ef : ∀ x y, (extension_l M Z B R B G).mem y (e x) ↔ ∃ a, M.mem a x ∧ e a = y)
    (ev : ∀ x t, Check_d M b x t → Qval_d M B R B G t (e x))
    {ℓ W : (extension_l M Z B R B G).Domain}
    (lim : (extension_l M Z B R B G).IsLimitOrdinal ℓ)
    (kℓ : (extension_l M Z B R B G).mem (e κ) ℓ)
    (rank : V_d (kp_pair_l (ZF.modelsKP (preserves_zf_l O Z g))) ℓ W) :
    let F := extension_l M Z B R B G
    let J := kp_pair_l (ZF.modelsKP (preserves_zf_l O Z g))
    ∃ L : F.Domain, F.IsSetFunctionFromTo J L (e ω) W ∧
      ∀ n Y, Rd_entry_d n Y L → Ns_predense_fam_d (e κ) Y ∧ Sp_semiproper_d J (e ω) (e κ) Y ∧
        ∃ m U, M.mem m ω ∧ e m = n ∧ Rd_entry_d m U A ∧
          ∀ x, F.mem x Y ↔ ∃ β τ, M.mem β δ ∧ Rd_entry_d β τ U ∧ Qval_d M B R B G τ x := by
  intro F J
  let ZE := preserves_zf_l O Z g
  let ρ : Env M 9 := ⟨fun i => [ω,κ,b,k,δ,E,B,R,A].get i,fun _ => A⟩
  let φ : BinarySchema 9 := {
    code := closedₛ co_safe_select_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7)
      (.bound 8) (.bound 9) (.bound 10) (.bound 1) .newest }
  have read n t : φ.denote ρ n t ↔ Co_safe_select_d I ω κ b k δ E B R A n t :=
    readₛ co_safe_select_sat_l I Z.1 ((ρ.push n).push t) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6)
      (.bound 7) (.bound 8) (.bound 9) (.bound 10) (.bound 1) .newest
  obtain_dep ⟨f,ff,fs⟩ := ZFC.uniformize_formula_l I CM φ ρ (X := ω) (Y := E) (fun n nω => by
    obtain_dep ⟨U,nU⟩ := total n nω
    obtain_dep ⟨t,V,cert⟩ := rows n nω U nU
    exact ⟨t,cert.2.1,(read n t).mpr ⟨U,nU,V,cert⟩⟩)
  obtain_dep ⟨D,d⟩ := ZF.exists_range_of_setFunction Z I ff.1 ff.2.1
  have fD : M.IsSetFunctionFromTo I f ω D :=
    ⟨ff.1,ff.2.1,fun n hn => (ff.2.2 n hn).imp fun t h => ⟨(d t).mpr ⟨n,h.2⟩,h.2⟩⟩
  have source {n t} (nt : Rd_entry_d n t f) :=
    (read n t).mp (fs n t nt)
  have ds t (tD : M.mem t D) : Name_d M B t := by
    obtain_dep ⟨n,h⟩ := (d t).mp tD
    obtain_dep ⟨_,_,_,_,_,_,nt,_⟩ := source h
    exact nt
  obtain_dep ⟨T,tRel,tRead⟩ := ng_graph_l O Z g (g.proper b bg).1 ds e ev
  obtain_dep ⟨P,pow⟩ := ZF.exists_powerSet ZE (e κ)
  have pW := v_power_mem_l J rank lim (ZF.v_ordinal_mem_l J ZE rank kℓ) pow
  have eval {t} (ht : M.mem t D) :
      ∃ Y : F.Domain, F.mem Y W ∧ Qval_d M B R B G t Y := by
    obtain_dep ⟨n,nt⟩ := (d t).mp ht
    obtain_dep ⟨_,_,cert⟩ := source nt
    obtain_dep ⟨Y,vY,pY,_,_⟩ := co_safe_row_value_l CM cert O g bg ck e ev
    exact ⟨Y,v_subset_mem_l J rank pW (fun x hx => (pow x).mpr (pY.1 x hx)),vY⟩
  have fnT : F.IsSetFunctionFromTo J T (e D) W := by
    refine ⟨⟨tRel,?_⟩,?_,?_⟩
    · intro x y z hxy hxz
      obtain_dep ⟨s,_,sx,vy⟩ := (tRead x y).mp hxy
      obtain_dep ⟨t,_,tx,vz⟩ := (tRead x z).mp hxz
      exact qval_unique_l vy ((ei (sx.trans tx.symm)).symm ▸ vz)
    · intro x
      constructor
      · intro xD
        obtain ⟨t,td,rfl⟩ := (ef D x).mp xD
        obtain_dep ⟨Y,_,vY⟩ := eval td
        exact ⟨Y,(tRead _ _).mpr ⟨t,td,rfl,vY⟩⟩
      · rintro ⟨y,h⟩
        obtain_dep ⟨t,td,rfl,_⟩ := (tRead x y).mp h
        exact (ef D (e t)).mpr ⟨t,td,rfl⟩
    · intro x xD
      obtain ⟨t,td,rfl⟩ := (ef D x).mp xD
      obtain_dep ⟨Y,yW,vY⟩ := eval td
      exact ⟨Y,yW,(tRead _ _).mpr ⟨t,td,rfl,vY⟩⟩
  have ff' : F.IsSetFunctionFromTo J (e f) (e ω) (e D) := image_function_l e ei ef fD
  obtain_dep ⟨L,lf,comp⟩ := SetTheory.ZF.exists_compositionFunction ZE J ff' fnT
  refine ⟨L,lf,fun n Y nY => ?_⟩
  obtain_dep ⟨_,v,nv,vY⟩ := (comp n Y).mp nY
  obtain_dep ⟨m,t,h,rfl,rfl⟩ := (image_entries_l e ef ff.1.1 n v).mp nv
  obtain_dep ⟨s,_,st,Yval⟩ := (tRead (e t) Y).mp vY
  have Yval' : Qval_d M B R B G t Y := ei st ▸ Yval
  obtain_dep ⟨U,nU,cert⟩ := source h
  obtain_dep ⟨Y',vY',pred,semip,exactRow⟩ := co_safe_row_value_l CM cert O g bg ck e ev
  have eq : Y' = Y := qval_unique_l vY' Yval'
  exact_pack ⟨eq ▸ pred,eq ▸ semip,m,U,ff.input_mem_of_pairMember h,rfl,nU,eq ▸ exactRow⟩

end YesMetaZFC.SetTheory.Pmax
end _merged_1_PreparationWoodinRows

section _merged_2_PreparationPrecipitous
/-! # Woodin 坍缩后的实际非平稳理想是 precipitous -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Ideal Prep LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- 一个低秩 nice 名称的每个支撑坐标都低于同一个较早秩段。
    因而这个名称本身在任何覆盖该段的初段坍缩中仍然是 nice 名称。 -/
private theorem co_nice_early_l {ω κ η V B R b s : M.Domain}
    (reg : M.IsLimitOrdinal η) (rank : V_d I η V) (col : Lcoll_d I ω κ η B R)
    (sV : M.mem s V) (nice : Lcoll_nice_sub_d M b κ B s) :
    ∃ ν, M.mem ν η ∧ ∀ δ B₀ R₀, M.IsOrdinal δ → M.mem ν δ →
      Lcoll_d I ω κ δ B₀ R₀ → Lcoll_nice_sub_d M b κ B₀ s := by
  obtain_dep ⟨ν,W,νη,rankν,sW⟩ := (ZF.v_limit_mem_l I Z rank reg.2.2 s).mp sV
  have tr := v_transitive_l I rankν
  refine ⟨ν,νη,fun δ B₀ R₀ oδ νδ early q qs => ?_⟩
  obtain_dep ⟨α,c,p,ακ,cc,pB,_,pair⟩ := nice q qs
  have pW := (pair.mem_l M tr (tr _ sW q qs)).2
  have pCond := (col.1 p).mp pB
  have pB₀ : M.mem p B₀ := (early.1 p).mpr ⟨pCond.1,fun u y uy => by
    obtain_dep ⟨ξ,γ,int,ξη,γκ,yξ⟩ := pCond.2.1 u y uy
    have ξW := (int.mem_l M tr (rd_entry_transitive_l tr pW uy).1).1
    have ξν := ZF.v_ordinal_height_l Z rankν (reg.1.mem ξη) ξW
    exact ⟨ξ,γ,int,oδ.transitive ν νδ ξ ξν,γκ,yξ⟩,pCond.2.2⟩
  exact_pack ⟨α,c,p,ακ,cc,pB₀,fun h => KP.mem_irrefl_d K B₀ (h ▸ pB₀),pair⟩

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
  obtain_dep ⟨wη,rη,sη,_,_,κη⟩ := woodin_inaccessible_above_omega1_l CM hw hκ wd
  let oη := rη.isCardinal.1
  have bB := (g.proper b bg).1
  obtain_dep ⟨_,b₀,emp,_,top₀⟩ := lcoll_on_order_l Z col
  have eqb := Z.1.eq_of_same_members b₀ b (fun x => iff_of_false (emp x) (empty x))
  have top : ∀ p, M.mem p B → Entry_d M p b R := eqb ▸ top₀
  intro S F seq
  obtain_dep ⟨s,A,ns₀,sV,sS,array,exactRow⟩ := co_lcoll_partition_names_l CM hw wη hκ κη rη sη
    rank col O bB empty top g bg e ei ef ev ns seq
  obtain_dep ⟨ν,νη,earlier⟩ := co_nice_early_l CM rη.isLimitOrdinal rank col sV ns₀
  obtain_dep ⟨k,ck,_,_⟩ := zf_check_l M Z bB κ
  obtain_dep ⟨δ,δη,κδ,νδ,rδ,_,B₀,R₀,early,rows⟩ :=
    co_lcoll_woodin_semiproper_l CM hw hκ wd rank νη col empty ck array
  have sub := oη.transitive.memberSubset δη
  let O₀ := (lcoll_on_order_l Z early).1
  obtain_dep ⟨G₀,g₀,t,p,a,d,j,tg,pg,agree,av,dv,ai,af,di,df,ji,jf,ground,stat,value⟩ :=
    co_lcoll_factor_over_l CM hw hκ sub early col g
  let D := extension_l M Z B₀ R₀ B₀ G₀
  obtain_dep ⟨_,u,eu,ub,ut⟩ := lcoll_on_order_l Z early
  have uEq : u = b := Z.1.eq_of_same_members u b (fun x => iff_of_false (eu x) (empty x))
  have Otop : ∀ q, M.mem q B₀ → Entry_d M q b R₀ := uEq ▸ ut
  have bB₀ : M.mem b B₀ := uEq ▸ ub
  have bg₀ := g₀.upward t b tg bB₀ (Otop t (g₀.proper t tg).1)
  have av₀ := check_map_change_l O₀ Z g₀ tg bg₀ a av
  have dv₀ := check_map_change_l O Z g pg bg d dv
  have de x : d x = e x := by
    obtain_dep ⟨c,cc,_,_⟩ := zf_check_l M Z bB x
    exact qval_unique_l (dv₀ x c cc) (ev x c cc)
  have je x : j (a x) = e x := (ground x).trans (de x)
  have ns₁ := earlier δ B₀ R₀ rδ.isCardinal.1 νδ early
  have nsName := lcoll_nice_sub_name_l Z bB₀ ns₁
  obtain ⟨S₀,s₀⟩ := name_value_l (R := R₀) (z := B₀) (U := G₀) nsName
  have js : j S₀ = S := value s S₀ S s₀ sS
  have sp : Oc_stationary_d (a κ) S₀ := (stat S₀).mpr (by
    rw [js,de]; exact (ns_pos_iff_stationary_l ns S).mp seq.1)
  obtain_dep ⟨CD,wa,ka,_,_⟩ := lcoll_on_preserves_omega1_stationary_l CM O₀ hw hκ
    (lcoll_on_closed_l CM hw early).1 g₀ bg₀ a ai af av₀
  let ZD := ZFC.models_zf_l CD
  let JD := kp_pair_l (ZF.modelsKP ZD)
  obtain_dep ⟨ℓ,H,c,T,add,lim,kℓ,rH,model⟩ := sp_core_exists_l CD wa ka.1
  have total n nω : ∃ U, Rd_entry_d n U A := (array.2.1 n).mp nω
  obtain_dep ⟨L,lf,read⟩ := co_safe_rows_array_l CM rows total O₀ g₀ bg₀ ck a ai af av₀ lim kℓ rH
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
    obtain_dep ⟨_,_,m,V₀,mω,rfl,mV,read₀⟩ := read n U nU
    obtain_dep ⟨β,τ,βδ,βτ,vx⟩ := (read₀ x).mp xU
    obtain_dep ⟨x',vx'⟩ := name_value_l (R := R) (z := B) (U := G) (mono.2.2.2.2 τ (qval_name_l vx))
    have eqv : j x = x' := value τ x x' vx vx'
    rw [je,eqv,js]
    exact exactRow m V₀ β τ x' mω mV (sub β βδ) βτ vx'
  obtain_dep ⟨T,branch⟩ := co_reflected_partition_branch_l CD ZE wa ka sp add rH model lf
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
  obtain_dep ⟨V,B,R,b,a,T,W,w,k,t,⟨hw,hκ,_,_,_,_,rank,coll,empty,_,_,ca,_⟩,step,nT,force⟩ := data
  let O := (lcoll_on_order_l Z coll).1
  have f : Forces_d M B R B co_ma_tail_s.code.erase ((co_ma_tail_env_l w k a t).push T) b :=
    (forces_env_l (B := B) (R := R) (z := B) Z.1 co_ma_tail_s.code.erase co_ma_tail_s.code.closed _ _
      (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
        (Fin.cases rfl (fun j => Fin.elim0 j)))))) b).mp force
  obtain_dep ⟨pre,ccc,_⟩ := co_ma_tail_structure_l Z.1 f
  obtain_dep ⟨g₀,bg,Q,D,J,va,vt,edges,O₁,g₁,e,ev,ef,ei,iso⟩ :=
    two_step_factors_over_l O Z step L nT pre g
  let G₀ := First_generic_d M B R U
  let E₀ := extension_l M Z B R B G₀
  obtain_dep ⟨C₀,wE,kE,_,_⟩ := lcoll_on_preserves_omega1_stationary_l CM O hw hκ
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
  obtain_dep ⟨ω',w',cd⟩ := (ccc_exists_sat_l I₀ C₀.1 ξ .newest (.bound 1)).mp sat
  have wEq : ω' = e ω := C₀.1.eq_of_same_members _ _ (fun x => ⟨w'.2 _ wE.1 x,wE.2 _ w'.1 x⟩)
  have cccJ : Ccc_d E₀ I₀ (e ω) (e η) J (e η) := by
    intro A ant
    have antD : Antichain_d E₀ (e η) D (e η) A := by
      refine ⟨ant.1,fun p q pA qA ⟨r,rp,rq⟩ => ?_⟩
      exact ant.2 p q pA qA ⟨r,⟨rp.1,rp.2.1,(edges r p).mpr ⟨rp.1,(ant.1 p pA).1,rp.2.2⟩⟩,
        (edges r q).mpr ⟨rp.1,(ant.1 q qA).1,rq⟩⟩
    exact wEq ▸ cd A antD
  obtain_dep ⟨_,_,_,_,wκ,_⟩ := woodin_inaccessible_above_omega1_l CM hw hκ wd
  have wκE := (image_member_l e ei ef).mpr wκ
  obtain_dep ⟨j,jj⟩ := ZF.exists_identityBijection Z₀ I₀ (e ω)
  have kReg := ZFC.hartogs_regular_l I₀ C₀ wE ⟨ZF.omega_cardinal_l I₀ Z₀ wE,j,jj.1⟩ kE
  obtain ⟨NS₀,ns₀⟩ := ns_ideal_exists_l Z₀ (e κ)
  have prec₀ := co_lcoll_precipitous_l CM hw hκ wd rank coll empty g₀ bg e ei ef ev ns₀
  obtain ⟨s₁,hs₁⟩ := g₁.inhabited
  obtain_dep ⟨e₁,hv,hf,hi⟩ := check_map_l O₁ Z₀ g₁ hs₁
  obtain ⟨NS₁,ns₁⟩ := ns_ideal_exists_l Z₁ (e₁ (e κ))
  have prec₁ := ccc_ns_precipitous_l O₁ C₀ g₁ wE wκE cccJ hs₁ e₁ hi hf hv kReg ns₀ prec₀ ns₁
  obtain_dep ⟨j,jm,_,jo,over⟩ := iso.symm_l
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
    obtain_dep ⟨c,cc,_,_⟩ := zf_check_l E₀ Z₀ (g₁.proper s₁ hs₁).1 (e x)
    exact ⟨s₁,c,hs₁,cc,hv _ _ cc⟩
  exact_pack ⟨j (e₁ (e ω)),j (e₁ (e κ)),j NS₁,(over ω _).mp (ground ω),(over κ _).mp (ground κ),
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
  obtain_dep ⟨wη,reg,strong,_,_,κη⟩ := woodin_inaccessible_above_omega1_l CM hw hκ wd
  obtain_dep ⟨V,rank⟩ := ZF.v_exists_l I Z reg.isCardinal.1
  obtain_dep ⟨B,R,col⟩ := lcoll_on_exists_l Z ω κ η
  obtain_dep ⟨C,S,d,_,_,_,_,_,_,_,O,top,size,cut,cert,_,_,_,_,_,bound,ma⟩ :=
    co_levy_ma_preparation_l CM hw wη hκ κη reg strong rank col
  refine_pack ⟨C,S,d,O,top,size,cut,cert,bound,?_⟩
  intro G g
  obtain_dep ⟨w,k,a,hw',hk',ha,ma'⟩ := ma g
  obtain_dep ⟨w',k',NS,vo,vk,ns,prec⟩ := co_levy_ma_order_precipitous_l CM wd cert O g
  have wEq : w' = w := vo.unique_l O Z g hw'
  have kEq : k' = k := vk.unique_l O Z g hk'
  exact_pack ⟨w,k,a,NS,hw',hk',ha,ma',kEq ▸ ns,wEq ▸ kEq ▸ prec⟩

end YesMetaZFC.SetTheory.Pmax
end _merged_2_PreparationPrecipitous
