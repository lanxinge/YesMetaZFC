import YesMetaZFC.SetTheory.Pmax.Condition.LevyMAExtension
import YesMetaZFC.SetTheory.Pmax.Condition.PreparationPreservationForce
import YesMetaZFC.Model.Forcing.TwoStep.Embedding
import YesMetaZFC.SetTheory.Card.InfiniteBound
import YesMetaZFC.SetTheory.HereditaryAlgebra

/-! # 大小恰为 η 的实际二步准备 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Ideal Prep Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l CM
local notation "K" => ZF.modelsKP Z
local notation "I" => kp_pair_l K

/-- 在传递索引集上作内部成员归纳，把实际检查表收入同一个正则遗传片段。 -/
private theorem co_check_table_hchi_l {ω η χ H X b W G : M.Domain} (hw : M.IsOmega ω)
    (inf : M.IsInfiniteCardinal I ω η) (reg : M.IsRegularCardinal I χ) (wχ : M.mem ω χ)
    (ηχ : M.mem η χ) (hH : H_d I χ H) (bH : M.mem b H)
    (tr : M.TransitiveSet X) (tab : Check_table_d M I b X W G) (size : M.CardinalLessOrEqual I W η) :
    M.mem W H := by
  obtain ⟨U,hU⟩ := KP.exists_singleton K b
  obtain ⟨D,hD⟩ := ZF.exists_cartesianProduct Z I W U
  have small : M.CardinalLessOrEqual I U η := by
    obtain ⟨e,he⟩ := KP.exists_empty K
    exact ZF.infinite_insert_l I Z hw inf (ZF.exists_inclusionInjection Z I (source := e) (fun x hx => (he x hx).elim))
      (fun x => (hU x).trans (or_iff_right (he x)).symm)
  obtain ⟨f,hf⟩ := ZF.infinite_product_l I Z hw inf size small hD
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
      obtain ⟨y,r,yx,cr,code⟩ := rows hp
      exact (hD p).mpr ⟨r,(tab.1 r).mpr ⟨y,tr x xX y yx,cr⟩,b,(hU b).mpr rfl,code⟩)
    apply ZFC.h_small_closed_l I CM hw reg wχ hH _ ηχ (ZF.exists_compositionInjection Z I hg hf)
    intro p hp
    obtain ⟨y,r,yx,cr,code⟩ := rows hp
    exact ZFC.h_kpair_l CM hw reg wχ hH code ((read y).mp (ih y yx) (tr x xX y yx) r cr) bH
  apply ZFC.h_small_closed_l I CM hw reg wχ hH _ ηχ size
  intro s hs
  obtain ⟨x,xX,cs⟩ := (tab.1 s).mp hs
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
  obtain ⟨O,b,empty,bB,top⟩ := lcoll_on_order_l Z coll
  obtain ⟨w,k,a,t,T,cw,ck,ca,ct,_,_,nT,force⟩ := co_levy_ma_tail_name_l CM hw wη hκ κη reg strong rank coll O bB empty
  obtain ⟨pre,ccc,tailtop⟩ := co_ma_tail_structure_l Z.1 force
  have nz {p} (hp : M.mem p B) : p ≠ B := fun eq => KP.mem_irrefl_d K B (eq ▸ hp)
  obtain ⟨X,hX⟩ := KP.exists_insert K η η
  obtain ⟨W,G,tab⟩ := check_image_exists_l Z b X
  have tr : M.TransitiveSet X := fun x hx y hy => (hX y).mpr (.inl (by
    rcases (hX x).mp hx with xη | rfl
    · exact reg.isCardinal.1.transitive x xη y hy
    · exact hy))
  have supp : Supp_d M B W := fun s hs p hp => by
    obtain ⟨x,hx,cx⟩ := (tab.1 s).mp hs
    obtain ⟨y,r,hy,cy,hr⟩ := (check_mem_l M Z.1 (check_ind_l M Z) cx p).mp hp
    exact ⟨r,b,hr,(tab.1 r).mpr ⟨y,tr x hx y hy,cy⟩,bB⟩
  have aW := (tab.1 a).mpr ⟨η,(hX η).mpr (.inr rfl),ca⟩
  obtain ⟨u,eu,uω⟩ := hw.1.1
  have bu := Z.1.eq_of_same_members b u (fun x => iff_of_false (empty x) (eu x))
  have bη : M.mem b η := bu.symm ▸ reg.isCardinal.1.transitive ω wη u uω
  have tW := (tab.1 t).mpr ⟨b,(hX b).mpr (.inl bη),ct⟩
  obtain ⟨C,S,step,L⟩ := two_step_on_l O Z supp aW nT bB pre
  obtain ⟨d,_,dC,dtop⟩ := two_step_top_l O Z step nT tW (nz bB) tailtop
  obtain ⟨P,F,hP,_,emb⟩ := two_step_embed_l O Z step L nT tW tailtop
  have PB : P = B := Z.1.eq_of_same_members P B fun p => (hP p).trans ⟨And.left,fun hp => ⟨hp,nz hp,top p hp⟩⟩
  subst P
  have inj : M.IsSetInjectionFromTo I F B C := by
    refine ⟨⟨⟨emb.graph,emb.functional⟩,?_,?_⟩,emb.injective⟩
    · exact fun p => ⟨fun hp => emb.total p hp (nz hp),fun ⟨x,hx⟩ => (emb.domain p x hx).1⟩
    · intro p hp
      obtain ⟨x,hx⟩ := emb.total p hp (nz hp)
      exact ⟨x,(emb.domain p x hx).2.2.1,hx⟩
  obtain ⟨BV,f,hf⟩ := lcoll_v_eta_equinum_l CM hw wη hκ κη reg strong rank coll
  obtain ⟨f',hf'⟩ := ZF.exists_inverseBijection Z I hf
  obtain ⟨G',hG'⟩ := ZF.exists_inverseBijection Z I tab.2.1
  obtain ⟨i,hi⟩ := ZF.exists_identityBijection Z I η
  have inf : M.IsInfiniteCardinal I ω η := ⟨reg.isCardinal,
    ZF.exists_inclusionInjection Z I (reg.isCardinal.1.transitive ω wη)⟩
  obtain ⟨g,hg⟩ := ZF.infinite_insert_l I Z hw inf ⟨i,hi.1⟩ hX
  have Wη := ZF.exists_compositionInjection Z I hG'.1 hg
  obtain ⟨D,hD⟩ := ZF.exists_cartesianProduct Z I B W
  have sub : M.MemberSubset C D := fun x hx => by
    obtain ⟨p,s,hps,hs,hp,_⟩ := (step.conditions x).mp hx
    exact (hD x).mpr ⟨p,hp.1,s,hs,hps⟩
  obtain ⟨j,hj⟩ := ZF.exists_inclusionInjection Z I sub
  obtain ⟨l,hl⟩ := ZF.infinite_product_l I Z hw inf ⟨f,hf.1⟩ Wη hD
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
  refine ⟨C,S,d,b,a,T,W,w,k,t,L,⟨dC,dtop⟩,eq,cut,cert,empty,ca,step,nT,force,?_,
    co_levy_ma_extension_l CM hw wη hκ κη reg strong rank coll cw ck ca ct step L nT force⟩
  intro χ H rχ ηχ hH
  have wχ := rχ.isCardinal.1.transitive η ηχ ω wη
  have bH := ZF.h_transitive_l I Z hH η (ZF.h_ordinal_l I Z rχ.isLimitOrdinal hH ηχ) b bη
  have WH := co_check_table_hchi_l CM hw inf rχ wχ ηχ hH bH tr tab Wη
  obtain ⟨e,he⟩ := ZFC.inaccessible_enumeration_l I CM hw wη reg strong rank
  obtain ⟨e',he'⟩ := ZF.exists_inverseBijection Z I he
  have BH := (hH B).mpr (ZF.hmem_of_subset_l I Z rχ.isLimitOrdinal (v_transitive_l I rank) BV ηχ ⟨e',he'.1⟩)
  have DH := ZFC.h_product_l CM hw rχ wχ hH BH WH hD
  have CH := ZF.h_subsets_l I Z rχ.isLimitOrdinal hH DH C sub
  refine ⟨CH,ZFC.h_relation_l CM hw rχ wχ hH CH CH ?_⟩
  intro p ps
  obtain ⟨x,y,xy⟩ := step.graph p ps
  have h := (step.relation x y).mp ⟨p,xy,ps⟩
  exact ⟨x,h.1,y,h.2.1,xy⟩

end YesMetaZFC.SetTheory.Pmax
