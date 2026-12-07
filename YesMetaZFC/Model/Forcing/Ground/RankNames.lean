import YesMetaZFC.Model.Forcing.Ground.Inaccessible
import YesMetaZFC.SetTheory.InaccessibleHierarchy
import YesMetaZFC.SetTheory.Card.Cofinality.RangeBound

/-! # 小力迫后的整个不可达秩层使用地面低秩名字 -/
namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project SetTheory.InnerModel
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))

/-- 不可达秩内的全部扩张集合由地面同秩名字给出。
    在扩张内部选取每个成员的最小代表秩，正则性使这些秩有界。
    规范化使用这个实际有界名字池，因而也得到低秩地面代表。 -/
theorem rank_name_cover_l {ω δ X B R z b : M.Domain}
    (hw : M.IsOmega ω) (above : M.mem ω δ)
    (reg : M.IsRegularCardinal I δ) (strong : M.IsStrongLimitCardinal I δ)
    (ground : V_d I δ X) (low : M.mem B X) (O : Cond_order_d M B R z)
    {G : M.Domain → Prop} (g : Generic_d M B R z G) (gb : G b)
    (e : M.Domain → (extension_l M Z B R z G).Domain) (ei : Function.Injective e)
    (ef : ∀ a y, (extension_l M Z B R z G).mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    (ec : ∀ a t, Check_d M b a t → Qval_d M B R z G t (e a))
    {Y : (extension_l M Z B R z G).Domain}
    (rank : V_d (kp_pair_l (ZF.modelsKP (preserves_zf_l O Z g))) (e δ) Y) :
    ∀ x, (extension_l M Z B R z G).mem x Y →
      ∃ τ, M.mem τ X ∧ Qval_d M B R z G τ x := by
  classical
  let E := extension_l M Z B R z G
  let CE := preserves_zfc_l O CM g
  let ZE := ZFC.models_zf_l CE
  let J := kp_pair_l (ZF.modelsKP ZE)
  have bp := (g.proper b gb).1
  obtain_dep ⟨μ,μδ,small⟩ := ZFC.inaccessible_member_small_l CM hw above reg strong ground low
  obtain_dep ⟨rL,sL⟩ := small_inaccessible_l CM hw above small μδ reg strong O g gb e ei ef ec
  have wL := (image_member_l e ei ef).mpr above
  have hwE := image_omega_l (hEN := ZE.1) e ei ef Z (internal_foundation_l O Z g) hw
    (fun x => KP.difference_exists_d (ZF.modelsKP ZE) x (e ω))
  let φ : UnarySchema 1 := {code := closedₛ name_m (.bound 1) .newest}
  let ξ : Env M 1 := ⟨fun _ => B,fun _ => B⟩
  obtain_dep ⟨K,ks⟩ := ZF.separation_exists_d Z φ ξ X
  have km t : M.mem t K ↔ M.mem t X ∧ Name_d M B t :=
    (ks t).trans (and_congr_right fun _ => readₛ name_sat_l M Z.1 ..)
  have kS : Supp_d M B K := by
    intro t ht p hp
    obtain_dep ⟨S,tS,sS⟩ := ((km t).mp ht).2
    obtain_dep ⟨a,c,pair,ha,hc⟩ := sS t tS p hp
    have edge : Entry_d M a c t := ⟨p,pair,hp⟩
    exact ⟨a,c,pair,(km a).mpr
      ⟨(rd_entry_transitive_l (v_transitive_l I ground) ((km t).mp ht).1 edge).1,⟨S,ha,sS⟩⟩,hc⟩
  obtain_dep ⟨A,F,fn,rf⟩ := name_rank_graph_l Z K
  obtain_dep ⟨D,_,df⟩ := support_values_l Z O g bp kS e ec
  have entries {t a : E.Domain} (edge : Entry_d E t a (e F)) :
      ∃ s γ, M.mem s K ∧ Rk_d I s γ ∧ e s = t ∧ e γ = a := by
    obtain_dep ⟨s,γ,sg,st,ga⟩ := (image_entries_l e ef fn.1.1 t a).mp edge
    exact_pack ⟨s,γ,((rf s γ).mp sg).1,((rf s γ).mp sg).2,st,ga⟩
  let ρ : Env E 2 := ⟨Fin.cases D (fun _ => e F),fun _ => D⟩
  let θ : BinarySchema 2 := {
    code := closedₛ .existsE (.conj (rd_entry0_m .newest (.bound 2) (.bound 3))
      (rd_entry0_m .newest (.bound 1) (.bound 4))) }
  have tr x a : θ.denote ρ x a ↔ ∃ t, Entry_d E t x D ∧ Entry_d E t a (e F) := by
    simp only [schema_eval,θ,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,rd_entry0_sat_l ZE.1]
    rfl
  have repr {x a : E.Domain} (h : θ.denote ρ x a) :
      ∃ t γ, M.mem t K ∧ Rk_d I t γ ∧ Qval_d M B R z G t x ∧ e γ = a := by
    obtain_dep ⟨t,tx,ta⟩ := (tr x a).mp h
    obtain_dep ⟨s,γ,sk,rγ,rfl,rfl⟩ := entries ta
    obtain_dep ⟨v,_,eq,vx⟩ := (df _ _).mp tx
    exact_pack ⟨s,γ,sk,rγ,ei eq ▸ vx,rfl⟩
  have choose {t γ : M.Domain} {x : E.Domain} (tk : M.mem t K) (rγ : Rk_d I t γ)
      (tx : Qval_d M B R z G t x) : θ.denote ρ x (e γ) := by
    have edge := (rf t γ).mpr ⟨tk,rγ⟩
    exact (tr _ _).mpr ⟨e t,(df _ _).mpr ⟨t,tk,rfl,tx⟩,
      (image_entry_iff_l e ei ef (KP.exists_pair (ZF.modelsKP Z)) ZE.1 t γ F).mp edge⟩
  have dom {x a : E.Domain} (h : θ.denote ρ x a) : E.mem a (e δ) := by
    obtain_dep ⟨t,γ,tk,rγ,_,rfl⟩ := repr h
    exact (image_member_l e ei ef).mpr ((ZF.rk_mem_l I Z rγ ground).mp ((km t).mp tk).1)
  let ψ : BinarySchema 2 := {
    code := closedₛ .conj θ.code.erase (.forallE (.imp
      (.existsE (.conj (rd_entry0_m .newest (.bound 3) (.bound 4))
        (rd_entry0_m .newest (.bound 1) (.bound 5)))) (Formula.subset (.bound 1) .newest))) }
  have least x a : ψ.denote ρ x a ↔ θ.denote ρ x a ∧
      ∀ c, θ.denote ρ x c → E.MemberSubset a c := by
    simp only [schema_eval,ψ,θ,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
      Formula.satisfies_forall_iff,Formula.satisfies_imp_iff,Formula.satisfies_subset_iff,rd_entry0_sat_l ZE.1]
    rfl
  have step (x : E.Domain) (xY : E.mem x Y)
      (ih : ∀ y, E.mem y x → ∃ t, M.mem t K ∧ Qval_d M B R z G t y) :
      ∃ t, M.mem t K ∧ Qval_d M B R z G t x := by
    have total y (hy : E.mem y x) : ∃ a, ψ.denote ρ y a := by
      obtain_dep ⟨t,tk,ty⟩ := ih y hy
      obtain ⟨γ,rγ⟩ := ZF.rk_exists_l I Z t
      have pos := choose tk rγ ty
      let ξ : UnarySchema 3 := {code := θ.code}
      obtain_dep ⟨C,cs⟩ := ZF.separation_exists_d ZE ξ (ρ.push y) (e δ)
      have mem a : E.mem a C ↔ E.mem a (e δ) ∧ θ.denote ρ y a := cs a
      obtain_dep ⟨a,ha,first⟩ := rL.isCardinal.1.wellOrder.least C (fun c hc => ((mem c).mp hc).1)
        ⟨e γ,(mem _).mpr ⟨dom pos,pos⟩⟩
      refine ⟨a,(least y a).mpr ⟨((mem a).mp ha).2,fun c hc => ?_⟩⟩
      rcases first c ((mem c).mpr ⟨dom hc,hc⟩) with eq | lt
      · exact fun d hd => (eq d).mp hd
      · exact (rL.isCardinal.1.mem (dom hc)).transitive.memberSubset lt
    obtain_dep ⟨f,hf,fm⟩ := ZF.exists_setFunctionFromTo_of_denote ZE J ψ ρ (source := x) (target := e δ) total
      (fun y _ a c ha hc => by
        obtain_dep ⟨pa,la⟩ := (least y a).mp ha
        obtain_dep ⟨pc,lc⟩ := (least y c).mp hc
        exact ZE.1.eq_of_same_members a c (fun d => ⟨la c pc d,lc a pa d⟩))
      (fun y a _ ha => dom ((least y a).mp ha).1)
    obtain_dep ⟨μ,μL,small⟩ := ZFC.inaccessible_member_small_l CE hwE wL rL sL rank xY
    obtain_dep ⟨β,βL,bound⟩ := ZF.ord_range_bound_l J ZE rL μL small hf
    obtain ⟨ν,νL,rfl⟩ := (ef δ β).mp βL
    obtain_dep ⟨V,rV⟩ := ZF.v_exists_l I Z (reg.isCardinal.1.mem νL)
    obtain_dep ⟨L,ls⟩ := KP.intersection_exists_d (ZF.modelsKP Z) K V
    obtain_dep ⟨H,hs⟩ := KP.exists_singleton (ZF.modelsKP Z) b
    obtain_dep ⟨T,ts⟩ := ZF.exists_cartesianProduct Z I L H
    obtain_dep ⟨S,ss⟩ := KP.exists_insert (ZF.modelsKP Z) K T
    have tS : M.mem T S := (ss T).mpr (.inr rfl)
    have sS : Supp_d M B S := by
      intro σ hσ p hp
      rcases (ss σ).mp hσ with old | same
      · obtain_dep ⟨s,c,pair,sk,cb⟩ := kS σ old p hp
        exact ⟨s,c,pair,(ss s).mpr (.inl sk),cb⟩
      · obtain_dep ⟨s,sk,c,ch,pair⟩ := (ts p).mp (same ▸ hp)
        exact ⟨s,c,pair,(ss s).mpr (.inl ((ls s).mp sk).1),((hs c).mp ch).symm ▸ bp⟩
    obtain_dep ⟨v,tv⟩ := name_value_l (R := R) (z := z) (U := G) ⟨S,tS,sS⟩
    obtain_dep ⟨s,_,sx⟩ := value_name_l x
    have sub : E.MemberSubset x v := by
      intro y hy
      obtain_dep ⟨a,av,edge⟩ := bound.2.2 y hy
      obtain_dep ⟨t,γ,tk,rγ,ty,rfl⟩ := repr ((least y a).mp ((fm y a).mp edge).2).1
      have tV := (ZF.rk_mem_l I Z rγ rV).mpr ((image_member_l e ei ef).mp av)
      obtain_dep ⟨p,pair⟩ := (I).total t b
      exact (qval_mem_l O Z g tv).mpr
        ⟨t,b,⟨p,pair,(ts p).mpr ⟨t,(ls t).mpr ⟨tk,tV⟩,b,(hs b).mpr rfl,pair⟩⟩,gb,ty⟩
    obtain_dep ⟨q,nq,_,source,qx⟩ := normalize_name_l O Z g sS tS sx tv sub
    obtain_dep ⟨P,products⟩ := ZF.exists_cartesianProduct Z I V B
    have vX := ZF.v_mem_l I Z rV ground νL
    have pX := ZF.v_product_mem_l I Z ground reg.isLimitOrdinal vX low products
    obtain_dep ⟨U,qu,su⟩ := nq
    have qX : M.mem q X := v_subset_mem_l I ground pX (fun p hp => by
      obtain_dep ⟨a,c,pair,_,hc⟩ := su q qu p hp
      obtain_dep ⟨d,⟨p',pair',hp'⟩,_⟩ := source a c ⟨p,pair,hp⟩
      obtain_dep ⟨t,tl,d',_,pair''⟩ := (ts p').mp hp'
      exact (products p).mpr ⟨a,(kpair_injective_l M pair' pair'').1.symm ▸ ((ls t).mp tl).2,c,hc,pair⟩)
    exact ⟨q,(km q).mpr ⟨qX,U,qu,su⟩,qx⟩
  let α : UnarySchema 2 := {code := closedₛ .neg (.existsE (rd_entry0_m .newest (.bound 1) (.bound 2)))}
  obtain_dep ⟨U,us⟩ := ZF.separation_exists_d ZE α ρ Y
  have missing x : E.mem x U ↔ E.mem x Y ∧ ¬ ∃ t, Entry_d E t x D := by
    rw [us x]
    simp only [schema_read, α,Formula.satisfies_neg_iff,Formula.satisfies_exists_iff,rd_entry0_sat_l ZE.1]
    rfl
  intro x hx
  apply Classical.byContradiction
  intro no
  have xu : E.mem x U := (missing x).mpr ⟨hx,fun ⟨a,ax⟩ => by
    obtain_dep ⟨t,tk,_,tx⟩ := (df a x).mp ax
    exact no ⟨t,((km t).mp tk).1,tx⟩⟩
  obtain_dep ⟨y,yu,min⟩ := internal_foundation_l O Z g U ⟨x,xu⟩
  obtain_dep ⟨yY,ny⟩ := (missing y).mp yu
  have children (v : E.Domain) (vy : E.mem v y) : ∃ t, M.mem t K ∧ Qval_d M B R z G t v := by
    have vY := v_transitive_l J rank y yY v vy
    apply Classical.byContradiction
    intro none
    exact min v ((missing v).mpr ⟨vY,fun ⟨a,av⟩ => by
      obtain_dep ⟨t,tk,_,tv⟩ := (df a v).mp av
      exact none ⟨t,tk,tv⟩⟩) vy
  obtain_dep ⟨t,tk,ty⟩ := step y yY children
  exact ny ⟨e t,(df _ _).mpr ⟨t,tk,rfl,ty⟩⟩

end YesMetaZFC.Model.Forcing.Internal
