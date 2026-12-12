import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSupportApplication
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaTarski
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaCondensation
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaRange
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateMasterDiagonal
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateMasterBounds
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateMasterProjectum
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSupportOrdinal
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSupportSmallSubset
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateInitialAgreement
import YesMetaZFC.SetTheory.Collapse.RelationIso

/-! # 第一主码回拉商的外延坍塌

两个不同的商元素由原层的一个对称差成员区分。这个成员有较小归约能生成的
名字，因此见证已经在源商中。对非对角隶属图应用 Mostowski 坍塌，再由有限
名字的见证闭包证明逆图的 Σ₁ 初等性。 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

/-- 较小归约的名字商坍塌为实际相对 Jensen 层，其逆图保持 Σ₁ 真值并取到标准参数。 -/
theorem Ra_r1_d.pullback_collapse_l (Z : M.Models ZF)
    {ω A α c C R ρ p β B Q d S T γ L H A₀ β₀ B₀ Q₀ ρ₀ c₀ R₀ j : M.Domain}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (hC : Ja_value_d A α C)
    (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) c C A R)
    (hρ : Ra_pr1_d (ZF.modelsKP Z) ω c C ρ) (h : Ra_r1_d (ZF.modelsKP Z) ω A α c C ρ p β B Q d S)
    (og : M.IsOrdinal γ) (hL : Ra_order_value_d A γ C L)
    (seed : ∀ y, M.mem y T ↔ M.mem y ρ ∨ y = p) (hull : Ra_sw_hull_d (ZF.modelsKP Z) ω A C L T H)
    (ob₀ : M.IsOrdinal β₀) (h₀ : Ja_value_d A₀ β₀ B₀) (ht₀ : Ra_height_d ρ₀ B₀) (lim₀ : M.IsLimitOrdinal ρ₀)
    (s₀ : Spred_d (kp_pair_l (ZF.modelsKP Z)) c₀ B₀ Q₀ R₀)
    (f : Spred_s0map_d (kp_pair_l (ZF.modelsKP Z)) c₀ R₀ d S j s₀.1 h.model.1) :
    let k := ZF.modelsKP Z
    let I := kp_pair_l k
    ∃ v N E q X c' S' g N₀ E₀ q₀ X₀ S₀ j₀ g₀ Y F, Ra_nq_d k ω B Q ρ N E q X c' S' g H A v ∧
      Ra_nq_pull_d k ω B₀ Q₀ ρ₀ N₀ E₀ q₀ X₀ S₀ j₀ g₀ N q X S' j v ∧
      (∃ U U', Rd_entry_d U U' g₀ ∧ Rd_entry_d U' p g) ∧ M.TransitiveSet Y ∧ M.IsSetBijectionFromTo I F X₀ Y ∧
      (∀ U V x y, Rd_entry_d U x F → Rd_entry_d V y F → (Rd_entry_d U V S₀ ∧ U ≠ V ↔ M.mem x y)) ∧
      ∃ A' e R' j' b, ∃ hs' : Spred_d I e Y A' R', Spred_s1map_d I e R' c R j' hs'.1 hs.1 ∧
        (∃ y, Rd_entry_d y p j') ∧ M.IsOrdinal b ∧ Ja_value_d A' b Y ∧ M.MemberSubset b α ∧
        (∀ P P', Rd_entry_d P P' j → Finite_d I ω P → M.MemberSubset P ρ₀ → ∃ y, Rd_entry_d y P' j') ∧
        (∀ a x, M.mem a ρ₀ → Rd_entry_d a x j → M.mem x ρ ∧ Rd_entry_d a x j') ∧
        (∀ u, Rd_entry_d u p j' → Finite_d I ω p → (∀ x, M.mem x p → M.IsOrdinal x) →
          Finite_d I ω u ∧ (∀ x, M.mem x u → M.IsOrdinal x) ∧ (u = p ∨ Op_lt_d u p)) ∧
        Ra_r1_read_d k ω ρ₀ Q₀ e Y p j j' ∧ M.MemberSubset ρ₀ Y ∧ ¬ M.mem Q₀ Y ∧
        (∀ u, Rd_entry_d u p j' → Ra_mc_d k ω e Y ρ₀ u Q₀ ∧ Ra_r1_gen_d k ω e Y ρ₀ u) ∧
        (∀ ξ D, M.mem ξ ρ₀ → Ra_s1_subset_d I ω e Y ξ D →
          ∃ W t U, M.mem W B₀ ∧ M.mem t B₀ ∧ Rd_fun_d .pair t t t U ∧ Rd_fun_d .prod ξ U ξ W ∧
            ∀ V, Ra_cut_d Q₀ W V → Rd_fiber_d V t D) ∧
        (∀ σ, Ra_pr1_d k ω e Y σ → M.MemberSubset σ ρ₀) := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  let K := ZF.models_kpi_l Z
  let Nᵣ := smdl_structure_l I (R := R) hs.1.2.1
  let tr₀ := ja_value_trans_l K h₀
  let tr := ja_value_trans_l K h.level
  let trC := ja_value_trans_l K hC
  let cl₀ := (ja_value_closed_l K ob₀ h₀).1
  have ωρ₀ := ra_limit_omega_l Z hw lim₀
  have low₀ a (ha : M.mem a ρ₀) := ((ht₀ a).mp ha).1
  have nat₀ a (ha : M.mem a ω) := low₀ a (ωρ₀ a ha)
  have pc := hull.2.1.1 p (hull.1 p ((seed p).mpr (.inr rfl)))
  obtain_dep ⟨v,N,E,q,X,c',S',g,quot,value⟩ := h.support_quotient_l Z hw oa hC hs hρ og hL seed hull
  obtain_dep ⟨N₀,E₀,q₀,X₀,S₀,j₀,g₀,pull⟩ := quot.pullback_quotient_l Z hw ob₀ h₀ ht₀ lim₀ h.height tr s₀ h.model f
  obtain_dep ⟨D,wf,edge⟩ := pull.wf_l Z quot
  have image {P P'} (pp : Rd_entry_d P P' j) (pf : Finite_d I ω P) (pr : M.MemberSubset P ρ₀) :=
    f.low_image_l Z hw s₀ h.model tr₀ tr cl₀ nat₀ lim₀.1 h.height pp pf pr
  -- 目标取值有来自源头的名字时，正向相等查询把这个名字纳入源商。
  have back {P P' x} (pp : Rd_entry_d P P' j) (pf : Finite_d I ω P) (pr : M.MemberSubset P ρ₀)
      (val : Ra_nv_val_d k A C L p P' x) : ∃ U U', Rd_entry_d U U' g₀ ∧ Rd_entry_d U' x g := by
    obtain_dep ⟨pf',pr'⟩ := image pp pf pr
    obtain_dep ⟨U',pu',ux⟩ := (value (f.inject.1.output_mem_of_pairMember pp) pf' pr').mpr val
    have yes := ((quot.names P').mp (quot.classes.function.bound_l pu').1).2.2.2
    have both := quot.pullback_query_l Z hw ob₀ h₀ ht₀ lim₀ h.height tr s₀ h.model f pp pp pf pf pr pr .eq true
    have pn := (pull.names P).mpr ⟨f.inject.1.input_mem_of_pairMember pp,pf,pr,both.mpr yes⟩
    obtain_dep ⟨U,_,pu⟩ := pull.classes.function.2.1 P pn
    exact ⟨U,U',(pull.commute pu).mpr ⟨P',(pull.image P P').mpr ⟨pn,pp⟩,pu'⟩,ux⟩
  have witness {n} {φ : Formula 1 (n+1)} (hφ : Pr_sigma1_d φ) (cφ : φ.FreeClosed) (η : Env Nᵣ n)
      (names : ∀ i, ∃ P P', Finite_d I ω P ∧ M.MemberSubset P ρ₀ ∧ Rd_entry_d P P' j ∧
        Ra_nv_val_d k A C L p P' (η.bound i).val) (ex : ∃ z, Formula.satisfies (η.push z) φ) :
      ∃ z, (∃ U U', Rd_entry_d U U' g₀ ∧ Rd_entry_d U' z.val g) ∧ Formula.satisfies (η.push z) φ := by
    obtain_dep ⟨P,P',z,pf,pr,pp,val,hz⟩ := h.pullback_family_l Z hw oa hC hs og hL pc ob₀ h₀ ht₀ lim₀ s₀ f hφ cφ η names ex
    exact ⟨z,back pp pf pr val,hz⟩
  have pIn : ∃ U U', Rd_entry_d U U' g₀ ∧ Rd_entry_d U' p g := by
    obtain_dep ⟨e,empty,ew⟩ := hw.1.1
    have ee := f.nat_fixed_l Z hw s₀ h.model tr₀ tr nat₀ e ew
    have fin := ZF.finite_empty_l I Z hw empty
    let ψ := Formula.extensionalEq (.bound 0 : Term 3) (.bound 2)
    let φ := pr_base_m ψ
    have dψ : ψ.IsDelta0 := .atom ..
    have δ : Pr_delta_d φ := .pure dψ
    have cp : φ.FreeClosed := pr_base_closed_l _ ((Formula.extensionalEq_freeClosed_iff ..).mpr ⟨rfl,rfl⟩)
    have sat (x : {y // M.mem y C}) : Formula.satisfies
        (⟨fun u => [x,⟨e,h.initial e (f.inject.1.output_mem_of_pairMember ee)⟩,⟨p,pc⟩].get u,fun _ => ⟨p,pc⟩⟩ :
          Env (smdl_structure_l I (R := R) hs.1.2.1) 3) φ ↔ x.val = p := by
      dsimp only [φ,ψ]
      rw [pr_base_sat_l I k hs trC _ _ dψ,Formula.satisfies_extensionalEq_iff_eq Z.1]
      rfl
    obtain_dep ⟨P,P',x,fp,pr,pp,val,hx⟩ := h.pullback_witness_l Z hw oa hC hs og hL pc ob₀ h₀ ht₀ lim₀ s₀ f ee fin
      (fun y hy => (empty y hy).elim) (.bounded δ) cp ⟨⟨p,pc⟩,(sat ⟨p,pc⟩).mpr rfl⟩
    exact back pp fp pr ((sat x).mp hx ▸ val)
  have rep (U : M.Domain) (uX : M.mem U X₀) : ∃ P P' U' x, Finite_d I ω P ∧ M.MemberSubset P ρ₀ ∧
      Rd_entry_d P P' j ∧ Rd_entry_d U U' g₀ ∧ Rd_entry_d U' x g ∧ Ra_nv_val_d k A C L p P' x := by
    obtain_dep ⟨P,pu⟩ := (pull.classes.range U).mp uX
    obtain_dep ⟨U',u'X,uu⟩ := pull.classMap.1.2.2 U uX
    obtain_dep ⟨P',pp₀,pu'⟩ := (pull.commute pu).mp uu
    obtain_dep ⟨pn,pp⟩ := (pull.image P P').mp pp₀
    obtain_dep ⟨_,pf,pr,_⟩ := (pull.names P).mp pn
    obtain_dep ⟨pf',pr'⟩ := image pp pf pr
    obtain_dep ⟨x,_,ux⟩ := quot.values.1.1.2.2 U' u'X
    exact ⟨P,P',U',x,pf,pr,pp,uu,ux,(value (f.inject.1.output_mem_of_pairMember pp) pf' pr').mp ⟨U',pu',ux⟩⟩
  have same {U V U' V' x y} (uu : Rd_entry_d U U' g₀) (vv : Rd_entry_d V V' g₀)
      (ux : Rd_entry_d U' x g) (vy : Rd_entry_d V' y g) : U = V ↔ x = y := by
    constructor
    · intro eq
      have e := pull.classMap.1.1.2 V U' V' (eq ▸ uu) vv
      exact quot.values.1.1.1.2 V' x y (e ▸ ux) vy
    · intro eq
      have e := quot.values.1.2 U' V' y (eq ▸ ux) vy
      exact pull.classMap.2 U V V' (e ▸ uu) vv
  have mem {U V U' V' x y} (uu : Rd_entry_d U U' g₀) (vv : Rd_entry_d V V' g₀)
      (ux : Rd_entry_d U' x g) (vy : Rd_entry_d V' y g) : Rd_entry_d U V D ↔ M.mem x y := by
    have law := (pull.atoms uu vv).trans (quot.atoms ux vy)
    refine (edge U V).trans ⟨fun ⟨e,ne⟩ => (law.mp e).elim id (fun eq => (ne ((same uu vv ux vy).mpr eq.1)).elim),?_⟩
    exact fun xy => ⟨law.mpr (.inl xy),fun e => KP.mem_irrefl_d k y (((same uu vv ux vy).mp e) ▸ xy)⟩
  have ext : Wc_ext_d X₀ D := by
    classical
    intro U uX V vX agree
    apply Classical.byContradiction
    intro ne
    obtain_dep ⟨P,P',U',x,pf,pr,pp,uu,ux,hx⟩ := rep U uX
    obtain_dep ⟨O,O',V',y,of,orr,oo,vv,vy,hy⟩ := rep V vX
    have xy := fun eq => ne ((same uu vv ux vy).mpr eq)
    obtain_dep ⟨z,diff⟩ : ∃ z, ¬ (M.mem z x ↔ M.mem z y) := by
      apply Classical.byContradiction
      intro none
      exact xy (Z.1.eq_of_same_members x y fun z => Classical.not_not.mp (fun no => none ⟨z,no⟩))
    have zC : M.mem z C := by
      apply Classical.byContradiction
      intro nz
      exact diff (iff_of_false (fun h => nz (trC x (hx.mem_l trC) z h)) (fun h => nz (trC y (hy.mem_l trC) z h)))
    -- 对称差见证是有限名字联合查询的一个实例。
    let η : Env Nᵣ 2 := ⟨Fin.cases ⟨x,hx.mem_l trC⟩ (fun _ => ⟨y,hy.mem_l trC⟩),fun _ => ⟨p,pc⟩⟩
    let φ : Formula 1 3 := .neg (.iff (pr_mem_m .newest (.bound 1)) (pr_mem_m .newest (.bound 2)))
    have hφ : Pr_sigma1_d φ := .bounded (.neg (.iff (.member ..) (.member ..)))
    have cp : φ.FreeClosed := ⟨pr_mem_closed_l _ _ rfl rfl,pr_mem_closed_l _ _ rfl rfl⟩
    have test (w : Nᵣ.Domain) : Formula.satisfies (η.push w) φ ↔ ¬ (M.mem w.val x ↔ M.mem w.val y) := by
      simp only [φ,Formula.satisfies_neg_iff,Formula.satisfies_iff_iff,pr_mem_sat_l I k hs]
      rfl
    obtain_dep ⟨w,⟨Z₀,Z',zz,zx⟩,sat⟩ := witness hφ cp η
      (Fin.cases ⟨P,P',pf,pr,pp,hx⟩ (fun _ => ⟨O,O',of,orr,oo,hy⟩)) ⟨⟨z,zC⟩,(test ⟨z,zC⟩).mpr diff⟩
    have law := (test w).mp sat
    exact law ((mem zz uu zx ux).symm.trans ((agree Z₀ (pull.classMap.1.input_mem_of_pairMember zz)).trans (mem zz vv zx vy)))
  obtain_dep ⟨Y,F,trY,_,bij,read⟩ := wc_iso_l k (ZF.separates_l Z) wf ext
  have membership U V x y (ux : Rd_entry_d U x F) (vy : Rd_entry_d V y F) :=
    (edge U V).symm.trans (read U V x y ux vy)
  obtain_dep ⟨F',inv,iv⟩ := ZF.exists_inverseBijectionWithPairs Z I bij
  obtain_dep ⟨J,jF,jr⟩ := ZF.exists_compositionFunction Z I inv.1.1 pull.classMap.1
  obtain_dep ⟨j',jf,graph⟩ := ZF.exists_compositionFunction Z I jF quot.values.1.1
  have lift {y x} (yx : Rd_entry_d y x j') : ∃ U U', Rd_entry_d U y F ∧ Rd_entry_d U U' g₀ ∧ Rd_entry_d U' x g := by
    obtain_dep ⟨_,U',yu',ux⟩ := (graph y x).mp yx
    obtain_dep ⟨_,U,yu,uu⟩ := (jr y U').mp yu'
    exact ⟨U,U',(iv y U).mp yu,uu,ux⟩
  have entry {U U' y x} (uy : Rd_entry_d U y F) (uu : Rd_entry_d U U' g₀) (ux : Rd_entry_d U' x g) : Rd_entry_d y x j' := by
    have yy := bij.1.1.output_mem_of_pairMember uy
    exact (graph y x).mpr ⟨yy,U',(jr y U').mpr ⟨yy,U,(iv y U).mpr uy,uu⟩,ux⟩
  have ji : M.IsSetInjectionFromTo I j' Y C := ⟨jf.mono_target_l I hull.2.1.1,fun y z x yx zx => by
    obtain_dep ⟨U,U',uy,uu,ux⟩ := lift yx
    obtain_dep ⟨V,V',vz,vv,vx⟩ := lift zx
    exact bij.1.1.1.2 V y z (((same uu vv ux vx).mpr rfl) ▸ uy) vz⟩
  have param : ∃ y, Rd_entry_d y p j' := by
    have ex := pIn
    obtain_dep ⟨U,U',uu,up⟩ := ex
    obtain_dep ⟨y,_,uy⟩ := bij.1.1.2.2 U (pull.classMap.1.input_mem_of_pairMember uu)
    exact ⟨y,entry uy uu up⟩
  let η : Env M 2 := ⟨Fin.cases j' (fun _ => A),fun _ => Y⟩
  let ψ : UnarySchema 2 := {code := closedₛ .existsE (.conj (rd_entry0_m (.bound 1) .newest (.bound 2))
    (.mem .newest (.bound 3)))}
  have sat y : ψ.denote η y ↔ ∃ x, Rd_entry_d y x j' ∧ M.mem x A := by
    simp only [ψ,schema_read,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,rd_entry0_sat_l Z.1,Formula.satisfies_mem_iff]
    rfl
  obtain_dep ⟨A',a'⟩ := ZF.separation_exists_d Z ψ η Y
  have mark {y x} (yx : Rd_entry_d y x j') : M.mem y A' ↔ M.mem x A := by
    refine ((a' y).trans ((and_iff_right (jf.input_mem_of_pairMember yx)).trans (sat y))).trans ⟨?_,fun ax => ⟨x,yx,ax⟩⟩
    exact fun ⟨z,yz,az⟩ => jf.1.2 y z x yz yx ▸ az
  have neY := param.imp fun _ yx => jf.input_mem_of_pairMember yx
  obtain_dep ⟨e,R',hs'⟩ := spred_exists_l I Z neY (fun y hy => ((a' y).mp hy).1)
  have atoms y z x t (yx : Rd_entry_d y x j') (zt : Rd_entry_d z t j') : Rd_entry_d y z R' ↔ Rd_entry_d x t R := by
    obtain_dep ⟨U,U',uy,uu,ux⟩ := lift yx
    obtain_dep ⟨V,V',vz,vv,vt⟩ := lift zt
    have xy : y = z ↔ x = t := ⟨fun e => jf.1.2 z x t (e ▸ yx) zt,fun e => ji.2 y z t (e ▸ yx) zt⟩
    have m : M.mem y z ↔ M.mem x t := (read U V y z uy vz).symm.trans (mem uu vv ux vt)
    exact ((hs'.2.2 y z).trans ((and_iff_right (jf.input_mem_of_pairMember yx)).trans (and_iff_right (jf.input_mem_of_pairMember zt)))).trans
      ((or_congr m (and_congr xy (mark yx))).trans (((hs.2.2 x t).trans
        ((and_iff_right (ji.1.output_mem_of_pairMember yx)).trans (and_iff_right (ji.1.output_mem_of_pairMember zt)))).symm))
  have named {x y} (xy : Rd_entry_d x y j') : ∃ P P', Finite_d I ω P ∧ M.MemberSubset P ρ₀ ∧ Rd_entry_d P P' j ∧
      Ra_nv_val_d k A C L p P' y := by
    obtain_dep ⟨U,U',_,uu,ux⟩ := lift xy
    obtain_dep ⟨P,P',V',z,pf,pr,pp,uv,vz,val⟩ := rep U (pull.classMap.1.input_mem_of_pairMember uu)
    have e := pull.classMap.1.1.2 U V' U' uv uu
    exact ⟨P,P',pf,pr,pp,quot.values.1.1.1.2 U' z _ (e ▸ vz) ux ▸ val⟩
  have sound : Spred_s1map_d I e R' c R j' hs'.1 hs.1 := by
    refine_balance [spred_s1map_of_witness_l]
    intro n φ hφ cφ η inside ex
    obtain_dep ⟨z,⟨U,U',uu,uz⟩,sat⟩ := witness hφ cφ η (fun i => (inside i).elim fun _ xy => named xy) ex
    obtain_dep ⟨y,_,uy⟩ := bij.1.1.2.2 U (pull.classMap.1.input_mem_of_pairMember uu)
    exact ⟨z,⟨y,entry uy uu uz⟩,sat⟩
  let emb : Spred_s1_emb_d I Y A' C A j' := ⟨e,R',c,R,hs',hs,sound⟩
  obtain_dep ⟨b,ob,hY⟩ := spred_sigma1_condensation_l I Z hw trY oa hC emb
  obtain_dep ⟨_,G,_,collapse,inv⟩ := (sound.s0_l I).range_collapse_l Z hs' hs
  -- 两层之间的图把有限支撑本身也送进逆坍塌的像。
  have support P P' (pp : Rd_entry_d P P' j) (pf : Finite_d I ω P) (pr : M.MemberSubset P ρ₀) :
      ∃ y, Rd_entry_d y P' j' := by
    let Ψ := Formula.extensionalEq (.bound 0 : Term 3) (.bound 1)
    let φ := pr_base_m Ψ
    have dΨ : Ψ.IsDelta0 := .atom ..
    have cp : φ.FreeClosed := pr_base_closed_l _ ((Formula.extensionalEq_freeClosed_iff ..).mpr ⟨rfl,rfl⟩)
    let s : Nᵣ.Domain := ⟨P',h.initial _ (f.inject.1.output_mem_of_pairMember pp)⟩
    have sat (x : Nᵣ.Domain) : Formula.satisfies (⟨fun i => [x,s,⟨p,pc⟩].get i,fun _ => ⟨p,pc⟩⟩ : Env Nᵣ 3) φ ↔ x.val = P' := by
      dsimp only [φ,Ψ]
      rw [pr_base_sat_l I k hs trC _ _ dΨ,Formula.satisfies_extensionalEq_iff_eq Z.1]
      rfl
    obtain_dep ⟨T,T',x,tf,ts,tt,val,hx⟩ := h.pullback_witness_l Z hw oa hC hs og hL pc ob₀ h₀ ht₀ lim₀ s₀ f pp pf pr
      (.bounded (.pure dΨ)) cp ⟨s,(sat s).mpr rfl⟩
    obtain_dep ⟨U,U',uu,ux⟩ := back tt tf ts val
    obtain_dep ⟨y,_,uy⟩ := bij.1.1.2.2 U (pull.classMap.1.input_mem_of_pairMember uu)
    exact ⟨y,entry uy uu ((sat x).mp hx ▸ ux)⟩
  have ords a x (ar : M.mem a ρ₀) (ax : Rd_entry_d a x j) :
      M.mem x ρ ∧ ∃ y, Rd_entry_d y x j' := by
    obtain_dep ⟨P,pB,pair⟩ := cl₀.exists_l k .pair (low₀ a ar) (low₀ a ar) (low₀ a ar)
    obtain_dep ⟨P',_,pp⟩ := f.inject.1.2.2 P pB
    obtain_dep ⟨o,empty,_⟩ := hw.1.1
    have sing z : M.mem z P ↔ z = a := (pair z).trans ⟨fun h => h.elim id id,Or.inl⟩
    have pf := ZF.finite_insert_l I Z hw (ZF.finite_empty_l I Z hw empty) (fun z => (sing z).trans
      ⟨Or.inr,fun h => h.elim (fun h => (empty z h).elim) id⟩)
    have pr : M.MemberSubset P ρ₀ := fun z hz => ((sing z).mp hz).symm ▸ ar
    obtain_dep ⟨q,qp⟩ := support P P' pp pf pr
    have fp := (f.finite_image_l Z hw s₀ h.model tr₀ tr cl₀ nat₀ pp pf).2
    have spec z : M.mem z P' ↔ z = x := (fp z).trans
      ⟨fun ⟨t,ta,tz⟩ => f.inject.1.1.2 a z x (((sing t).mp ta) ▸ tz) ax,fun eq => ⟨a,(sing a).mpr rfl,eq.symm ▸ ax⟩⟩
    let N₀' := smdl_structure_l I (R := R') hs'.1.2.1
    let σ : Env N₀' 1 := ⟨fun _ => ⟨q,ji.1.input_mem_of_pairMember qp⟩,fun _ => ⟨q,ji.1.input_mem_of_pairMember qp⟩⟩
    let τ : Env Nᵣ 1 := ⟨fun _ => ⟨P',ji.1.output_mem_of_pairMember qp⟩,fun _ => ⟨P',ji.1.output_mem_of_pairMember qp⟩⟩
    let φ := pr_mem_m (.newest : Term 2) (.bound 1)
    have exist := sound.source (.existsE φ) (pr_mem_closed_l _ _ rfl rfl) (.existsE (.bounded (.member ..))) σ τ (fun _ => qp)
    have sat (z : Nᵣ.Domain) : Formula.satisfies (τ.push z) φ ↔ M.mem z.val P' := pr_mem_sat_l I k hs _ _ _
    have s : Formula.satisfies τ (.existsE φ) := (Formula.satisfies_exists_iff ..).mpr
      ⟨⟨x,h.initial _ (f.inject.1.output_mem_of_pairMember ax)⟩,(sat _).mpr ((spec x).mpr rfl)⟩
    obtain_dep ⟨u,su⟩ := (Formula.satisfies_exists_iff ..).mp (exist.mpr s)
    obtain_dep ⟨z,zC,uz⟩ := ji.1.2.2 u.val u.property
    have hsx := sound.source φ (pr_mem_closed_l _ _ rfl rfl) (.bounded (.member ..)) (σ.push u) (τ.push ⟨z,zC⟩) (Fin.cases uz (fun _ => qp))
    have e := (spec z).mp ((sat _).mp (hsx.mp su))
    have ux := e ▸ uz
    exact ⟨(image pp pf pr).2 x ((spec x).mpr rfl),u.val,ux⟩
  -- 一个源序数的原像恰好由较小源序数的原像组成。
  have extend a x (ar : M.mem a ρ₀) (ax : Rd_entry_d a x j) : M.mem x ρ ∧ Rd_entry_d a x j' := by
    let σ : Env M 3 := ⟨fun i => [ρ₀,j,j'].get i,fun _ => ρ₀⟩
    let χ : UnarySchema 3 := {code := closedₛ .imp (.mem .newest (.bound 1)) (.forallE
      (.imp (rd_entry0_m (.bound 1) .newest (.bound 3)) (rd_entry0_m (.bound 1) .newest (.bound 4))))}
    have sat a : χ.denote σ a ↔ M.mem a ρ₀ → ∀ x, Rd_entry_d a x j → Rd_entry_d a x j' := by
      simp only [χ,schema_read,Formula.satisfies_imp_iff,Formula.satisfies_mem_iff,Formula.satisfies_forall_iff,rd_entry0_sat_l Z.1]
      rfl
    have all := ZF.mem_ind_l M Z I χ σ (by
      intro a ih
      apply (sat a).mpr
      intro ar x ax
      obtain_dep ⟨xr,u,ux⟩ := ords a x ar ax
      have uY := ji.1.input_mem_of_pairMember ux
      have eq := Z.1.eq_of_same_members u a (fun y => by
        constructor
        · intro yu
          obtain_dep ⟨z,_,yz⟩ := ji.1.2.2 y (trY u uY y yu)
          have zx := ((sound.s0_l I).mem_l k hs' hs yz ux).mp yu
          obtain_dep ⟨P,P',pf,pr,pp,val⟩ := named yz
          obtain_dep ⟨b,ba,bz⟩ := h.pullback_ordinal_l Z hw oa hC hs og hL pc ob₀ h₀ lim₀ low₀ s₀ f pp pf pr ax xr zx val
          have bz' := (sat b).mp (ih b ba) (lim₀.1.transitive a ar b ba) z bz
          exact ji.2 b y z bz' yz ▸ ba
        · intro ya
          have yr := lim₀.1.transitive a ar y ya
          obtain_dep ⟨z,_,yz⟩ := f.inject.1.2.2 y (low₀ y yr)
          have yz' := (sat y).mp (ih y ya) yr z yz
          exact ((sound.s0_l I).mem_l k hs' hs yz' ux).mpr ((f.mem_l k s₀ h.model yz ax).mp ya))
      exact eq ▸ ux)
    exact ⟨(ords a x ar ax).1,(sat a).mp (all a) ar x ax⟩
  have incY : M.MemberSubset ρ₀ Y := fun x xr => (f.inject.1.2.2 x (low₀ x xr)).elim fun y hy =>
    ji.1.input_mem_of_pairMember (extend x y xr hy.2).2
  have natY x (hx : M.mem x ω) := incY x (ωρ₀ x hx)
  have nat := (sound.s0_l I).nat_fixed_l Z hw hs' hs trY trC natY
  have lim := ja_pr1_limit_l Z hw oa hC (fun ξ hξ => h.initial _ ((h.height ξ).mp hξ).1) hρ
  -- 将实际低序数赋值编码成有限支持，再在坍塌层解出唯一的赋值列。
  have sequence {s m} (mw : M.mem m ω) (fn : M.IsSetFunctionFromTo I s m ρ₀) :
      ∃ s', Rd_entry_d s s' j ∧ Rd_entry_d s s' j' ∧ M.IsSetFunctionFromTo I s' m ρ := by
    obtain_dep ⟨U,P,uB,pB,pf,pr,code⟩ := ja_is_exists_l Z hw ob₀ h₀ lim₀ nat₀ low₀ mw fn
    have sB := rd_finite_seq_mem_l Z hw cl₀ (nat₀ m mw) mw (fn.mono_target_l I low₀)
    obtain_dep ⟨U',u'B,uu⟩ := f.inject.1.2.2 U uB
    obtain_dep ⟨P',_,pp⟩ := f.inject.1.2.2 P pB
    obtain_dep ⟨s',s'B,ss⟩ := f.inject.1.2.2 s sB
    obtain_dep ⟨P₁,p₁⟩ := support P P' pp pf pr
    have mm := f.nat_fixed_l Z hw s₀ h.model tr₀ tr nat₀ m mw
    have code' := (Ra_is_d.image_l k s₀ h.model f tr₀ tr uu mm ss pp).mp code
    have ff := code'.sequence_l Z hw lim (image pp pf pr).2
    obtain_dep ⟨W,g,_,gs,code₀⟩ := code'.pullback_l Z hw hs' hs sound trY trC (nat m mw) p₁ (h.initial _ u'B) (h.initial _ s'B)
    have copy {j y} (jy : Rd_entry_d j y s) : Rd_entry_d j y g := by
      have jw := (hw.isOrdinal k).transitive m mw j (fn.input_mem_of_pairMember jy)
      have yr := fn.output_mem_of_pairMember jy
      obtain_dep ⟨y',_,yy⟩ := f.inject.1.2.2 y (low₀ y yr)
      have jj := f.nat_fixed_l Z hw s₀ h.model tr₀ tr nat₀ j jw
      have jj' := nat j jw
      exact ((sound.s0_l I).entry_l k hs' hs trY trC jj' (extend y y' yr yy).2 gs).mpr
        ((f.entry_l k s₀ h.model tr₀ tr jj yy ss).mp jy)
    have fg := fn0_function_l k code₀.2.1
    have eq : g = s := fg.1.1.eq_of_pairMember_iff Z.1 fn.1.1 fun j y => ⟨fun jy => by
      obtain_dep ⟨x,_,jx⟩ := fn.2.2 j (fg.input_mem_of_pairMember jy)
      exact fg.1.2 j x y (copy jx) jy ▸ jx,copy⟩
    exact ⟨s',ss,eq ▸ gs,ff⟩
  obtain_dep ⟨V,rank⟩ := ZF.v_exists_l I Z (hw.isOrdinal k)
  have natV x (hx : M.mem x ω) := ZF.v_ordinal_mem_l I Z rank hx
  have hf := (sound.s0_l I).hf_fixed_l Z hw rank hs' hs trY trC (ja_value_closed_l K ob hY).1 natY
  have native {u y x a n F r i s s'} (up : Rd_entry_d u p j') (yx : Rd_entry_d y x j') (ss : Rd_entry_d s s' j')
      (ha : Ss1_formula_d I ω a n F r) (iw : M.mem i ω) :
      Ssk_wit_d I ω e Y u a i s y ↔ Ssk_wit_d I ω c C p a i s' x := by
    have aa := hf a (rd_sformula_mem_l Z hw (rd_v_limit_closed_l Z (hw.isLimitOrdinal k) rank) natV ha.1)
    balance [sound.native_truth_l, (nat i iw)]
  have readback : Ra_r1_read_d k ω ρ₀ Q₀ e Y p j j' := by
    intro u x s m a n H' r i z l t q up xr mw fn iw idx num ha key tag
    obtain_dep ⟨s',ss,gs,ff⟩ := sequence mw fn
    obtain_dep ⟨x',_,xx⟩ := f.inject.1.2.2 x (low₀ x xr)
    obtain_dep ⟨x'r,yx⟩ := extend x x' xr xx
    have truth := native up yx gs ha iw
    have row := h.pullback_section_l Z hw ob₀ h₀ lim₀ low₀ s₀ f xx ss x'r mw ff iw idx num ha key tag
    exact ⟨x',s',xx,ss,yx,gs,row.trans truth.symm⟩
  have generated u (up : Rd_entry_d u p j') : Ra_r1_gen_d k ω e Y ρ₀ u :=
    h.pullback_generate_l Z hw oa hC hs og hL pc ob₀ h₀ lim₀ low₀ s₀ f ob hY hs' sound incY up named
      (fun mw fs => (sequence mw fs).imp fun _ data => ⟨data.1,data.2.1⟩)
  have master u (up : Rd_entry_d u p j') : Ra_mc_d k ω e Y ρ₀ u Q₀ :=
    h.pullback_master_l Z hw h₀ ht₀ lim₀ s₀ f readback up
  have missing : ¬ M.mem Q₀ Y := param.elim fun u up =>
    (master u up).not_mem_of_generated_l Z hw ob hY hs' lim₀ incY (ji.1.input_mem_of_pairMember up) (generated u up)
  have bounded ξ D (lt : M.mem ξ ρ₀) (hD : Ra_s1_subset_d I ω e Y ξ D) := param.elim fun u up =>
    (master u up).bounded_trace_l Z hw ob hY hs' lim₀ incY (ji.1.input_mem_of_pairMember up) (generated u up) cl₀ low₀ lt hD
  have upper σ (hσ : Ra_pr1_d k ω e Y σ) := param.elim fun u up =>
    (master u up).projectum_le_l Z hw ob hY hs' lim₀ (ji.1.input_mem_of_pairMember up) missing hσ
  exact ⟨v,N,E,q,X,c',S',g,N₀,E₀,q₀,X₀,S₀,j₀,g₀,Y,F,quot,pull,pIn,trY,bij,membership,A',e,R',j',b,hs',sound,param,ob,hY,
    spred_sigma1_height_l I Z ob oa hY hC emb,support,extend,
    (fun u up => collapse.ordinal_parameter_l Z hw trY ((inv u p).mpr up)),readback,incY,missing,
    (fun u up => ⟨master u up,generated u up⟩),bounded,upper⟩

/-- 源主码有层内列迹时，回拉层以原归约为第一归约，逆坍塌在原归约上延拓原图。 -/
theorem Ra_r1_d.pullback_projectum_l (Z : M.Models ZF)
    {ω A α c C R ρ p β B Q d S T γ L H A₀ β₀ B₀ Q₀ ρ₀ c₀ R₀ e₀ S₀ j : M.Domain}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (hC : Ja_value_d A α C)
    (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) c C A R)
    (hρ : Ra_pr1_d (ZF.modelsKP Z) ω c C ρ) (h : Ra_r1_d (ZF.modelsKP Z) ω A α c C ρ p β B Q d S)
    (og : M.IsOrdinal γ) (hL : Ra_order_value_d A γ C L)
    (seed : ∀ y, M.mem y T ↔ M.mem y ρ ∨ y = p) (hull : Ra_sw_hull_d (ZF.modelsKP Z) ω A C L T H)
    (ob₀ : M.IsOrdinal β₀) (h₀ : Ja_value_d A₀ β₀ B₀) (ht₀ : Ra_height_d ρ₀ B₀) (lim₀ : M.IsLimitOrdinal ρ₀)
    (s₀ : Spred_d (kp_pair_l (ZF.modelsKP Z)) c₀ B₀ Q₀ R₀)
    (f : Spred_s0map_d (kp_pair_l (ZF.modelsKP Z)) c₀ R₀ d S j s₀.1 h.model.1)
    (a₀ : Spred_d (kp_pair_l (ZF.modelsKP Z)) e₀ B₀ A₀ S₀)
    (base : Spred_s0map_d (kp_pair_l (ZF.modelsKP Z)) e₀ S₀ c R j a₀.1 hs.1)
    (amen : Ra_column_amen_d B₀ Q₀ ρ₀) :
    let k := ZF.modelsKP Z
    ∃ Y A' e R' g b u, M.IsOrdinal b ∧ Ja_value_d A' b Y ∧ M.MemberSubset b α ∧
      ∃ s' : Spred_d (kp_pair_l k) e Y A' R', Spred_s1map_d (kp_pair_l k) e R' c R g s'.1 hs.1 ∧
        Rd_entry_d u p g ∧ Ra_pr1_d k ω e Y ρ₀ ∧ Ra_mc_d k ω e Y ρ₀ u Q₀ ∧ Ra_r1_gen_d k ω e Y ρ₀ u ∧
        (∀ a x, M.mem a ρ₀ → Rd_entry_d a x j → M.mem x ρ ∧ Rd_entry_d a x g) ∧
        Ra_r1_d k ω A' b e Y ρ₀ u β₀ B₀ Q₀ c₀ R₀ ∧
        (∀ x, M.mem x B₀ → ∀ y, Rd_entry_d x y g ↔ Rd_entry_d x y j) ∧ Ra_cut_d A' B₀ A₀ := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  let K := ZF.models_kpi_l Z
  let cl₀ := (ja_value_closed_l K ob₀ h₀).1
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,Y,_,_,_,_,trY,_,_,A',e,R',g,b,s',hg,par,ob,hY,ba,_,ord,_,_,_,_,
    master,bounded,upper⟩ := h.pullback_collapse_l Z hw oa hC hs hρ og hL seed hull ob₀ h₀ ht₀ lim₀ s₀ f
  obtain_dep ⟨low,extend,mark⟩ := base.agrees_on_initial_l Z hw ob₀ ob h₀ hY a₀ s' hs (hg.s0_l I)
    (ja_value_trans_l K hC) (fun a x oa ax => (ord a x ((ht₀ a).mpr ⟨base.inject.1.input_mem_of_pairMember ax,oa⟩) ax).2)
  have inc : M.MemberSubset B₀ Y := fun x hx => (f.inject.1.2.2 x hx).elim fun y hy =>
    hg.inject.1.input_mem_of_pairMember (extend x y hy.2)
  have restriction x (hx : M.mem x B₀) y : Rd_entry_d x y g ↔ Rd_entry_d x y j := by
    refine ⟨fun xy => ?_,extend x y⟩
    obtain_dep ⟨z,_,xz⟩ := f.inject.1.2.2 x hx
    exact hg.inject.1.1.2 x z y (extend x z xz) xy ▸ xz
  have cut : Ra_cut_d A' B₀ A₀ := ra_cut_iff_l.mpr (fun x =>
    ⟨fun hx => ⟨a₀.2.1 x hx,(mark x (a₀.2.1 x hx)).mp hx⟩,fun ⟨hb,hx⟩ => (mark x hb).mpr hx⟩)
  have closed ξ D (lt : M.mem ξ ρ₀) (hd : Ra_s1_subset_d I ω e Y ξ D) : M.mem D Y := by
    obtain_dep ⟨W,t,U,_,tB,pair,prod,read⟩ := bounded ξ D lt hd
    obtain_dep ⟨V,hcut⟩ := ra_cut_exists_l k Q₀ W
    have vB := amen ξ lt t tB U W pair prod V hcut
    obtain_dep ⟨E,eB,es⟩ := cl₀.exists_l k .fiber vB tB vB
    have de := Z.1.eq_of_same_members D E (fun x => (read V hcut x).trans (es x).symm)
    exact inc D (de.symm ▸ eB)
  obtain_dep ⟨σ,hσ,_⟩ := ra_pr1_exists_l Z hw s' trY
  have eq : σ = ρ₀ := by
    rcases KP.ordinal_trichotomy_l k hσ.1 lim₀.1 with eq | lt | lt
    · exact eq
    · obtain_dep ⟨D,no,hd⟩ := hσ.2.1
      exact (no (closed σ D lt hd)).elim
    · exact (KP.mem_irrefl_d k ρ₀ (upper σ hσ ρ₀ lt)).elim
  obtain_dep ⟨u,up⟩ := par
  have ba₀ := ja_index_le_of_ordinals_l Z hw ob₀ ob h₀ hY (fun x hx _ => inc x hx)
  obtain_dep ⟨τ,mul,_⟩ := ZF.ordinalMultiplication_existsUnique Z I ω ob₀
  have ht := ja_height_l Z hw ob₀ mul h₀
  have er := Z.1.eq_of_same_members τ ρ₀ (fun x => (ht x).trans (ht₀ x).symm)
  have red : Ra_r1_d k ω A' b e Y ρ₀ u β₀ B₀ Q₀ c₀ R₀ :=
    ⟨⟨ob₀,ba₀,er ▸ mul⟩,inc,low,ht₀,(master u up).1,s₀⟩
  exact ⟨Y,A',e,R',g,b,u,ob,hY,ba,s',hg,up,eq ▸ hσ,(master u up).1,(master u up).2,ord,red,restriction,cut⟩

end YesMetaZFC.SetTheory.InnerModel
