import YesMetaZFC.SetTheory.Pmax.Condition.PreparationBadHullRankForce
import YesMetaZFC.SetTheory.Pmax.Condition.PreparationWoodinCollapse

/-! # 同一 Woodin 目标内的坏壳目录与首段隶属力迫 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Prep LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 规范名称在源内逐条读取，并在目标内仍命名原载体的全部名称值。 -/
private theorem co_woodin_ng_name_l {ω δ L X R A V N S F i δ' : M.Domain}
    (hw : M.IsOmega ω) (tr : M.TransitiveSet X)
    (strong : Wd_closed_strength_d Z ω δ L X R A V N S F i δ')
    (nx : Nonempty {a // M.mem a X}) (ny : Nonempty {a // M.mem a N})
    (ZX : (rt_model_l X nx).Models ZF) (ZN : (rt_model_l N ny).Models ZF)
    {B H p : (rt_model_l X nx).Domain} {C K q : (rt_model_l N ny).Domain}
    (bc : Rd_entry_d B.val C.val i) (hk : Rd_entry_d H.val K.val i) (pq : Rd_entry_d p.val q.val i)
    (name : Ng_name_d M B.val H.val p.val) :
    Ng_name_d (rt_model_l N ny) C K q := by
  let D := rt_model_l X nx
  let E := rt_model_l N ny
  have full (a : D.Domain) (x : M.Domain) :
      M.mem x a.val ↔ ∃ y : D.Domain, D.mem y a ∧ y.val = x :=
    ⟨fun h => ⟨⟨x,tr _ a.property x h⟩,h,rfl⟩,fun ⟨_,h,e⟩ => e ▸ h⟩
  have src : Ng_name_d D B H p := ⟨(rt_name_iff_l Z tr nx ZX).mp name.1,fun s a =>
    ((image_entry_iff_l (M := D) (N := M) Subtype.val (fun _ _ => Subtype.ext) full
      (KP.exists_pair (ZF.modelsKP ZX)) Z.1 s a p).trans
      ((name.2 s.val a.val).trans (and_congr_right fun _ =>
        and_congr (rt_name_iff_l Z tr nx ZX) Iff.rfl)))⟩
  let ρ : Env D 3 := ⟨Fin.cases B (Fin.cases H (fun _ => p)),fun _ => B⟩
  let η : Env E 3 := ⟨Fin.cases C (Fin.cases K (fun _ => q)),fun _ => C⟩
  let φ : Formula 1 3 := ng_name_m (.bound 0) (.bound 1) (.bound 2)
  have sat : Formula.satisfies ρ φ := (ng_name_sat_l D ZX.1 ρ (.bound 0) (.bound 1) (.bound 2)).mpr src
  exact (ng_name_sat_l E ZN.1 η (.bound 0) (.bound 1) (.bound 2)).mp
    ((spred_source_l I Z hw strong.embedding nx ny φ (ng_name_m_freeClosed _ _ _ rfl rfl rfl)
      ρ η (Fin.cases bc (Fin.cases hk (fun _ => pq)))).mp sat)

/-- 坏壳目录的准确性与主条件的目录隶属力迫进入同一个传递目标。
    原首段条件和空顶条件逐点固定，坏壳和载体的名称仍是目标中的规范名称。 -/
theorem co_lcoll_woodin_bad_catalog_l
    {ω κ δ η X T A L V N S F i δ' b B R H s w k μ α X₀ μ₀ p₀ W : M.Domain}
    (hw : M.IsOmega ω) (wκ : M.mem ω κ) (κδ : M.mem κ δ) (δη : M.mem δ η)
    (rδ : M.IsRegularCardinal I δ) (sδ : M.IsStrongLimitCardinal I δ)
    (rη : M.IsRegularCardinal I η) (sη : M.IsStrongLimitCardinal I η)
    (rank : V_d I η X) (rankδ : V_d I δ W) (rankL : V_d I L V)
    (limL : M.IsLimitOrdinal L) (δL : M.mem δ L)
    (strong : Wd_closed_strength_d Z ω δ L X T A V N S F i δ')
    (early : Lcoll_d I ω κ δ B R)
    (empty : ∀ x, ¬ M.mem x b) (cw : Check_d M b ω w) (ck : Check_d M b κ k)
    (μX : M.mem μ X) (sX : M.mem s X) (αX : M.mem α X)
    (HX : M.mem H X) (xH : M.MemberSubset X₀ H) (xsmall : M.CardinalLessOrEqual I X₀ ω)
    (nμ : Ng_name_d M B H μ) (ns : Name_d M B s) (nα : Name_d M B α)
    (nμ₀ : Ng_name_d M B X₀ μ₀) (pB : M.mem p₀ B)
    (cat : Forces_d M B R B co_bad_catalog_s.code.erase ((co_bad_catalog_env_l w k μ α).push s) b)
    (hit : Mem_force_d M B R B p₀ μ₀ s) (ny : Nonempty {a // M.mem a N}) :
    let E := rt_model_l N ny
    ∃ C U t q h H' X' w' k' : E.Domain, ∃ ξ : Env E 5,
      Rd_entry_d B C.val i ∧ Rd_entry_d R U.val i ∧ t.val = b ∧ q.val = p₀ ∧
      Rd_entry_d μ₀ h.val i ∧
      (∀ j, Rd_entry_d (((co_bad_catalog_env_l w k μ α).push s).bound j) (ξ.bound j).val i) ∧
      Rd_entry_d H H'.val i ∧ Rd_entry_d X₀ X'.val i ∧
      (∀ y, M.mem y X'.val ↔ ∃ x, M.mem x X₀ ∧ Rd_entry_d x y i) ∧
      Ng_name_d E C H' (ξ.bound 3) ∧ Ng_name_d E C X' h ∧
      Forces_d E C U C co_bad_catalog_s.code.erase ξ t ∧
      Mem_force_d E C U C q h (ξ.bound 0) ∧
      E.mem t C ∧ Entry_d E q t U ∧
      (∀ j, Name_d E C (ξ.bound j)) ∧ Lcoll_d I ω κ δ' C.val U.val ∧
      w'.val = ω ∧ k'.val = κ ∧ Check_d E t w' (ξ.bound 1) ∧ Check_d E t k' (ξ.bound 2) := by
  intro E
  let K := ZF.modelsKP Z
  have wδ := rδ.isCardinal.1.transitive κ κδ ω wκ
  have wη := rη.isCardinal.1.transitive δ δη ω wδ
  have κη := rη.isCardinal.1.transitive δ δη κ κδ
  obtain_dep ⟨O,b₁,e₁,b₁B,top₁⟩ := lcoll_on_order_l Z early
  have beq : b₁ = b := Z.1.eq_of_same_members b₁ b
    (fun x => ⟨fun h => (e₁ x h).elim,fun h => (empty x h).elim⟩)
  have bB : M.mem b B := beq ▸ b₁B
  have bn : b ≠ B := fun e => KP.mem_irrefl_d K B (e ▸ bB)
  obtain_dep ⟨BX,RX⟩ := (lcoll_on_inacc_v_mem_l CM hw wη rη sη κη rank).2
    δ δ B R δη (fun _ h => h) early
  have small := (lcoll_on_inacc_v_mem_l CM hw wδ rδ sδ κδ rankδ).1
    δ B R (fun _ h => h) early
  have fixed := strong.low_fixed_l Z hw rank rη.isLimitOrdinal rankL limL δL rankδ
  have eb := fixed b (small b bB)
  have ep := fixed p₀ (small p₀ pB)
  have ew := strong.critical.fixed ω wδ
  have ek := strong.critical.fixed κ κδ
  let ρ := (co_bad_catalog_env_l w k μ α).push s
  have bound : ∀ j, M.mem (ρ.bound j) X := Fin.cases sX (Fin.cases
    (lcoll_check_v_mem_l CM rη rank empty ω w wη cw)
    (Fin.cases (lcoll_check_v_mem_l CM rη rank empty κ k κη ck)
      (Fin.cases μX (fun _ => αX))))
  have names : ∀ j, Name_d M B (ρ.bound j) := Fin.cases ns (Fin.cases
    (check_name_l M (check_range_l M Z) bB cw) (Fin.cases
      (check_name_l M (check_range_l M Z) bB ck) (Fin.cases nμ.1 (fun _ => nα))))
  have X₀X := v_subset_mem_l I rank HX xH
  have μ₀X := co_ng_name_rank_l Z rank rη.isLimitOrdinal BX X₀X nμ₀
  obtain_dep ⟨_,_,src,dst,map,zx,zn⟩ := strong.models
  obtain_dep ⟨C,CN,eC⟩ := map.1.1.2.2 B BX
  obtain_dep ⟨U,UN,eU⟩ := map.1.1.2.2 R RX
  obtain_dep ⟨h,hN,eh⟩ := map.1.1.2.2 μ₀ μ₀X
  obtain_dep ⟨H',HN,eH⟩ := map.1.1.2.2 H HX
  obtain_dep ⟨X',XN,eX⟩ := map.1.1.2.2 X₀ X₀X
  obtain_dep ⟨f,ef⟩ := Classical.axiomOfChoice (fun j => map.1.1.2.2 _ (bound j))
  let nx : Nonempty {a // M.mem a X} := ⟨⟨B,BX⟩⟩
  let D := rt_model_l X nx
  let B₀ : D.Domain := ⟨B,BX⟩
  let R₀ : D.Domain := ⟨R,RX⟩
  let b₀ : D.Domain := ⟨b,(v_transitive_l I rank) B BX b bB⟩
  let p : D.Domain := ⟨p₀,(v_transitive_l I rank) B BX p₀ pB⟩
  let m : D.Domain := ⟨μ₀,μ₀X⟩
  let HD : D.Domain := ⟨H,HX⟩
  let XD : D.Domain := ⟨X₀,X₀X⟩
  let C₀ : E.Domain := ⟨C,CN⟩
  let U₀ : E.Domain := ⟨U,UN⟩
  let t : E.Domain := ⟨b,map.1.1.output_mem_of_pairMember eb⟩
  let q : E.Domain := ⟨p₀,map.1.1.output_mem_of_pairMember ep⟩
  let w' : E.Domain := ⟨ω,map.1.1.output_mem_of_pairMember ew⟩
  let k' : E.Domain := ⟨κ,map.1.1.output_mem_of_pairMember ek⟩
  let h₀ : E.Domain := ⟨h,hN⟩
  let HE : E.Domain := ⟨H',HN⟩
  let XE : E.Domain := ⟨X',XN⟩
  let σ : Env D 5 := ⟨fun j => ⟨ρ.bound j,bound j⟩,fun _ => b₀⟩
  let ξ : Env E 5 := ⟨fun j => ⟨f j,(ef j).1⟩,fun _ => t⟩
  let ZX := ZFC.models_zf_l (zx.membership_l I Z hw src nx)
  let ZN := ZFC.models_zf_l (zn.membership_l I Z hw dst ny)
  let θ : Env M 5 := ⟨fun j => (σ.bound j).val,fun _ => b⟩
  have cat₀ : Forces_d M B R B co_bad_catalog_s.code.erase θ b :=
    (forces_env_l (B := B) (R := R) (z := B) Z.1 co_bad_catalog_s.code.erase
      co_bad_catalog_s.code.closed ρ θ (fun _ => rfl) b).mp cat
  have down : Forces_d D B₀ R₀ B₀ co_bad_catalog_s.code.erase σ b₀ :=
    co_bad_rank_force_l CM hw wη rη sη rank nx ZX (B := B₀) (R := R₀)
      (z := B₀) (b := b₀) O bB bn σ names cw cat₀
  have move : Forces_d E C₀ U₀ C₀ co_bad_catalog_s.code.erase ξ t :=
    (co_woodin_force_l Z hw strong nx ny (P := B₀) (T := R₀) (z := B₀) (p := b₀)
      (Q := C₀) (U := U₀) (w := C₀) (q := t) eC eU eC eb co_bad_catalog_s.code.erase
    co_bad_catalog_s.code.closed σ ξ (fun j => (ef j).2)).mp down
  let τ : Env D 2 := ⟨Fin.cases m (fun _ => σ.bound 0),fun _ => m⟩
  let η : Env E 2 := ⟨Fin.cases h₀ (fun _ => ξ.bound 0),fun _ => h₀⟩
  let φ : Formula 1 2 := .mem (.bound 0) (.bound 1)
  have srcHit : Mem_force_d D B₀ R₀ B₀ p m (σ.bound 0) :=
    (rt_mem_force_iff_l Z (v_transitive_l I rank) nx ZX nμ₀.1 ns).mp hit
  have srcMem : Forces_d D B₀ R₀ B₀ φ τ p :=
    (forces_mem_l ZX.1 (.bound 0) (.bound 1) τ p).mpr srcHit
  have dstMem : Forces_d E C₀ U₀ C₀ φ η q :=
    (co_woodin_force_l Z hw strong nx ny (P := B₀) (T := R₀) (z := B₀) (p := p)
      (Q := C₀) (U := U₀) (w := C₀) (q := q) eC eU eC ep φ ⟨rfl,rfl⟩ τ η
      (Fin.cases eh (fun _ => (ef 0).2))).mp srcMem
  have shell : Ng_name_d E C₀ XE h₀ :=
    co_woodin_ng_name_l CM hw (v_transitive_l I rank) strong nx ny ZX ZN
      (B := B₀) (H := XD) (p := m) (C := C₀) (K := XE) (q := h₀) eC eX eh nμ₀
  have carrier : Ng_name_d E C₀ HE (ξ.bound 3) :=
    co_woodin_ng_name_l CM hw (v_transitive_l I rank) strong nx ny ZX ZN
      (B := B₀) (H := HD) (p := σ.bound 3) (C := C₀) (K := HE) (q := ξ.bound 3) eC eH (ef 3).2 nμ
  have points := (strong.countable_image_l Z hw rank rη.isLimitOrdinal X₀X xsmall eX).2
  have full (a : D.Domain) (x : M.Domain) :
      M.mem x a.val ↔ ∃ y : D.Domain, D.mem y a ∧ y.val = x :=
    ⟨fun h => ⟨⟨x,(v_transitive_l I rank) _ a.property x h⟩,h,rfl⟩,fun ⟨_,h,e⟩ => e ▸ h⟩
  have top : Entry_d E q t U₀ := by
    let ε : Env D 3 := ⟨Fin.cases p (Fin.cases b₀ (fun _ => R₀)),fun _ => p⟩
    let ε' : Env E 3 := ⟨Fin.cases q (Fin.cases t (fun _ => U₀)),fun _ => q⟩
    let φ : Formula 1 3 := entry_m (.bound 0) (.bound 1) (.bound 2)
    have pbM : Entry_d M p₀ b R := beq ▸ top₁ p₀ pB
    have pb : Entry_d D p b₀ R₀ :=
      (image_entry_iff_l (M := D) (N := M) Subtype.val (fun _ _ => Subtype.ext) full
        (KP.exists_pair (ZF.modelsKP ZX)) Z.1 p b₀ R₀).mpr pbM
    exact (entry_sat_l E ZN.1 ε' (.bound 0) (.bound 1) (.bound 2)).mp
      ((spred_source_l I Z hw strong.embedding nx ny φ (entry_m_freeClosed _ _ _ rfl rfl rfl)
        ε ε' (Fin.cases ep (Fin.cases eb (fun _ => eU)))).mp
          ((entry_sat_l D ZX.1 ε (.bound 0) (.bound 1) (.bound 2)).mpr pb))
  have targetNames (j : Fin 5) : Name_d E C₀ (ξ.bound j) := by
    let ε : Env D 2 := ⟨Fin.cases B₀ (fun _ => σ.bound j),fun _ => B₀⟩
    let ε' : Env E 2 := ⟨Fin.cases C₀ (fun _ => ξ.bound j),fun _ => C₀⟩
    let φ : Formula 1 2 := name_m (.bound 0) (.bound 1)
    have sat : Formula.satisfies ε φ := (name_sat_l D ZX.1 ε (.bound 0) (.bound 1)).mpr
      ((rt_name_iff_l Z (v_transitive_l I rank) nx ZX (B := B₀) (t := σ.bound j)).mp (names j))
    exact (name_sat_l E ZN.1 ε' (.bound 0) (.bound 1)).mp
      ((spred_source_l I Z hw strong.embedding nx ny φ (name_m_freeClosed _ _ rfl rfl)
        ε ε' (Fin.cases eC (fun _ => (ef j).2))).mp sat)
  have tC : E.mem t C₀ := (map.member_l I Z hw src dst eb eC).mp bB
  have collapse := (co_woodin_lcoll_image_l CM hw wκ κδ δη rη sη rank strong early ny
    (C := C₀) (Q := U₀) eC eU).1
  have checked (n : Fin 5) (v : E.Domain) (e : Rd_entry_d v.val v.val i)
      (h : Check_d M b v.val (ρ.bound n)) : Check_d E t v (ξ.bound n) := by
    let u : D.Domain := ⟨v.val,map.1.1.input_mem_of_pairMember e⟩
    let ε : Env D 3 := ⟨Fin.cases b₀ (Fin.cases u (fun _ => σ.bound n)),fun _ => b₀⟩
    let ε' : Env E 3 := ⟨Fin.cases t (Fin.cases v (fun _ => ξ.bound n)),fun _ => t⟩
    let φ : Formula 1 3 := check_m (.bound 0) (.bound 1) (.bound 2)
    have sat : Formula.satisfies ε φ := (check_sat_l D ZX.1 ε (.bound 0) (.bound 1) (.bound 2)).mpr
      ((rt_check_iff_l Z (v_transitive_l I rank) nx ZX (b := b₀) (x := u) (t := σ.bound n)).mp h)
    exact (check_sat_l E ZN.1 ε' (.bound 0) (.bound 1) (.bound 2)).mp
      ((spred_source_l I Z hw strong.embedding nx ny φ (check_m_freeClosed _ _ _ rfl rfl rfl)
        ε ε' (Fin.cases eb (Fin.cases e (fun _ => (ef n).2)))).mp sat)
  exact_pack ⟨C₀,U₀,t,q,h₀,HE,XE,w',k',ξ,eC,eU,rfl,rfl,eh,fun j => (ef j).2,eH,eX,points,carrier,shell,move,
    (forces_mem_l ZN.1 (.bound 0) (.bound 1) η q).mp dstMem,tC,top,targetNames,collapse,
    rfl,rfl,checked 1 w' ew cw,checked 2 k' ek ck⟩

/-- 任一接受固定首段条件的目标泛型中，两个规范名称的值是实际名称池，
    且小壳值满足完整的原坏壳公式。 -/
theorem co_woodin_bad_value_l {E : Structure.{u}} (ZE : E.Models ZF)
    {C U t q h H X : E.Domain} (O : Cond_order_d E C U C)
    (ξ : Env E 5) (names : ∀ i, Name_d E C (ξ.bound i))
    (carrier : Ng_name_d E C H (ξ.bound 3)) (shell : Ng_name_d E C X h)
    (cat : Forces_d E C U C co_bad_catalog_s.code.erase ξ t)
    (hit : Mem_force_d E C U C q h (ξ.bound 0)) (tC : E.mem t C) (top : Entry_d E q t U)
    {G : E.Domain → Prop} (g : Generic_d E C U C G) (qg : G q) :
    let F := extension_l E ZE C U C G
    ∃ η : Env F 5, ∃ Y : F.Domain,
      (∀ i, Qval_d E C U C G (ξ.bound i) (η.bound i)) ∧
      Qval_d E C U C G h Y ∧
      (∀ x, F.mem x (η.bound 3) ↔ Ng_mem_d E C U C G H x) ∧
      (∀ x, F.mem x Y ↔ Ng_mem_d E C U C G X x) ∧
      Sp_bad_hull_d (kp_pair_l (ZF.modelsKP (preserves_zf_l O ZE g)))
        (η.bound 1) (η.bound 2) (η.bound 3) (η.bound 4) Y := by
  intro F
  let ρ : Env E 5 := ⟨ξ.bound,fun _ => ξ.bound 0⟩
  have n (s : Term 5) : Name_d E C (s.eval ρ) := by
    cases s with
    | bound i => exact names i
    | free _ => exact names 0
  let η := qenv_l (R := U) (z := C) (U := G) ZE ρ n
  have vals : ∀ i, Qval_d E C U C G (ξ.bound i) (η.bound i) :=
    fun i => qenv_val_l ZE ρ n (.bound i)
  obtain_dep ⟨Y,vY⟩ := name_value_l (R := U) (z := C) (U := G) shell.1
  have T := preserves_zf_l O ZE g
  have tg := g.upward q t qg tC top
  have sat := (forcing_closed_truth_l ZE O g co_bad_catalog_s.code.erase
    co_bad_catalog_s.code.closed ξ η vals).mp ⟨t,tg,cat⟩
  simp only [co_bad_catalog_s, schema_read] at sat
  have accurate := (co_bad_catalog_sat_l (kp_pair_l (ZF.modelsKP T)) T.1 η
    (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 0)).mp sat
  exact_pack ⟨η,Y,vals,vY,ng_value_l O ZE g carrier (vals 3),ng_value_l O ZE g shell vY,
    (accurate Y).mp ((qval_mem_forcing_l O ZE g vY (vals 0)).mp ⟨q,qg,hit⟩)⟩

/-- 在接受外层主条件的同一泛型中，目标内的小壳是坏壳，原行的指定成员同时命中所选迹。 -/
theorem co_woodin_bad_hit_l (ZM : M.Models ZF) {N : M.Domain} (tr : M.TransitiveSet N)
    (ny : Nonempty {a // M.mem a N}) (ZE : (rt_model_l N ny).Models ZF)
    {C U t q h H X w k a c τ : (rt_model_l N ny).Domain}
    (O : Cond_order_d M C.val U.val C.val)
    (ξ : Env (rt_model_l N ny) 5) (names : ∀ i, Name_d (rt_model_l N ny) C (ξ.bound i))
    (carrier : Ng_name_d (rt_model_l N ny) C H (ξ.bound 3))
    (shell : Ng_name_d (rt_model_l N ny) C X h)
    (cat : Forces_d (rt_model_l N ny) C U C co_bad_catalog_s.code.erase ξ t)
    (hit : Mem_force_d (rt_model_l N ny) C U C q h (ξ.bound 0))
    (tC : M.mem t.val C.val) (top : Entry_d (rt_model_l N ny) q t U)
    (cw : Check_d (rt_model_l N ny) t w (ξ.bound 1))
    (ck : Check_d (rt_model_l N ny) t k (ξ.bound 2))
    (ca : Check_d M t.val a.val c.val) (nτ : Name_d M C.val τ.val)
    (row : Entry_d M τ.val t.val (ξ.bound 4).val)
    {p : M.Domain} (pq : Below_d M C.val U.val C.val p q.val)
    (pτ : Mem_force_d M C.val U.val C.val p c.val τ.val)
    {G : M.Domain → Prop} (g : Generic_d M C.val U.val C.val G) (pg : G p) :
    let E := rt_model_l N ny
    let G₀ : E.Domain → Prop := fun x => G x.val
    let F := extension_l E ZE C U C G₀
    let O₀ : Cond_order_d E C U C := rt_cond_order_l tr ny (B := C) (R := U) (z := C) O
    let g₀ : Generic_d E C U C G₀ := rt_generic_l tr ny (B := C) (R := U) (z := C) g
    ∃ η : Env F 5, ∃ Y T : F.Domain, ∃ e : E.Domain → F.Domain,
      Function.Injective e ∧
      (∀ x y, F.mem y (e x) ↔ ∃ z, E.mem z x ∧ e z = y) ∧
      (∀ x s, Check_d E t x s → Qval_d E C U C G₀ s (e x)) ∧
      (∀ i, Qval_d E C U C G₀ (ξ.bound i) (η.bound i)) ∧
      (∀ x, F.mem x (η.bound 3) ↔ Ng_mem_d E C U C G₀ H x) ∧
      (∀ x, F.mem x Y ↔ Ng_mem_d E C U C G₀ X x) ∧
      η.bound 1 = e w ∧ η.bound 2 = e k ∧
      Sp_bad_hull_d (kp_pair_l (ZF.modelsKP (preserves_zf_l O₀ ZE g₀)))
        (e w) (e k) (η.bound 3) (η.bound 4) Y ∧
      Qval_d E C U C G₀ τ T ∧ F.mem (e a) T ∧ F.mem T (η.bound 4) := by
  intro E G₀ F O₀ g₀
  have qC : M.mem q.val C.val := hit.1
  have qg := g.upward p q.val pg qC pq.2.2
  have tg := g₀.upward q t qg tC top
  obtain_dep ⟨η,Y,vals,_,ambient,small,bad⟩ :=
    co_woodin_bad_value_l ZE O₀ ξ names carrier shell cat hit tC top g₀ qg
  obtain_dep ⟨e,hv,he,hi⟩ := check_map_l O₀ ZE g₀ tg
  have wEq := qval_unique_l (vals 1) (hv w (ξ.bound 1) cw)
  have kEq := qval_unique_l (vals 2) (hv k (ξ.bound 2) ck)
  have ca₀ : Check_d E t a c := (rt_check_iff_l ZM tr ny ZE).mp ca
  have nc := check_name_l M (check_range_l M ZM) tC ca
  let r : E.Domain := ⟨p,tr _ C.property p pq.1⟩
  have hit₀ : Mem_force_d E C U C r c τ :=
    (rt_mem_force_iff_l ZM tr ny ZE nc nτ).mp pτ
  have nτ₀ : Name_d E C τ := (rt_name_iff_l ZM tr ny ZE).mp nτ
  obtain_dep ⟨T,vT⟩ := name_value_l (R := U) (z := C) (U := G₀) nτ₀
  have trace : F.mem (e a) T :=
    (qval_mem_forcing_l O₀ ZE g₀ (hv a c ca₀) vT).mp ⟨r,pg,hit₀⟩
  have member : F.mem T (η.bound 4) := (qval_mem_l O₀ ZE g₀ (vals 4)).mpr
    ⟨τ,t,(rt_entry_l tr ny ZM.1 τ t (ξ.bound 4)).mpr row,tg,vT⟩
  exact_pack ⟨η,Y,T,e,hi,he,hv,vals,ambient,small,wEq,kEq,wEq ▸ kEq ▸ bad,vT,trace,member⟩

end YesMetaZFC.SetTheory.Pmax
