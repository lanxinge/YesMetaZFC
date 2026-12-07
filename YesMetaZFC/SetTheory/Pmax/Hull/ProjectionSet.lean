import YesMetaZFC.SetTheory.Pmax.Hull.InternalProjection

/-! # 传递坍塌中实际存在的投影集合 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project Internal InnerModel LargeCardinal Descriptive
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

private noncomputable def mh_projection_set_m {n} (ω Q T A D : Term n) : Formula 1 n :=
  .forallE (.iff (.mem .newest D.weaken) (.conj (.mem .newest A.weaken)
    (mh_projection_m ω.weaken Q.weaken T.weaken .newest)))

private theorem mh_projection_set_closed_l {n} (ω Q T A D : Term n) (hw : ω.freeSupport = [])
    (hq : Q.freeSupport = []) (ht : T.freeSupport = []) (ha : A.freeSupport = []) (hd : D.freeSupport = []) :
    (mh_projection_set_m ω Q T A D).FreeClosed := by
  simp -implicitDefEqProofs [mh_projection_set_m, mh_projection_m, Definitional.Formula.FreeClosed, hw, hq, ht, ha, hd]

private theorem mh_projection_set_model_l {c K R : M.Domain} (src : Smem_d I c K R) (tr : M.TransitiveSet K)
    {n} (ρ : Env (smdl_structure_l I (R := R) src.1.2.1) n) (ω Q T A D : Term n) :
    Formula.satisfies ρ (mh_projection_set_m ω Q T A D) ↔
      ∀ x : (smdl_structure_l I (R := R) src.1.2.1).Domain, M.mem x.val (D.eval ρ).val ↔
        M.mem x.val (A.eval ρ).val ∧ ∃ q, M.mem q K ∧ Mh_branch_d (ω.eval ρ).val (Q.eval ρ).val (T.eval ρ).val x.val q := by
  simp only [mh_projection_set_m, Formula.satisfies_forall_iff, Formula.satisfies_iff_iff, Formula.satisfies_conj_iff,
    Formula.satisfies_mem_iff, smem_member_l I src.1 src.2, mh_projection_model_l Z src tr,
    Definitional.Term.eval_weaken, Definitional.Term.eval_newest]

/-- 先在源遗传片段内得到完整投影集合，再用同一逆初等图反射它的存在与定义。
    返回真实集合本身及其坍塌前的原值。 -/
theorem mh_projection_set_l {ω θ K c R N d S j Q T F Q' T' A A' : M.Domain}
    (hw : M.IsOmega ω) (lim : M.IsLimitOrdinal θ) (hK : H_d I θ K)
    (dst : Smem_d I c K R) (src : Smem_d I d N S) (trN : M.TransitiveSet N)
    (map : Smap_d I ω d c N K j) (wj : Rd_entry_d ω ω j) (qj : Rd_entry_d Q' Q j) (tj : Rd_entry_d T' T j)
    (aj : Rd_entry_d A' A j) (space : Fseq_space_d I ω Q F) (reals : Baire_d I ω A) :
    ∃ D D', M.mem D' N ∧ Rd_entry_d D' D j ∧ M.MemberSubset D A ∧
      (∀ x, M.mem x D ↔ Tp_projection_d I ω ω Q F T x) ∧
      ∀ x, M.mem x N → (M.mem x D' ↔ Tp_projection_d I ω ω Q F T x) := by
  let K₀ := smdl_structure_l I (R := R) dst.1.2.1
  let N₀ := smdl_structure_l I (R := S) src.1.2.1
  let trK := ZF.h_transitive_l I Z hK
  have aK := map.1.1.output_mem_of_pairMember aj
  have tK := map.1.1.output_mem_of_pairMember tj
  let ξ : Env M 3 := ⟨fun i => [ω,Q,T].get i,fun _ => ω⟩
  let ψ : UnarySchema 3 := {
    code := closedₛ[mh_projection_closed_l _ _ _ _ rfl rfl rfl rfl] mh_projection_m (.bound 1) (.bound 2) (.bound 3) .newest }
  have sat x : ψ.denote ξ x ↔ Tp_projection_d I ω ω Q F T x :=
    readₛ mh_projection_sat_l Z (ξ.push x) (.bound 1) (.bound 2) (.bound 3) .newest hw space
  obtain_dep ⟨D,sep⟩ := ZF.separation_exists_d Z ψ ξ A
  have sub : M.MemberSubset D A := fun x h => ((sep x).mp h).1
  have dK := ZF.h_subsets_l I Z lim hK aK D sub
  have real x (p : Tp_projection_d I ω ω Q F T x) : M.mem x A :=
    p.elim fun _ h => (reals.2 x).mpr h.2.2.1
  have read x : M.mem x D ↔ Tp_projection_d I ω ω Q F T x :=
    (sep x).trans ⟨fun h => (sat x).mp h.2,fun h => ⟨real x h,(sat x).mpr h⟩⟩
  let ρ : Env N₀ 4 := ⟨fun i => [⟨ω,map.1.1.input_mem_of_pairMember wj⟩,
      ⟨Q',map.1.1.input_mem_of_pairMember qj⟩,⟨T',map.1.1.input_mem_of_pairMember tj⟩,
      ⟨A',map.1.1.input_mem_of_pairMember aj⟩].get i,fun _ => ⟨ω,map.1.1.input_mem_of_pairMember wj⟩⟩
  let η : Env K₀ 4 := ⟨fun i => [⟨ω,map.1.1.output_mem_of_pairMember wj⟩,
      ⟨Q,map.1.1.output_mem_of_pairMember qj⟩,⟨T,tK⟩,⟨A,aK⟩].get i,
      fun _ => ⟨ω,map.1.1.output_mem_of_pairMember wj⟩⟩
  let φ := mh_projection_set_m (.bound (1 : Fin 5)) (.bound 2) (.bound 3) (.bound 4) .newest
  have closed : φ.FreeClosed := mh_projection_set_closed_l _ _ _ _ _ rfl rfl rfl rfl rfl
  have graph : ∀ i, Rd_entry_d (ρ.bound i).val (η.bound i).val j :=
    Fin.cases wj (Fin.cases qj (Fin.cases tj (Fin.cases aj (fun i => Fin.elim0 i))))
  have decode (v : K₀.Domain) : Formula.satisfies (η.push v) φ ↔
      ∀ x : K₀.Domain, M.mem x.val v.val ↔ M.mem x.val D := by
    refine (mh_projection_set_model_l Z dst trK (η.push v) (.bound 1) (.bound 2) (.bound 3) (.bound 4) .newest).trans ?_
    apply forall_congr'
    intro x
    change (M.mem x.val v.val ↔ M.mem x.val A ∧ ∃ q, M.mem q K ∧ Mh_branch_d ω Q T x.val q) ↔ _
    exact iff_congr Iff.rfl ((and_congr Iff.rfl (mh_projection_hmem_l Z hw lim hK tK space)).trans
      ((and_iff_right_of_imp (real x.val)).trans (read x.val).symm))
  let v : K₀.Domain := ⟨D,dK⟩
  have p₀ := (decode v).mpr (fun _ => Iff.rfl)
  have transfer := smap_source_l I Z hw src.1 dst.1 map (.existsE φ) closed ρ η graph
  obtain_dep ⟨u,pu⟩ := (Formula.satisfies_exists_iff _ _).mp
    (transfer.mpr ((Formula.satisfies_exists_iff _ _).mpr ⟨v,p₀⟩))
  obtain_dep ⟨E,eK,ue⟩ := map.1.1.2.2 u.val u.property
  let e : K₀.Domain := ⟨E,eK⟩
  have pe := (smap_source_l I Z hw src.1 dst.1 map φ closed (ρ.push u) (η.push e) (Fin.cases ue graph)).mp pu
  have eq : E = D := Z.1.eq_of_same_members E D fun x =>
    ⟨fun hx => ((decode e).mp pe ⟨x,trK E eK x hx⟩).mp hx,
     fun hx => ((decode e).mp pe ⟨x,trK D dK x hx⟩).mpr hx⟩
  have ud : Rd_entry_d u.val D j := eq ▸ ue
  refine_pack ⟨D,u.val,u.property,ud,sub,read,fun x xN => ?_⟩
  obtain_dep ⟨y,_,xy⟩ := map.1.1.2.2 x xN
  have wN := map.1.1.input_mem_of_pairMember wj
  have nat := map.natural_l Z hw trN trK src dst wN
  have fix (fx : Fn0_d ω ω x) : x = y := map.1.1.1.2 x x y
    (map.fixed_function_l Z hw trN trK src dst wj nat wN xN fx (fun _ _ h => nat _ (fx.bound_l h).2)) xy
  refine (map.member_l I Z hw src dst xy ud).trans ⟨fun hy => ?_,fun hx => ?_⟩
  · have fy := fn0_of_function_l (ZF.modelsKP Z) ((reals.2 y).mp (sub y hy))
    have fx := (map.function_l Z hw trN trK src dst wj wj xy).mpr fy
    exact (read x).mp ((fix fx).symm ▸ hy)
  · have fx := fn0_of_function_l (ZF.modelsKP Z) ((reals.2 x).mp (real x hx))
    exact fix fx ▸ (read x).mpr hx

end YesMetaZFC.SetTheory.Pmax
