import YesMetaZFC.Model.SetTheory.EM.BlueprintLongStandard

/-! # 原蓝图成员原子沿实际全长秩图下降 -/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel LargeCardinal
universe u
variable {M : Structure.{u}} (z : M.Models ZF)
local notation "I" => kp_pair_l (ZF.modelsKP z)

set_option maxHeartbeats 400000 in
/-- 在覆盖各自支撑的同一个实际递增赋值上，原蓝图的成员任务给出真实成员关系。 -/
theorem bl_code_edge_l {ω α B H κ c X R C S T D K J Δ o p a b l w k v Cf Q S₀ P Tf A Ff : M.Domain}
    (hw : M.IsOmega ω) (ord : M.IsOrdinal κ) (oa : M.IsOrdinal α) (source : Smem_d I c X R) (tr : M.TransitiveSet X)
    (weak : Wsk_d I ω c X B C S T D K)
    (subB : M.MemberSubset B X) (subH : M.MemberSubset H X) (cap : M.MemberSubset H κ)
    (family : Mc_family_d (ZF.modelsKP z) ω κ c X B B Cf Q S₀ P Tf J A Ff)
    (bp : Bp_set_d I ω c X B B H J Δ) (ind : Mc_indiscernible_d I ω c X B B H)
    (ne : o ≠ p) {s t : Bp_term_m I ω B α T}
    (as : KPair_d M a l w) (bt : KPair_d M b k v)
    (cs : Bl_code_d z o p l w s) (ct : Bl_code_d z o p k v t)
    (atom : Bp_mem_d I ω B α T Δ s t) :
    Bl_edge_d z ω c X B o p H a b := by
  classical
  refine ⟨l,w,k,v,as,bt,?_⟩
  intro f place sw tv x y ex ey
  obtain ⟨⟨Q,ff⟩,inc⟩ := place
  let d (a : {x // M.mem x α}) : M.Domain :=
    if h : ∃ x, Rd_entry_d a.val x f then Classical.choose h else B
  have graph a (h : ∃ x, Rd_entry_d a.val x f) : Rd_entry_d a.val (d a) f := by
    simpa only [d,dite_eq_left h] using Classical.choose_spec h
  let e : ({x // M.mem x B} ⊕ {x // M.mem x α}) → M.Domain := Sum.elim Subtype.val d
  have domS := (cs.covers_l z ne).mp sw
  have domT := (ct.covers_l z ne).mp tv
  have valS := cs.value_l z hw ne source tr weak subB subH ff e (fun _ => rfl)
    (fun a ha => graph a (domS a ha)) ex
  have valT := ct.value_l z hw ne source tr weak subB subH ff e (fun _ => rfl)
    (fun a ha => graph a (domT a ha)) ey
  have supported a (ha : a ∈ s.ord_support ∨ a ∈ t.ord_support) := ha.elim (domS a) (domT a)
  have increasing a b ha hb ab := inc _ _ _ _ ab (graph a (supported a ha)) (graph b (supported b hb))
  have value := (bl_assigned_l z hw ord oa source tr weak subB subH cap family bp ind true s t e
    (fun _ => rfl) (fun a ha => ff.output_mem_of_pairMember (graph a (supported a ha)))
    increasing valS valT).mp atom
  exact ((source.2 x y).mp value).2.2

variable (zC : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l zC

/-- 原蓝图 Γ 的每个成员原子在任意实际序数长度上严格降低同一实际秩图。 -/
theorem bl_blueprint_rank_l {ω α B H κ e c X R C S T D K J Δ Cf Q S₀ P Tf A Ff : M.Domain}
    (hw : M.IsOmega ω) (card : M.IsCardinal (kp_pair_l (ZF.modelsKP Z)) κ)
    (above : M.mem ω κ) (oa : M.IsOrdinal α)
    (en : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) e κ H)
    (inc : M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) e κ)
    (source : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (tr : M.TransitiveSet X)
    (weak : Wsk_d (kp_pair_l (ZF.modelsKP Z)) ω c X B C S T D K)
    (subB : M.MemberSubset B X) (subH : M.MemberSubset H X) (cap : M.MemberSubset H κ)
    (family : Mc_family_d (ZF.modelsKP Z) ω κ c X B B Cf Q S₀ P Tf J A Ff)
    (bp : Bp_set_d (kp_pair_l (ZF.modelsKP Z)) ω c X B B H J Δ)
    (ind : Mc_indiscernible_d (kp_pair_l (ZF.modelsKP Z)) ω c X B B H) :
    ∃ β, M.IsOrdinal β ∧ ∃ r : Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B α T → {x // M.mem x β},
      ∀ s t, Bp_mem_d (kp_pair_l (ZF.modelsKP Z)) ω B α T Δ s t → M.mem (r s).val (r t).val := by
  classical
  let kp := ZF.modelsKP Z
  obtain ⟨B₀,hB₀⟩ := KP.exists_insert kp B B
  have b₀ := (hB₀ B).mpr (Or.inr rfl)
  have bb : M.MemberSubset B B₀ := fun x hx => (hB₀ x).mpr (Or.inl hx)
  have bx : M.MemberSubset B₀ X := fun x hx => ((hB₀ x).mp hx).elim (subB x) (fun h => h.symm ▸ weak.point)
  obtain ⟨_,o,p,abc,_,_⟩ := ep_alphabet_l Z (B := B) hw
  obtain ⟨A,W,F,V,β,f,alpha,words,terms,edges,ob,fn,down⟩ :=
    bl_rank_l zC hw card above oa en inc bx subH weak abc.distinct
  let JP := kp_pair_l kp
  have repr (s : Bp_term_m JP ω B α T) :
      ∃ a l w, M.mem a F ∧ KPair_d M a l w ∧ Bl_code_d Z o p l w s :=
    bl_code_l Z hw oa weak alpha b₀ bb words terms s
  let a s := Classical.choose (repr s)
  have inside s := (Classical.choose_spec (repr s)).elim fun _ h => h.elim fun _ h => h.1
  let r s : {x // M.mem x β} := ⟨Classical.choose (fn.2.1 (a s) (inside s)),
    (Classical.choose_spec (fn.2.1 (a s) (inside s))).1⟩
  have value s : Rd_entry_d (a s) (r s).val f := (Classical.choose_spec (fn.2.1 (a s) (inside s))).2
  refine ⟨β,ob,r,fun s t h => ?_⟩
  obtain ⟨l,w,hs,as,cs⟩ := Classical.choose_spec (repr s)
  obtain ⟨k,v,ht,bt,ct⟩ := Classical.choose_spec (repr t)
  have edge := (edges (a s) (a t)).mpr ⟨hs,ht,
    bl_code_edge_l Z hw card.1 oa source tr weak subB subH cap family bp ind abc.distinct as bt cs ct h⟩
  exact down _ _ _ _ edge (value s) (value t)

end YesMetaZFC.SetTheory.Internal
