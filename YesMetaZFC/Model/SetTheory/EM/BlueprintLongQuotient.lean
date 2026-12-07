import YesMetaZFC.Model.SetTheory.EM.BlueprintLongStandard

section _merged_0_BlueprintLongRank
/-! # 原蓝图成员原子沿实际全长秩图下降 -/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel LargeCardinal
universe u
variable {M : Structure.{u}} (z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP z)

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
  refine_pack ⟨l,w,k,v,as,bt,?_⟩
  intro f place sw tv x y ex ey
  obtain_dep ⟨⟨Q,ff⟩,inc⟩ := place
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
local_alias "Z" => ZFC.models_zf_l zC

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
  obtain_dep ⟨_,o,p,abc,_,_⟩ := ep_alphabet_l Z (B := B) hw
  obtain_dep ⟨A,W,F,V,β,f,alpha,words,terms,edges,ob,fn,down⟩ :=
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
  obtain_dep ⟨l,w,hs,as,cs⟩ := Classical.choose_spec (repr s)
  obtain_dep ⟨k,v,ht,bt,ct⟩ := Classical.choose_spec (repr t)
  have edge := (edges (a s) (a t)).mpr ⟨hs,ht,
    bl_code_edge_l Z hw card.1 oa source tr weak subB subH cap family bp ind abc.distinct as bt cs ct h⟩
  exact down _ _ _ _ edge (value s) (value t)

end YesMetaZFC.SetTheory.Internal
end _merged_0_BlueprintLongRank

section _merged_1_BlueprintLongQuotient
/-! # 任意序数长度的字面蓝图商 -/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel LargeCardinal
universe u
variable {M : Structure.{u}} (z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP z)

noncomputable def Bl_types_d (ω B α T : M.Domain) (P : M.Domain → Prop) : Prop :=
  ∃ R : Setoid (Bp_term_m I ω B α T),
    (∀ s t, R.r s t ↔ Bp_atom_on_d I ω B α T P false s t) ∧
    ∃ mem : Quotient R → Quotient R → Prop,
      ∀ s t, mem (Quotient.mk R s) (Quotient.mk R t) ↔ Bp_atom_on_d I ω B α T P true s t

noncomputable def Bl_wf_d (ω B α T : M.Domain) (P : M.Domain → Prop) : Prop :=
  ∃ R : Setoid (Bp_term_m I ω B α T),
    (∀ s t, R.r s t ↔ Bp_atom_on_d I ω B α T P false s t) ∧
    ∃ mem : Quotient R → Quotient R → Prop, _root_.WellFounded mem ∧
      ∀ s t, mem (Quotient.mk R s) (Quotient.mk R t) ↔ Bp_atom_on_d I ω B α T P true s t

theorem Bl_types_d.congr_l {ω B α T : M.Domain} {P Q : M.Domain → Prop}
    (h : Bl_types_d z ω B α T P) (eq : ∀ j, P j ↔ Q j) : Bl_types_d z ω B α T Q := by
  obtain_dep ⟨R,a,mem,b⟩ := h
  exact ⟨R,fun s t => (a s t).trans (bp_atom_on_congr_l I eq),mem,
    fun s t => (b s t).trans (bp_atom_on_congr_l I eq)⟩

theorem Bl_types_d.wf_l {ω B α T : M.Domain} {P : M.Domain → Prop}
    (h : Bl_types_d z ω B α T P)
    (wf : _root_.WellFounded (Bp_atom_on_d I ω B α T P true)) :
    Bl_wf_d z ω B α T P := by
  obtain_dep ⟨R,a,mem,b⟩ := h
  have onto : Function.Surjective (Quotient.mk R) := fun q =>
    Quotient.inductionOn q (fun s => ⟨s,rfl⟩)
  obtain_dep ⟨r,code⟩ := Classical.axiomOfChoice onto
  refine ⟨R,a,mem,Subrelation.wf ?_ (InvImage.wf r wf),b⟩
  intro s t h
  exact (b (r s) (r t)).mp (by rw [code,code]; exact h)

section Source
variable {ω κ α B c X R C S T D K H J Δ Cf Q S₀ P Tf A Ff : M.Domain}
  (hw : M.IsOmega ω) (ord : M.IsOrdinal κ) (oa : M.IsOrdinal α)
  (src : Smem_d (kp_pair_l (ZF.modelsKP z)) c X R) (tr : M.TransitiveSet X)
  (weak : Wsk_d (kp_pair_l (ZF.modelsKP z)) ω c X B C S T D K)
  (BX : M.MemberSubset B X) (HX : M.MemberSubset H X) (cap : M.MemberSubset H κ)
  (family : Mc_family_d (ZF.modelsKP z) ω κ c X B B Cf Q S₀ P Tf J A Ff)
  (bp : Bp_set_d (kp_pair_l (ZF.modelsKP z)) ω c X B B H J Δ)
  (ind : Mc_indiscernible_d (kp_pair_l (ZF.modelsKP z)) ω c X B B H)
local_alias "Γ" => Bp_term_m I ω B α T
local_alias "G" => ({x // M.mem x B} ⊕ {x // M.mem x α})

include hw ord oa src tr weak BX HX cap family bp ind in
private theorem bl_finite_l {e : M.Domain} (above : M.mem ω κ)
    (en : M.IsSetFunctionFromTo I e κ H) (inc : M.IsIncreasingOrdinalSequence I e κ)
    (L : List Γ) : ∃ f : Γ → M.Domain, ∀ s t, s ∈ L → t ∈ L → ∀ m,
      Bp_atom_d I ω B α T Δ m s t ↔ if m then M.PairMember I (f s) (f t) R else f s = f t := by
  classical
  let kp := ZF.modelsKP z
  let l := (L.map Wt_term_m.ord_support).flatten
  obtain_dep ⟨b,order,cover⟩ := wt_ordinal_sort_l z.1 oa l
  obtain_dep ⟨n,num⟩ := wt_collect_l (fun i : Fin b.length => num_exists_l kp i.val)
  have nk i := ord.transitive ω above (n i) (num_mem_l z.1 hw (num i))
  obtain_dep ⟨v,vv⟩ := wt_collect_l (fun i => en.2.2 (n i) (nk i))
  have lift i j (ij : i < j) : M.mem (v i) (v j) :=
    inc.2 _ (nk i) _ (nk j) (num_lt_l z.1 (num i) (num j) ij) _ _ (vv i).2 (vv j).2
  have unique {i j : Fin b.length} (eq : b.get i = b.get j) : i = j := by
    rcases Nat.lt_trichotomy i.val j.val with lt | eq' | gt
    · have h := (List.pairwise_iff_getElem.mp order) i.val j.val i.isLt j.isLt lt
      exact (KP.mem_irrefl_d kp _ (congrArg Subtype.val eq ▸ h)).elim
    · exact Fin.ext eq'
    · have h := (List.pairwise_iff_getElem.mp order) j.val i.val j.isLt i.isLt gt
      exact (KP.mem_irrefl_d kp _ (congrArg Subtype.val eq ▸ h)).elim
  let d (a : {x // M.mem x α}) := if h : a ∈ b then v (Classical.choose (List.get_of_mem h)) else B
  have di i : d (b.get i) = v i := by
    have hi := List.get_mem b i
    simp only [d,dite_eq_left hi]
    exact congrArg v (unique (Classical.choose_spec (List.get_of_mem hi)))
  have vb s (hs : s ∈ L) a (ha : a ∈ s.ord_support) : a ∈ b :=
    (cover a).mpr (List.mem_flatten.mpr ⟨s.ord_support,List.mem_map.mpr ⟨s,hs,rfl⟩,ha⟩)
  let q : G → M.Domain := Sum.elim Subtype.val d
  have qX g : M.mem (q g) X := by
    cases g with
    | inl x => exact BX _ x.property
    | inr x =>
      by_cases hx : x ∈ b
      · obtain ⟨i,rfl⟩ := List.get_of_mem hx
        change M.mem (d (b.get i)) X
        exact (di i).symm ▸ HX _ (vv i).1
      · simpa only [q,Sum.elim_inr,d,dite_eq_right hx] using weak.point
  have vals (s : Γ) := wt_eval_total_l I kp hw weak q qX (St_realize_m I s)
  let f s := Classical.choose (vals s)
  refine ⟨f,fun s t hs ht m => bl_assigned_l z hw ord oa src tr weak BX HX cap family bp ind m s t q (fun _ => rfl)
    ?_ ?_ (Classical.choose_spec (vals s)).2 (Classical.choose_spec (vals t)).2⟩
  · intro a ha
    obtain ⟨i,rfl⟩ := List.get_of_mem (ha.elim (vb s hs a) (vb t ht a))
    change M.mem (d (b.get i)) H
    exact (di i).symm ▸ (vv i).1
  · intro a b' sa sb ab
    obtain ⟨i,rfl⟩ := List.get_of_mem (sa.elim (vb s hs a) (vb t ht a))
    obtain ⟨j,rfl⟩ := List.get_of_mem (sb.elim (vb s hs b') (vb t ht b'))
    change M.mem (d (b.get i)) (d (b.get j))
    rw [di,di]
    rcases Nat.lt_trichotomy i.val j.val with lt | eq | gt
    · exact lift i j lt
    · have eq' : i = j := Fin.ext eq
      subst j
      exact (KP.mem_irrefl_d kp _ ab).elim
    · have h := (List.pairwise_iff_getElem.mp order) j.val i.val j.isLt i.isLt gt
      exact (KP.mem_irrefl_d kp _ ((oa.mem (b.get i).property).transitive _ h _ ab)).elim

include hw ord oa src tr weak BX HX cap family bp ind in
/-- 等号等价与成员商相容只需同时比较至多四项；每次使用同一实际递增赋值。 -/
theorem bl_types_l {e : M.Domain} (above : M.mem ω κ)
    (en : M.IsSetFunctionFromTo I e κ H) (inc : M.IsIncreasingOrdinalSequence I e κ) :
    Bl_types_d z ω B α T (fun j => M.mem j Δ) := by
  let cmp := bl_finite_l z hw ord oa src tr weak BX HX cap family bp ind above en inc
  have sim {a b c d : Γ} (ab : Bp_eq_d I ω B α T Δ a b) (cd : Bp_eq_d I ω B α T Δ c d) :
      Bp_mem_d I ω B α T Δ a c ↔ Bp_mem_d I ω B α T Δ b d := by
    obtain_dep ⟨f,h⟩ := cmp [a,b,c,d]
    have eq₁ : f a = f b := (h a b (by simp) (by simp) false).mp ab
    have eq₂ : f c = f d := (h c d (by simp) (by simp) false).mp cd
    have he : M.PairMember I (f a) (f c) R ↔ M.PairMember I (f b) (f d) R := by rw [eq₁,eq₂]
    exact (h a c (by simp) (by simp) true).trans (he.trans
      (h b d (by simp) (by simp) true).symm)
  let Q : Setoid Γ := ⟨Bp_eq_d I ω B α T Δ,by
    refine ⟨?_,?_,?_⟩
    · intro a
      obtain_dep ⟨_,h⟩ := cmp [a]
      exact (h a a (by simp) (by simp) false).mpr rfl
    · intro a b ab
      obtain_dep ⟨_,h⟩ := cmp [a,b]
      exact (h b a (by simp) (by simp) false).mpr ((h a b (by simp) (by simp) false).mp ab).symm
    · intro a b c ab bc
      obtain_dep ⟨_,h⟩ := cmp [a,b,c]
      exact (h a c (by simp) (by simp) false).mpr
        (((h a b (by simp) (by simp) false).mp ab).trans ((h b c (by simp) (by simp) false).mp bc))⟩
  let mem : Quotient Q → Quotient Q → Prop := Quotient.lift₂ (Bp_mem_d I ω B α T Δ)
    (fun _ _ _ _ h k => propext (sim h k))
  exact ⟨Q,fun _ _ => Iff.rfl,mem,fun _ _ => Iff.rfl⟩

end Source
end YesMetaZFC.SetTheory.Internal
end _merged_1_BlueprintLongQuotient
