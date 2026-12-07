import YesMetaZFC.SetTheory.Pmax.Condition.FamilyTemplateExists
import YesMetaZFC.SetTheory.Pmax.Parameter.TemplateSlot
import YesMetaZFC.SetTheory.Pmax.Condition.FamilyTemplateBounded
import YesMetaZFC.SetTheory.Pmax.Condition.FamilyTemplateForall
import YesMetaZFC.SetTheory.Pmax.Condition.FamilyTemplateOld

section _merged_0_FamilyTemplateHolds
/-! # 新实数上的参数谓词原子 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Relative Descriptive LargeCardinal Model.Forcing.Internal
universe u
variable {M E : Structure.{u}} (CM : M.Models ZFC) (ZE : E.Models ZF)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
local_alias "J" => kp_pair_l (ZF.modelsKP ZE)

/-- 沿实际选槽图拉回原 A 树。交叉截面秩识别新实数上的原谓词模板。 -/
theorem co_family_template_holds_l (e : M.Domain → E.Domain) (ei : Function.Injective e)
    (ef : ∀ a x, E.mem x (e a) ↔ ∃ b, M.mem b a ∧ e b = x)
    {ω Ω Λ A T S : M.Domain} {C A' : E.Domain} {n : Nat} {i : Fin n}
    (d : Co_family_budget_d CM ω Ω Λ A) (hw : M.IsOmega ω) (ba : Baire_d J (e ω) C)
    (tW : M.mem T d.W) (sW : M.mem S d.W) (repr : Kq_template_d I ω A d.B d.Q d.F T (.holds i))
    (p : ∀ x, Fn0_d ω ω x → (Tp_projection_d I ω ω d.Q d.F T x ↔ ¬ Tp_projection_d I ω ω d.Q d.F S x))
    (pe : ∀ x, Fn0_d (e ω) (e ω) x →
      (Tp_projection_d J (e ω) (e ω) (e d.Q) (e d.F) (e T) x ↔
        ¬ Tp_projection_d J (e ω) (e ω) (e d.Q) (e d.F) (e S) x))
    (Apos : ∀ x, E.mem x A' ↔ Tp_projection_d J (e ω) (e ω) (e d.Q) (e d.F) (e d.Tpos) x)
    (Aneg : ∀ x, Fn0_d (e ω) (e ω) x →
      (E.mem x A' ↔ ¬ Tp_projection_d J (e ω) (e ω) (e d.Q) (e d.F) (e d.Tneg) x)) :
    ∀ v : Fin n → E.Domain, (∀ j, E.mem (v j) C) →
      (Kq_value_d J (e ω) (e d.Q) (e d.F) (e T) v ↔ E.mem (v i) A') := by
  let KE := ZF.modelsKP ZE
  obtain_dep ⟨T',ht,_,vt⟩ := kq_normalized_tree_l CM d hw tW n
  obtain_dep ⟨S',hs,_,vs⟩ := kq_normalized_tree_l CM d hw sW n
  obtain_dep ⟨f,ff,slot⟩ := kq_slot_l Z d.n_pair i
  obtain_dep ⟨g,map,eval⟩ := kq_letter_prefix_l Z d.real_words ff
  obtain_dep ⟨P,hp,pp⟩ := tp_prefix_pull_l Z (P := d.P) map d.real_words d.words (d.tree d.Tpos d.pos)
  obtain_dep ⟨N,hn,pn⟩ := tp_prefix_pull_l Z (P := d.P) map d.real_words d.words (d.tree d.Tneg d.neg)
  have full : ∀ a y, M.mem y (id a) ↔ ∃ b, M.mem b a ∧ id b = y :=
    fun a y => ⟨fun h => ⟨y,h,rfl⟩,fun ⟨_,h,e⟩ => e ▸ h⟩
  have idi : Function.Injective (id : M.Domain → M.Domain) := fun _ _ h => h
  have swap {p q : Prop} (h : p ↔ ¬ q) : q ↔ ¬ p :=
    ⟨fun q p => h.mp p q,fun no => Classical.byContradiction (fun nq => no (h.mpr nq))⟩
  have arith {v : Fin n → M.Domain} {r : M.Domain} (raw : Kq_raw_d I ω d.Jω v r) : Pf_eval_d g r (v i) :=
    eval M Z id idi full r (v i) (slot M Z id idi full v r raw)
  have ground {v : Fin n → M.Domain} (vB : ∀ j, M.mem (v j) d.B) {r : M.Domain} (raw : Kq_raw_d I ω d.Jω v r) :
      Tp_projection_d I ω ω d.Q d.F T' r ↔ Tp_projection_d I ω ω d.Q d.F P r :=
    (vt M Z id idi full d.baire v r raw).trans ((repr.value_l CM v vB).trans ((d.pos_eq (v i)).trans
      (pp.projection_l Z map hw d.real_words d.words d.pair raw.real_l.1 (raw.real_l.2 i) (arith raw)).symm))
  have compT {v : Fin n → M.Domain} {r : M.Domain} (raw : Kq_raw_d I ω d.Jω v r) :
      Tp_projection_d I ω ω d.Q d.F S' r ↔ ¬ Tp_projection_d I ω ω d.Q d.F T' r := by
    obtain_dep ⟨_,b,ws,_,pack,_⟩ := repr v (fun j => (d.baire.2 _).mpr (fn0_function_l K (raw.real_l.2 j)))
    have read₁ := (vt M Z id idi full d.baire v r raw).trans (kq_value_iff_l Z ws pack).symm
    have read₂ := (vs M Z id idi full d.baire v r raw).trans (kq_value_iff_l Z ws pack).symm
    exact read₂.trans ((swap (p b pack.1.1)).trans (not_congr read₁.symm))
  have compA {v : Fin n → M.Domain} {r : M.Domain} (raw : Kq_raw_d I ω d.Jω v r) :
      Tp_projection_d I ω ω d.Q d.F N r ↔ ¬ Tp_projection_d I ω ω d.Q d.F P r :=
    (pn.projection_l Z map hw d.real_words d.words d.pair raw.real_l.1 (raw.real_l.2 i) (arith raw)).trans
      ((swap (d.complement (v i) (raw.real_l.2 i))).trans
        (not_congr (pp.projection_l Z map hw d.real_words d.words d.pair
          raw.real_l.1 (raw.real_l.2 i) (arith raw)).symm))
  have k' := kq_digits_image_l Z ZE e ei ef d.n_pair
  have eval' {v : Fin n → E.Domain} {r : E.Domain} (raw : Kq_raw_d J (e ω) (e d.Jω) v r) :
      Pf_eval_d (e g) r (v i) :=
    eval E ZE e ei ef r (v i) (slot E ZE e ei ef v r raw)
  have read {D U : M.Domain} (pull : Tp_prefix_pull_d ω d.P d.Q d.F g D U)
      {v : Fin n → E.Domain} {r : E.Domain} (raw : Kq_raw_d J (e ω) (e d.Jω) v r) :
      Tp_projection_d J (e ω) (e ω) (e d.Q) (e d.F) (e U) r ↔
        Tp_projection_d J (e ω) (e ω) (e d.Q) (e d.F) (e D) (v i) :=
    (pull.image_l Z ZE e ei ef hw ba.1 map d.words).projection_l ZE
      (pf_map_image_l Z ZE e ei ef map) ba.1 (image_fseq_l Z ZE e ei ef hw ba.1 d.real_words)
      (image_fseq_l Z ZE e ei ef hw ba.1 d.words)
      (image_product_l (hEN := ZE.1) (hPN := KP.exists_pair KE) e ei ef d.pair)
      raw.real_l.1 (raw.real_l.2 i) (eval' raw)
  have coverT r (fr : Fn0_d (e ω) (e ω) r) :
      Tp_projection_d J (e ω) (e ω) (e d.Q) (e d.F) (e T') r ∨
        Tp_projection_d J (e ω) (e ω) (e d.Q) (e d.F) (e S') r := by
    obtain_dep ⟨v,raw⟩ := kq_raw_decode_l ZE k' fr n
    obtain_dep ⟨a,na⟩ := num_exists_l KE n
    obtain_dep ⟨s,ws⟩ := wt_seq_exists_l J KE v
    obtain_dep ⟨b,_,pack,_⟩ := rs_pack_exists_l ZE ba (num_mem_l ZE.1 ba.1 na)
      (ws.function_l J KE na (fun j => (ba.2 _).mpr (fn0_function_l KE (raw.real_l.2 j))))
    rcases Classical.em (Tp_projection_d J (e ω) (e ω) (e d.Q) (e d.F) (e T) b) with h | h
    · exact .inl ((vt E ZE e ei ef ba v r raw).mpr ((kq_value_iff_l ZE ws pack).mp h))
    · exact .inr ((vs E ZE e ei ef ba v r raw).mpr ((kq_value_iff_l ZE ws pack).mp
        (Classical.byContradiction fun h' => h ((pe b pack.1.1).mpr h'))))
  have coverA r (fr : Fn0_d (e ω) (e ω) r) :
      Tp_projection_d J (e ω) (e ω) (e d.Q) (e d.F) (e P) r ∨
        Tp_projection_d J (e ω) (e ω) (e d.Q) (e d.F) (e N) r := by
    obtain_dep ⟨v,raw⟩ := kq_raw_decode_l ZE k' fr n
    rcases Classical.em (E.mem (v i) A') with h | h
    · exact .inl ((read pp raw).mpr ((Apos (v i)).mp h))
    · exact .inr ((read pn raw).mpr (Classical.byContradiction fun h' => h ((Aneg (v i) (raw.real_l.2 i)).mpr h')))
  have agree := rq_projection_equal_image_l Z ZE e ei ef hw ba.1 (ZFC.dc_l I CM hw)
    d.pair d.pair d.pair d.pair d.words d.words d.words d.words ht hs hp hn
    (fun x fx => by
      obtain_dep ⟨v,raw⟩ := kq_raw_decode_l Z d.n_pair fx n
      exact ground (fun j => (d.baire.2 _).mpr (fn0_function_l K (raw.real_l.2 j))) raw)
    (fun x fx => by obtain_dep ⟨v,raw⟩ := kq_raw_decode_l Z d.n_pair fx n; exact compT raw)
    (fun x fx => by obtain_dep ⟨v,raw⟩ := kq_raw_decode_l Z d.n_pair fx n; exact compA raw) coverT coverA
  intro v vC
  obtain_dep ⟨r,raw⟩ := kq_raw_encode_l ZE k' v (fun j => fn0_of_function_l KE ((ba.2 _).mp (vC j)))
  exact (vt E ZE e ei ef ba v r raw).symm.trans
    ((agree r).trans ((read pp raw).trans (Apos (v i)).symm))

end YesMetaZFC.SetTheory.Pmax
end _merged_0_FamilyTemplateHolds

section _merged_1_FamilyTemplateImage
/-! # 实际小泛型扩张中的整族模板语义 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Relative Descriptive LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- 同一个小泛型扩张同时交付原参数集合、检验集及全部实参数模板的真值。
    每个模板在两侧使用同一对树，且仍由原可数池的同一提升解释。 -/
theorem co_family_template_image_l {ω Ω Λ A W τ : M.Domain}
    (d : Co_family_budget_d CM ω Ω Λ A) (hw : M.IsOmega ω) (oβ : M.IsOrdinal d.β)
    (pow : M.IsPowerSetOf W ω) (size : M.CardinalLessOrEqual I W τ) (τβ : M.mem τ d.β)
    {B R Y W' μ b : M.Domain} (O : Cond_order_d M B R B) {G : M.Domain → Prop} (gen : Generic_d M B R B G)
    (e : M.Domain → (extension_l M Z B R B G).Domain) (gb : G b) (ei : Function.Injective e)
    (ef : ∀ a x, (extension_l M Z B R B G).mem x (e a) ↔ ∃ c, M.mem c a ∧ e c = x)
    (ec : ∀ a t, Check_d M b a t → Qval_d M B R B G t (e a))
    (μβ : M.mem μ d.β) (vp : M.IsCartesianProduct I Y ω B) (wp : M.IsPowerSetOf W' Y)
    (wsize : M.CardinalLessOrEqual I W' μ) :
    let E := extension_l M Z B R B G
    let ZE := preserves_zf_l O Z gen
    let J := kp_pair_l (ZF.modelsKP ZE)
    ∃ C A' E' U', Baire_d J (e ω) C ∧ E.MemberSubset A' C ∧ E.MemberSubset E' C ∧
      Rq_complete_pool_d (e ω) (e d.P) (e d.β) U' ∧ E.CardinalLessOrEqual J U' (e ω) ∧
      (∀ T, E.mem T (e d.W) → Tree_d (e d.F) T ∧ ∀ x,
        Tp_projection_d J (e ω) (e ω) (e d.Q) (e d.F) T x →
          Td_measured_projection_d (e ω) (e d.P) (e d.Q) T U' x) ∧
      (∀ x, (E.mem x A' ↔ Tp_projection_d J (e ω) (e ω) (e d.Q) (e d.F) (e d.Tpos) x) ∧
        (E.mem x E' ↔ Tp_projection_d J (e ω) (e ω) (e d.Q) (e d.F) (e d.Te) x)) ∧
      (∀ x, Fn0_d (e ω) (e ω) x → (E.mem x A' ↔ ¬ Tp_projection_d J (e ω) (e ω) (e d.Q) (e d.F) (e d.Tneg) x)) ∧
      (∀ x, E.mem (e x) A' ↔ M.mem x A) ∧ (∀ x, E.mem (e x) E' ↔ M.mem x d.E) ∧
      ∀ n (φ : Rt_form_m n), ∃ T S, M.mem T d.W ∧ M.mem S d.W ∧ Kq_template_d I ω A d.B d.Q d.F T φ ∧
        Kq_template_d J (e ω) A' C (e d.Q) (e d.F) (e T) φ ∧
        ∀ x, Fn0_d (e ω) (e ω) x → (Tp_projection_d J (e ω) (e ω) (e d.Q) (e d.F) (e T) x ↔
          ¬ Tp_projection_d J (e ω) (e ω) (e d.Q) (e d.F) (e S) x) := by
  let E := extension_l M Z B R B G
  let ZE := preserves_zf_l O Z gen
  let KE := ZF.modelsKP ZE
  let J := kp_pair_l KE
  obtain_dep ⟨C,A',E',U',ba,aC,eC,pool,count,trees,base,aneg,old,oldE,lift⟩ :=
    co_family_projection_image_l CM d hw oβ pow size τβ O gen e gb ei ef ec μβ vp wp wsize
  let grd {n : Nat} (φ : Rt_form_m n) (T : M.Domain) := Kq_template_d I ω A d.B d.Q d.F T φ
  let opp (T S : M.Domain) := ∀ x, Fn0_d ω ω x →
    (Tp_projection_d I ω ω d.Q d.F T x ↔ ¬ Tp_projection_d I ω ω d.Q d.F S x)
  let value {n : Nat} (T : M.Domain) (v : Fin n → E.Domain) := Kq_value_d J (e ω) (e d.Q) (e d.F) (e T) v
  have gc {n} {T S : M.Domain} (c : opp T S) (v : Fin n → M.Domain) (vB : ∀ i, M.mem (v i) d.B) :=
    kq_value_complement_l Z d.baire v vB c
  have xc {n} {T S : M.Domain} (tW : M.mem T d.W) (sW : M.mem S d.W) (c : opp T S)
      (v : Fin n → E.Domain) (vC : ∀ i, E.mem (v i) C) :=
    kq_value_complement_l ZE ba v vC (lift T S tW sW c)
  have correct {n : Nat} (φ : Rt_form_m n) :
      ∀ T S, M.mem T d.W → M.mem S d.W → grd φ T → opp T S →
        ∀ v : Fin n → E.Domain, (∀ i, E.mem (v i) C) → (value T v ↔ Rt_truth_d A' C φ v) := by
    induction φ with
    | falsum =>
      intro T S t s r c v hv
      exact iff_of_false (co_family_template_false_l CM ZE e ei ef d hw ba t r v hv) id
    | @equal n i j =>
      intro T S t s r c v hv
      let f : Formula 1 n := Formula.extensionalEq (.bound i) (.bound j)
      have fclosed : f.FreeClosed := Fin.cases rfl (Fin.cases rfl (fun k => Fin.elim0 k))
      have fdelta : f.IsDelta0 := .atom ..
      have ground w : Rt_truth_d A d.B (.equal i j) w ↔ Formula.satisfies ⟨w,fun _ => A⟩ f :=
        (Formula.satisfies_extensionalEq_iff_eq Z.1 (⟨w,fun _ => A⟩ : Env M n) (.bound i) (.bound j)).symm
      exact (co_family_template_delta_l CM ZE e ei ef d hw ba t s r c (lift T S t s c) f fclosed fdelta
        ground A' v hv).trans
        (Formula.satisfies_extensionalEq_iff_eq ZE.1 (⟨v,fun _ => A'⟩ : Env E n) (.bound i) (.bound j))
    | member i j =>
      intro T S t s r c v hv
      exact co_family_template_member_l CM ZE e ei ef d hw ba t r v hv
    | holds i =>
      intro T S t s r c v hv
      exact co_family_template_holds_l CM ZE e ei ef d hw ba t s r c (lift T S t s c)
        (fun x => (base x).1) aneg v hv
    | bounded f fc fd =>
      intro T S t s r c v hv
      exact co_family_template_delta_l CM ZE e ei ef d hw ba t s r c (lift T S t s c) f fc fd
        (fun _ => Iff.rfl) A' v hv
    | @neg n φ ih =>
      intro T S t s r c v hv
      obtain_dep ⟨U,V,u,w,h,r'⟩ := d.templates n φ
      refine (co_family_template_neg_l CM ZE e ei ef d hw ba t s u w (gc c) (gc h) (xc t s c) (xc u w h)
        (fun v h => (r.value_l CM v h).trans (not_congr (r'.value_l CM v h).symm)) v hv).trans ?_
      exact not_congr (ih U V u w r' h v hv)
    | @conj n φ ψ ih jh =>
      intro T S t s r c v hv
      obtain_dep ⟨T₁,S₁,t₁,s₁,c₁,r₁⟩ := d.templates n φ
      obtain_dep ⟨T₂,S₂,t₂,s₂,c₂,r₂⟩ := d.templates n ψ
      let ts : Fin 3 → M.Domain := fun i => [T,T₁,T₂].get i
      let ss : Fin 3 → M.Domain := fun i => [S,S₁,S₂].get i
      have th : ∀ i, M.mem (ts i) d.W := Fin.cases t (Fin.cases t₁ (Fin.cases t₂ (fun i => Fin.elim0 i)))
      have sh : ∀ i, M.mem (ss i) d.W := Fin.cases s (Fin.cases s₁ (Fin.cases s₂ (fun i => Fin.elim0 i)))
      have cs : ∀ i, opp (ts i) (ss i) := Fin.cases c (Fin.cases c₁ (Fin.cases c₂ (fun i => Fin.elim0 i)))
      have law := co_family_template_conj_l CM ZE e ei ef d hw ba (T := ts) (S := ss) th sh
        (fun i => gc (cs i)) (fun i => xc (th i) (sh i) (cs i))
        (fun w hw => (r.value_l CM w hw).trans (and_congr (r₁.value_l CM w hw).symm (r₂.value_l CM w hw).symm))
      exact (law v hv).trans (and_congr (ih T₁ S₁ t₁ s₁ r₁ c₁ v hv) (jh T₂ S₂ t₂ s₂ r₂ c₂ v hv))
    | @existsR n φ ih =>
      intro T S t s r c v hv
      obtain_dep ⟨U,V,u,w,h,r'⟩ := d.templates (n+1) φ
      refine (co_family_template_exists_l CM d hw oβ t u r r' pow size τβ O gen e gb ei ef ec μβ vp wp wsize
        ba v hv).trans (exists_congr fun y => and_congr_right fun yC => ?_)
      let v' : Fin (n+1) → E.Domain := Fin.cases y v
      have hv' : ∀ i, E.mem (v' i) C := Fin.cases yC hv
      exact ih U V u w r' h v' hv'
    | @forallR n φ ih =>
      intro T S t s r c v hv
      obtain_dep ⟨U,V,u,w,h,r'⟩ := d.templates (n+1) φ
      refine (co_family_template_forall_l CM d hw oβ t s u w r r' c h pow size τβ O gen e gb ei ef ec μβ vp wp wsize
        ba v hv).trans (forall_congr' fun y => imp_congr_right fun yC => ?_)
      let v' : Fin (n+1) → E.Domain := Fin.cases y v
      have hv' : ∀ i, E.mem (v' i) C := Fin.cases yC hv
      exact ih U V u w r' h v' hv'
  exact_pack ⟨C,A',E',U',ba,aC,eC,pool,count,trees,base,aneg,old,oldE,fun n φ => by
    obtain_dep ⟨T,S,tW,sW,com,r⟩ := d.templates n φ
    refine_pack ⟨T,S,tW,sW,r,?_,lift T S tW sW com⟩
    intro v hv
    obtain_dep ⟨a,na⟩ := num_exists_l KE n
    obtain_dep ⟨s,ws⟩ := wt_seq_exists_l J KE v
    obtain_dep ⟨b,bC,pack,_⟩ := rs_pack_exists_l ZE ba (num_mem_l ZE.1 ba.1 na) (ws.function_l J KE na hv)
    exact ⟨s,b,ws,bC,pack,(kq_value_iff_l ZE ws pack).trans (correct φ T S tW sW r com v hv)⟩⟩

end YesMetaZFC.SetTheory.Pmax
end _merged_1_FamilyTemplateImage
