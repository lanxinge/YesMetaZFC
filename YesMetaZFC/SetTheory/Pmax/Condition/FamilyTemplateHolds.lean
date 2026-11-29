import YesMetaZFC.SetTheory.Pmax.Condition.FamilyTemplateExists
import YesMetaZFC.SetTheory.Pmax.Parameter.TemplateSlot

/-! # 新实数上的参数谓词原子 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Relative Descriptive LargeCardinal Model.Forcing.Internal
universe u
variable {M E : Structure.{u}} (CM : M.Models ZFC) (ZE : E.Models ZF)
local notation "Z" => ZFC.models_zf_l CM
local notation "K" => ZF.modelsKP Z
local notation "I" => kp_pair_l K
local notation "J" => kp_pair_l (ZF.modelsKP ZE)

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
  obtain ⟨T',ht,_,vt⟩ := kq_normalized_tree_l CM d hw tW n
  obtain ⟨S',hs,_,vs⟩ := kq_normalized_tree_l CM d hw sW n
  obtain ⟨f,ff,slot⟩ := kq_slot_l Z d.n_pair i
  obtain ⟨g,map,eval⟩ := kq_letter_prefix_l Z d.real_words ff
  obtain ⟨P,hp,pp⟩ := tp_prefix_pull_l Z (P := d.P) map d.real_words d.words (d.tree d.Tpos d.pos)
  obtain ⟨N,hn,pn⟩ := tp_prefix_pull_l Z (P := d.P) map d.real_words d.words (d.tree d.Tneg d.neg)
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
    obtain ⟨_,b,ws,_,pack,_⟩ := repr v (fun j => (d.baire.2 _).mpr (fn0_function_l K (raw.real_l.2 j)))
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
    obtain ⟨v,raw⟩ := kq_raw_decode_l ZE k' fr n
    obtain ⟨a,na⟩ := num_exists_l KE n
    obtain ⟨s,ws⟩ := wt_seq_exists_l J KE v
    obtain ⟨b,_,pack,_⟩ := rs_pack_exists_l ZE ba (num_mem_l ZE.1 ba.1 na)
      (ws.function_l J KE na (fun j => (ba.2 _).mpr (fn0_function_l KE (raw.real_l.2 j))))
    rcases Classical.em (Tp_projection_d J (e ω) (e ω) (e d.Q) (e d.F) (e T) b) with h | h
    · exact .inl ((vt E ZE e ei ef ba v r raw).mpr ((kq_value_iff_l ZE ws pack).mp h))
    · exact .inr ((vs E ZE e ei ef ba v r raw).mpr ((kq_value_iff_l ZE ws pack).mp
        (Classical.byContradiction fun h' => h ((pe b pack.1.1).mpr h'))))
  have coverA r (fr : Fn0_d (e ω) (e ω) r) :
      Tp_projection_d J (e ω) (e ω) (e d.Q) (e d.F) (e P) r ∨
        Tp_projection_d J (e ω) (e ω) (e d.Q) (e d.F) (e N) r := by
    obtain ⟨v,raw⟩ := kq_raw_decode_l ZE k' fr n
    rcases Classical.em (E.mem (v i) A') with h | h
    · exact .inl ((read pp raw).mpr ((Apos (v i)).mp h))
    · exact .inr ((read pn raw).mpr (Classical.byContradiction fun h' => h ((Aneg (v i) (raw.real_l.2 i)).mpr h')))
  have agree := rq_projection_equal_image_l Z ZE e ei ef hw ba.1 (ZFC.dc_l I CM hw)
    d.pair d.pair d.pair d.pair d.words d.words d.words d.words ht hs hp hn
    (fun x fx => by
      obtain ⟨v,raw⟩ := kq_raw_decode_l Z d.n_pair fx n
      exact ground (fun j => (d.baire.2 _).mpr (fn0_function_l K (raw.real_l.2 j))) raw)
    (fun x fx => by obtain ⟨v,raw⟩ := kq_raw_decode_l Z d.n_pair fx n; exact compT raw)
    (fun x fx => by obtain ⟨v,raw⟩ := kq_raw_decode_l Z d.n_pair fx n; exact compA raw) coverT coverA
  intro v vC
  obtain ⟨r,raw⟩ := kq_raw_encode_l ZE k' v (fun j => fn0_of_function_l KE ((ba.2 _).mp (vC j)))
  exact (vt E ZE e ei ef ba v r raw).symm.trans
    ((agree r).trans ((read pp raw).trans (Apos (v i)).symm))

end YesMetaZFC.SetTheory.Pmax
