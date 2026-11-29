import YesMetaZFC.SetTheory.Pmax.Closure.NameArchiveRead
import YesMetaZFC.SetTheory.Pmax.Closure.GenericAbsorption

/-! # 准备条件的末像族满足真实原偏序的资格与泛型吸收 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Descriptive Relative LargeCardinal Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {E : Structure.{v}} (CM : M.Models ZFC) (ZE : E.Models ZF)
local notation "Z" => ZFC.models_zf_l CM
local notation "K" => ZF.modelsKP Z
local notation "I" => kp_pair_l K
local notation "N" => InnerModel.Relative.lr_model_l Z
local notation "W" => InnerModel.Relative.lr_model_zf_l Z
local notation "L" => ZF.modelsKP W

/-- 对原 L(ℝ) 中准备条件的实际档案族，真实泛型历史的每个末像成员都来自同一个泛型。
    资格由与名称决定共同准备的原加强图读出。准备行和根条件共用载体及理想，参数可由下降链另行产生。 -/
theorem Co_prepared_q_d.absorb_name_family_l
    {w k z B R q T₀ : (N).Domain} {A H B₀ i f g X p a x : M.Domain} {v : Fin 29 → M.Domain}
    (Q : Co_prepared_q_d CM w.val k.val A z.val X p a x v)
    (P' : Co_pmax_condition_d Z w.val k.val z.val q.val)
    (sameD : P'.D = Q.D) (sameJ : P'.J.val = Q.J.val)
    (wf : WellFounded M.mem) (hw : M.IsOmega w.val) (hΩ : M.IsHartogsNumber I k.val w.val)
    (zw : M.mem z.val w.val) (iw : M.mem i w.val) (zero : ∀ t, ¬ (N).mem t z)
    (hH : H_d I k.val H) (baire : Baire_d I w.val B₀) (sub : M.MemberSubset A B₀)
    (index : Kc_index_d I w.val f g)
    (codes : ∀ p q, Rd_entry_d p q R.val ↔ ∃ b, M.mem b A ∧ Co_name_label_d H w.val z.val f g b p q i)
    (ord : Co_pmax_poset_d W w k z B R)
    (P : Co_pmax_condition_d W w k z q)
    (family : ∀ r, (N).mem r T₀ → (N).mem r B ∧
      Kh_counted_in_d P.D w r ∧ Cl_saved_archive_d P.D w z P.k.val P.a.val P.J.val r)
    (j : (N).Domain → E.Domain) (ji : Function.Injective j)
    (jf : ∀ a y, E.mem y (j a) ↔ ∃ b, (N).mem b a ∧ j b = y)
    (ow : E.IsOmega (j w)) {G : (N).Domain → Prop} (gen : Generic_d N B R B G)
    {A_G T Q_G F H_G u Y T₁ : E.Domain}
    (root : Co_generic_root_d W ZE j G A_G P T Q_G F H_G u Y)
    (edge : Rd_entry_d (j T₀) T₁ u) :
    ∀ x, E.mem x T₁ → ∃ r, j r = x ∧ G r := by
  let e : (N).Domain → M.Domain := Subtype.val
  have ei : Function.Injective e := fun _ _ h => Subtype.ext h
  have ef := lr_inclusion_full_l Z
  have mem {a b : (N).Domain} : M.mem (e a) (e b) ↔ (N).mem a b := image_member_l e ei ef
  have entry := image_entry_iff_l e ei ef (KP.exists_pair L) Z.1
  have nwf : WellFounded (N).mem := Subrelation.wf (fun h => mem.mpr h) (InvImage.wf e wf)
  obtain ⟨w',k',ew,ek,nw,_,HC⟩ := lr_hc_agreement_l Z hw hΩ
  have we : w' = w := Subtype.ext ew
  have ke : k' = k := Subtype.ext ek
  subst w' k'
  have cover y (hc : Hmem_d I (e k) y) : ∃ a, e a = y := ((HC y).mp hc).imp fun _ h => h.1
  have empty t (tz : M.mem t (e z)) : False := by
    obtain ⟨b,bz,_⟩ := (ef z t).mp tz
    exact zero b bz
  obtain ⟨pD,pc,_,pk,pJ,pa⟩ := co_condition_coords_image_l W CM e ei ef P P'
  have source r (hr : M.mem r (e T₀)) : Kh_counted_in_d Q.D w.val r ∧
      Rd_entry_d r r R.val := by
    obtain ⟨b,bT,rfl⟩ := (ef T₀ r).mp hr
    obtain ⟨bB,hb,_⟩ := family b bT
    exact ⟨pD.trans sameD ▸ (kh_counted_image_l W.1 Z.1 e ei ef).mp hb,(entry b b R).mp (ord.order.refl b bB)⟩
  refine Co_generic_root_d.absorb_family_l W ZE j ji jf nwf nw ow zero ord gen P root edge
    (fun r hr => (family r hr).2) ?_
  intro s U t atS r T₂ tt rT _
  obtain ⟨U'⟩ := (co_condition_absolute_l W e ei ef CM wf nw hw hΩ cover zero).mp ⟨U⟩
  have histCode := (cl_chain_archive_image_l K L e ei ef).mp atS
  rw [pc,pk,pJ,pa] at histCode
  have read := Q.archive_name_qualify_l CM P' U' sameD sameJ wf hw hΩ empty zw iw hH baire sub
    index codes source histCode ((entry ..).mp tt)
  have rr := (entry r r R).mpr (read (e r) (mem.mpr rT))
  exact (ord.carrier r).mp (ord.relation.2 r r rr).1

end YesMetaZFC.SetTheory.Pmax
