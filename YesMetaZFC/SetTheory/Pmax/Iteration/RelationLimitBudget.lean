import YesMetaZFC.SetTheory.Pmax.Iteration.RelationLimit
import YesMetaZFC.SetTheory.Pmax.Iteration.UniformTransport
import YesMetaZFC.Model.SetTheory.Embedding.Theory

/-! # 把后继所需的内部闭性运输到实际双行极限 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal Ideal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 从任何一行的初等腿把共同源幂集、真理想和全内部见证统一化送到极限。
    小极限经比较图换到大行的精确截面，两个临界参数的像因此是同一个实际值。 -/
theorem il_pair_limit_budget_l
    {ω B Q G Q' G' P P' F c X R d Y S e D V f i u v g
     c₀ X₀ R₀ d₀ Y₀ S₀ a m κ₀ κ J H : M.Domain}
    (hw : M.IsOmega ω) (cp : It_cone_d I ω B Q G c X R P) (cq : It_cone_d I ω B Q' G' d Y S P')
    (sub : Ssub_d I d e Y S D V) (cut : ∀ y, M.mem y D ↔ Rd_entry_d y m S) (iso : Smap_d I ω c e X D f)
    (vals : ∀ x y, Rd_entry_d x y f ↔ ∃ i, Il_limit_row_d P P' F i x y)
    (ic : Rd_entry_d i c₀ Q) (id : Rd_entry_d i d₀ Q')
    (x₀ : Smdl_d I c₀ X₀ R₀) (y₀ : Smdl_d I d₀ Y₀ S₀)
    (iu : Rd_entry_d i u P) (iv : Rd_entry_d i v P') (ig : Rd_entry_d i g F)
    (am : Rd_entry_d a m v) (same : Rd_entry_d κ₀ κ g)
    (k₀ : M.mem κ₀ X₀) (k : M.mem κ Y₀) (h : M.mem H Y₀) (j : M.mem J Y₀)
    (ja : Rd_entry_d J a S₀)
    (kpX : (smdl_structure_l I (R := R₀) x₀.2.1).Models KP)
    (kpY : (smdl_structure_l I (R := S₀) y₀.2.1).Models KP)
    (thX : Sc_theory_d I ω X₀ R₀) (thY : Sc_theory_d I ω Y₀ S₀)
    (unX : Sc_uniform_d I ω X₀ R₀ κ₀) (unY : Sc_uniform_d I ω Y₀ S₀ κ)
    (budget : Il_budget_d (M := smdl_structure_l I (R := S₀) y₀.2.1)
      ⟨κ,k⟩ ⟨a,(cq.elementary i v d₀ Y₀ S₀ iv id y₀).1.1.input_mem_of_pairMember am⟩ ⟨H,h⟩)
    (ideal : Id_ideal_d (M := smdl_structure_l I (R := S₀) y₀.2.1) ⟨κ,k⟩ ⟨J,j⟩) :
    ∃ l κ' H' J', Smap_d I ω c₀ e X₀ D l ∧ Rd_entry_d κ₀ κ' l ∧ Rd_entry_d κ κ' v ∧
      Rd_entry_d H H' v ∧ Rd_entry_d J J' v ∧
      Sc_theory_d I ω D V ∧ Sc_theory_d I ω Y S ∧ Sc_uniform_d I ω D V κ' ∧ Sc_uniform_d I ω Y S κ' ∧
      (smdl_structure_l I (R := V) sub.target.2.1).Models KP ∧
      (smdl_structure_l I (R := S) sub.source.2.1).Models KP ∧
      ∃ (k' : M.mem κ' D) (h' : M.mem H' D) (j' : M.mem J' D) (m' : M.mem m Y),
        Il_budget_d (M := smdl_structure_l I (R := S) sub.source.2.1)
          ⟨κ',sub.subset κ' k'⟩ ⟨m,m'⟩ ⟨H',sub.subset H' h'⟩ ∧
        Id_ideal_d (M := smdl_structure_l I (R := S) sub.source.2.1) ⟨κ',sub.subset κ' k'⟩ ⟨J',sub.subset J' j'⟩ := by
  have fu := cp.elementary i u c₀ X₀ R₀ iu ic x₀
  have fv := cq.elementary i v d₀ Y₀ S₀ iv id y₀
  obtain_dep ⟨l,fl,ls⟩ := smap_comp_l I Z fu iso
  obtain_dep ⟨a₀,_,ka⟩ := fu.1.1.2.2 κ₀ k₀
  obtain_dep ⟨κ',_,kk⟩ := fv.1.1.2.2 κ k
  obtain_dep ⟨H',_,hh⟩ := fv.1.1.2.2 H h
  obtain_dep ⟨J',_,jj⟩ := fv.1.1.2.2 J j
  have aκ := (vals a₀ κ').mpr ⟨i,u,v,g,κ₀,κ,iu,iv,ig,ka,same,kk⟩
  have kl := (ls κ₀ κ').mpr ⟨k₀,a₀,ka,aκ⟩
  have exX : Rf_ext_d I X₀ R₀ := fun a ha b hb same => congrArg Subtype.val
    (kpX.1.eq_of_same_members ⟨a,ha⟩ ⟨b,hb⟩ (fun x => same x.val x.property))
  have exY : Rf_ext_d I Y₀ S₀ := fun a ha b hb same => congrArg Subtype.val
    (kpY.1.eq_of_same_members ⟨a,ha⟩ ⟨b,hb⟩ (fun x => same x.val x.property))
  have clo := il_native_budget_image_l Z hw y₀ sub.source exY fv ⟨κ,k⟩
    ⟨a,fv.1.1.input_mem_of_pairMember am⟩ ⟨H,h⟩ kk am hh budget
  have js := il_native_ideal_image_l Z hw y₀ sub.source fv kk jj ideal
  have jD := (cut J').mpr ((fv.relation_l I Z hw y₀ sub.source jj am).mp ja)
  exact_pack ⟨l,κ',H',J',fl,kl,kk,hh,jj,thX.map_l I Z hw x₀ sub.target fl,thY.map_l I Z hw y₀ sub.source fv,
    il_uniform_image_l Z hw x₀ sub.target exX (fl.extensional_l Z hw x₀ sub.target exX) fl kl unX,
    il_uniform_image_l Z hw y₀ sub.source exY (fv.extensional_l Z hw y₀ sub.source exY) fv kk unY,
    fl.native_models_l Z hw x₀ sub.target kpX,fv.native_models_l Z hw y₀ sub.source kpY,
    fl.1.1.output_mem_of_pairMember kl,(cut H').mpr clo.2.2.1,jD,fv.1.1.output_mem_of_pairMember am,clo,js⟩

end YesMetaZFC.SetTheory.Pmax
