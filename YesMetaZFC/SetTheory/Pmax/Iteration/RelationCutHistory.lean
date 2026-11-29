import YesMetaZFC.SetTheory.Pmax.Iteration.RelationCutDiagram
import YesMetaZFC.SetTheory.Pmax.Iteration.RelationGivenRestriction

/-! # 同一原滤子表上的全长遗传根截面历史 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Ideal LargeCardinal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l CM
local notation "kp" => ZF.modelsKP Z
local notation "I" => kp_pair_l kp

/-- 给定大模型的实际迭代史及可作截面的根，构造保留所有原滤子的全长小史。
    所有临界点、理想和标记沿原大图移动，后继与极限均使用同一份限制图。 -/
theorem il_cut_history_l {ω α T Q G z c N R D S d m κ P J H : M.Domain}
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (diag : It_diagram_d I ω α T Q G)
    (linear : ∀ i j, M.mem j α → M.mem i j → Rd_entry_d i j T) (hz : ∀ x, ¬ M.mem x z)
    (root : Rd_entry_d z c Q) (base : Ssub_d I c d N R D S)
    (cut : ∀ x, M.mem x D ↔ Rd_entry_d x m R) (hm : M.mem m N)
    (kD : M.mem κ D) (pD : M.mem P D) (jD : M.mem J D)
    (kpD : (smdl_structure_l I (R := S) base.target.2.1).Models KP)
    (kpN : (smdl_structure_l I (R := R) base.source.2.1).Models KP)
    (budget : Il_budget_d (M := smdl_structure_l I (R := R) base.source.2.1)
      ⟨κ,base.subset κ kD⟩ ⟨m,hm⟩ ⟨P,base.subset P pD⟩)
    (ideal : Id_ideal_d (M := smdl_structure_l I (R := R) base.source.2.1)
      ⟨κ,base.subset κ kD⟩ ⟨J,base.subset J jD⟩)
    (thD : Sc_theory_d I ω D S) (thN : Sc_theory_d I ω N R)
    (uD : Sc_uniform_d I ω D S κ) (uN : Sc_uniform_d I ω N R κ)
    (steps : Il_input_successors_d Z ω α Q G z κ J H) (limits : Il_input_limits_d Z α Q G) :
    ∃ C K, Il_cut_rows_d I α Q G z m C ∧ It_diagram_d I ω α T C K ∧ Rd_entry_d z d C ∧
      Il_input_successors_d Z ω α C K z κ J H ∧ Il_input_limits_d Z α C K ∧
      ∀ i j f l a X V, It_map_d G i j f → It_map_d K i j l → Rd_entry_d i a C → Smdl_d I a X V →
        ∀ x y, Rd_entry_d x y l ↔ M.mem x X ∧ Rd_entry_d x y f := by
  have nonempty : ∃ x, Rd_entry_d x m R := ⟨κ,(cut κ).mp kD⟩
  have exD : Rf_ext_d I D S := fun x hx y hy eq => congrArg Subtype.val
    (kpD.1.eq_of_same_members ⟨x,hx⟩ ⟨y,hy⟩ (fun z => eq z.val z.property))
  have exN : Rf_ext_d I N R := fun x hx y hy eq => congrArg Subtype.val
    (kpN.1.eq_of_same_members ⟨x,hx⟩ ⟨y,hy⟩ (fun z => eq z.val z.property))
  obtain ⟨C,K,rows,small,lim,graph⟩ := il_cut_diagram_l CM wf hw diag linear hz root base.source exN hm budget.1 nonempty limits
  have zα := (diag.model_domain z).mpr ⟨c,root⟩
  have start : Rd_entry_d z d C := by
    obtain ⟨a,za⟩ := (rows.domain z).mp zα
    obtain ⟨f,zf⟩ := diag.map_l Z (diag.order.refl z zα)
    have f₀ := diag.elementary z z f c N R c N R zf root root base.source base.source
    obtain ⟨w,_,mw⟩ := f₀.1.1.2.2 m hm
    have mm : Rd_entry_d m m f := (diag.identity z f zf m w mw) ▸ mw
    obtain ⟨X,V,sub,cut'⟩ := rows.read z c N R f m a root base.source zf mm za
    exact (base.cut_unique_l Z sub cut cut').symm ▸ za
  refine ⟨C,K,rows,small,start,⟨steps.1,?_⟩,lim,graph⟩
  intro i k hi ik
  obtain ⟨u,iu,archive⟩ := steps.2 i k hi ik
  refine ⟨u,iu,?_⟩
  intro p ζ J' a X U b Y V l zp kζ jJ ka mX ib mY kl
  have hk := (small.model_domain k).mpr ⟨a,ka⟩
  obtain ⟨n,N',R',kn,pre⟩ := diag.model_l Z hk
  obtain ⟨e,B,W,ie,dst⟩ := diag.model_l Z hi
  obtain ⟨q,zq⟩ := diag.map_l Z (small.map_bound_l Z zp)
  obtain ⟨g,kg⟩ := diag.map_l Z (small.map_bound_l Z kl)
  have qN := diag.elementary z k q c N R n N' R' zq root kn base.source pre
  have pX := small.elementary z k p d D S a X U zp start ka base.target mX
  have lift x y := graph z k q p d D S zq zp start base.target x y
  have kq := (lift κ ζ).mp kζ |>.2
  have jq := (lift J J').mp jJ |>.2
  obtain ⟨m',m'N,mm⟩ := qN.1.1.2.2 m hm
  obtain ⟨P',_,pp⟩ := qN.1.1.2.2 P (base.subset P pD)
  obtain ⟨D',S',left,cx⟩ := rows.read k n N' R' q m' a kn pre zq mm ka
  obtain ⟨eD,eS⟩ := smdl_unique_l I mX left.target
  subst D' S'
  have exX := pX.extensional_l Z hw base.target mX exD
  have exN' := qN.extensional_l Z hw base.source pre exN
  have kpX := pX.native_models_l Z hw base.target mX kpD
  have kpN' := qN.native_models_l Z hw base.source pre kpN
  have θX := thD.map_l I Z hw base.target mX pX
  have θN := thN.map_l I Z hw base.source pre qN
  have uX := il_uniform_image_l Z hw base.target mX exD exX pX kζ uD
  have uN' := il_uniform_image_l Z hw base.source pre exN exN' qN kq uN
  have bd := il_native_budget_image_l Z hw base.source pre exN qN ⟨κ,base.subset κ kD⟩ ⟨m,hm⟩
    ⟨P,base.subset P pD⟩ kq mm pp budget
  have id' := il_native_ideal_image_l Z hw base.source pre qN kq jq ideal
  have pX' := (cx P').mpr bd.2.2.1
  have ζX := pX.1.1.output_mem_of_pairMember kζ
  have JX := pX.1.1.output_mem_of_pairMember jJ
  have gN := diag.elementary k i g n N' R' e B W kg kn ie pre dst
  obtain ⟨m₀,_,mg⟩ := gN.1.1.2.2 m' m'N
  obtain ⟨q₀,zq₀⟩ := il_root_map_l Z diag linear hz zα hi
  have at_end := diag.comp z k i q g q₀ zq kg zq₀ m m' m₀ mm mg
  obtain ⟨Y',V',right,cy⟩ := rows.read i e B W q₀ m₀ b ie dst zq₀ at_end ib
  have bigStep := archive q ζ J' n N' R' e B W g zq kq jq kn pre ie dst kg
  obtain ⟨F,b',W',l',made,point,out,read⟩ := il_given_restriction_l Z hw left cx m'N ζX pX' JX
    kpX kpN' bd id' θX θN uX uN' bigStep mg
  have eb := made.cut_unique_l Z right point cy
  subst b'
  obtain ⟨eF,eW⟩ := smdl_unique_l I made.target mY
  subst F W'
  have actual := small.elementary k i l a X U b Y V kl ka ib mX mY
  have same := actual.1.1.1.1.eq_of_pairMember_iff Z.1 (out.arrow_l Z).2.1.1.1.1 (fun x y =>
    (graph k i g l a X U kg kl ka mX x y).trans (read x y).symm)
  exact same.symm ▸ out

end YesMetaZFC.SetTheory.Pmax
