import YesMetaZFC.SetTheory.Pmax.Iteration.RelationCutHistory
import YesMetaZFC.SetTheory.Pmax.Iteration.RelationArchiveWindow
import YesMetaZFC.SetTheory.Pmax.Iteration.BadOrdinalWindow

/-! # 将大行的坏窗口保留在实际遗传根初段 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Ideal LargeCardinal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l CM
local notation "kp" => ZF.modelsKP Z
local notation "I" => kp_pair_l kp

/-- 若根截面包含坏窗口的原参数，则原大史在该行截断后给出同长度的小坏史。
    下降关系反射到同一个窗口，所有后继继续用原大泛型。 -/
theorem il_diagram_cut_bad_window_l {ω α T Q G z κ J H c B R d D S m P η i b C W p a β : M.Domain}
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (dc : Dc_d I ω)
    (diag : It_diagram_d I ω α T Q G) (zc : Rd_entry_d z c Q)
    (filters : Il_input_successors_d Z ω α Q G z κ J H) (cover : Il_input_limits_d Z α Q G)
    (linear : ∀ k j, M.mem j α → M.mem k j → Rd_entry_d k j T) (hz : ∀ x, ¬ M.mem x z)
    (base : Ssub_d I c d B R D S) (cut : ∀ x, M.mem x D ↔ Rd_entry_d x m R) (hm : M.mem m B)
    (kD : M.mem κ D) (pD : M.mem P D) (jD : M.mem J D) (ηD : M.mem η D)
    (kpD : (smdl_structure_l I (R := S) base.target.2.1).Models KP)
    (kpB : (smdl_structure_l I (R := R) base.source.2.1).Models KP)
    (budget : Il_budget_d (M := smdl_structure_l I (R := R) base.source.2.1)
      ⟨κ,base.subset κ kD⟩ ⟨m,hm⟩ ⟨P,base.subset P pD⟩)
    (ideal : Id_ideal_d (M := smdl_structure_l I (R := R) base.source.2.1) ⟨κ,base.subset κ kD⟩ ⟨J,base.subset J jD⟩)
    (thD : Sc_theory_d I ω D S) (thB : Sc_theory_d I ω B R)
    (uD : Sc_uniform_d I ω D S κ) (uB : Sc_uniform_d I ω B R κ)
    (endβ : M.SuccessorOf β i) (ib : Rd_entry_d i b Q) (dst : Smdl_d I b C W)
    (zp : It_map_d G z i p) (ηa : Rd_entry_d η a p)
    (bad : ¬ WellFounded (fun x y : {x // M.mem x C ∧ Rd_entry_d x a W} => Rd_entry_d x.val y.val W)) :
    Il_bad_window_d Z ω β z κ J i η d := by
  have hi := (diag.model_domain i).mpr ⟨b,ib⟩
  have βord := KP.successor_isOrdinal kp (diag.order.ordinal.mem hi) endβ
  have inside : M.MemberSubset β α := fun j hj => ((endβ j).mp hj).elim
    (diag.order.ordinal.transitive i hi j) (fun eq => (Z.1.eq_of_same_members j i eq).symm ▸ hi)
  have hzβ : M.mem z β := (diag.order.forward z i (diag.map_bound_l Z zp)).elim
    (fun eq => eq.symm ▸ endβ.predecessor_mem) (fun h => (endβ z).mpr (.inl h))
  obtain ⟨U,uo,us,ur⟩ := il_order_prefix_l Z diag.order βord inside
  obtain ⟨Q₀,G₀,pre,_,_,qs,gs⟩ := il_diagram_prefix_l Z diag inside uo us ur
  have lin k j hj hk := (ur k j).mpr ⟨linear k j (inside j hj) hk,hj⟩
  have zc' := (qs z c).mpr ⟨hzβ,zc⟩
  have ib' := (qs i b).mpr ⟨endβ.predecessor_mem,ib⟩
  have zp' := (gs z i p).mpr ⟨endβ.predecessor_mem,zp⟩
  have steps : Il_input_successors_d Z ω β Q₀ G₀ z κ J H := by
    refine ⟨filters.1,fun j k hj jk => ?_⟩
    obtain ⟨u,ju,h⟩ := filters.2 j k (inside j hj) jk
    exact ⟨u,ju,fun q ζ J' n X T e Y V f zq kζ jJ kn mx je my kf => h q ζ J' n X T e Y V f
      ((gs z k q).mp zq).2 kζ jJ ((qs k n).mp kn).2 mx ((qs j e).mp je).2 my ((gs k j f).mp kf).2⟩
  have limits : Il_input_limits_d Z β Q₀ G₀ := by
    intro j e Y V hj lj je my y hy
    obtain ⟨k,kj,f,x,kf,xy⟩ := cover j e Y V (inside j hj) lj ((qs j e).mp je).2 my y hy
    exact ⟨k,kj,f,x,(gs k j f).mpr ⟨hj,kf⟩,xy⟩
  obtain ⟨A,K,rows,small,first,ss,sc,graph⟩ := il_cut_history_l CM wf hw pre lin hz zc' base cut hm
    kD pD jD kpD kpB budget ideal thD thB uD uB steps limits
  obtain ⟨e,ie⟩ := (rows.domain i).mp endβ.predecessor_mem
  obtain ⟨l,zl⟩ := small.map_l Z (pre.map_bound_l Z zp')
  have mp := pre.elementary z i p c B R b C W zp' zc' ib' base.source dst
  obtain ⟨m',m'C,mm⟩ := mp.1.1.2.2 m hm
  obtain ⟨E,V,sub,subcut⟩ := rows.read i b C W p m' e ib' dst zp' mm ie
  have ηl := (graph z i p l d D S zp' zl first base.target η a).mpr ⟨ηD,ηa⟩
  have al : M.mem a E := (small.elementary z i l d D S e E V zl first ie base.target sub.target).1.1.output_mem_of_pairMember ηl
  have ex : Rf_ext_d I B R := fun x hx y hy h => congrArg Subtype.val
    (kpB.1.eq_of_same_members ⟨x,hx⟩ ⟨y,hy⟩ (fun z => h z.val z.property))
  obtain ⟨κ',_,kk⟩ := mp.1.1.2.2 κ (base.subset κ kD)
  obtain ⟨P',_,pp⟩ := mp.1.1.2.2 P (base.subset P pD)
  have trans := (il_native_budget_image_l Z hw base.source dst ex mp ⟨κ,base.subset κ kD⟩ ⟨m,hm⟩
    ⟨P,base.subset P pD⟩ kk mm pp budget).1
  have below (x : M.Domain) (hx : M.mem x C) (xa : Rd_entry_d x a W) : M.mem x E :=
    (subcut x).mpr (trans ⟨a,sub.subset a al⟩ ((subcut a).mp al) ⟨x,hx⟩ xa)
  have bad' : ¬ WellFounded (fun x y : {x // M.mem x E ∧ Rd_entry_d x a V} => Rd_entry_d x.val y.val V) := by
    intro good
    let f (x : {x // M.mem x C ∧ Rd_entry_d x a W}) : {x // M.mem x E ∧ Rd_entry_d x a V} := by
      have hx := below x.val x.property.1 x.property.2
      exact ⟨x.val,hx,(sub.relation x.val a).mpr ⟨hx,al,x.property.2⟩⟩
    apply bad
    exact Subrelation.wf (fun {x y} xy => (sub.relation x.val y.val).mpr
      ⟨(f x).property.1,(f y).property.1,xy⟩) (InvImage.wf f good)
  obtain ⟨s,ds⟩ := il_external_window_descent_l Z hw dc wf bad'
  exact ⟨U,A,K,H,e,E,V,l,a,s,small,lin,hzβ,hz,first,ss,sc,endβ,zl,ie,sub.target,ηl,ds⟩

end YesMetaZFC.SetTheory.Pmax
