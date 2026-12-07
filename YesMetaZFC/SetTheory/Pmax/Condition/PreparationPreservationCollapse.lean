import YesMetaZFC.SetTheory.Pmax.Condition.PreparationPreservationForce
import YesMetaZFC.SetTheory.Pmax.Condition.PreparationCheckedCollapse
import YesMetaZFC.SetTheory.Pmax.Condition.CollapseNS
import YesMetaZFC.SetTheory.Ideal.WeakNS

/-! # 同一个实际准备扩张中的旧序数与末理想 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Ideal Model.Forcing Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 扩张中重新计算的 NS 与原末理想具有完全相同的末模型迹。 -/
theorem co_prepared_trace_l {L : Structure.{u}} {E : Structure.{v}} (e : L.Domain → E.Domain) (ei : Function.Injective e)
    (ef : ∀ a x, E.mem x (e a) ↔ ∃ b, L.mem b a ∧ e b = x)
    {κ P J Y J₀ : L.Domain} {J' : E.Domain} (power : L.IsPowerSetOf P κ) (bound : L.MemberSubset J P)
    (trace : Co_ns_trace0_d (e J₀) (e Y) (e J)) (old : Co_old_ns_d (e κ) (e P) (e J))
    (ns : Ns_ideal_d (e κ) J') : Co_ns_trace0_d (e J₀) (e Y) J' := by
  have mem {x y} : E.mem (e x) (e y) ↔ L.mem x y := image_member_l e ei ef
  have sub a : E.MemberSubset (e a) (e κ) ↔ L.MemberSubset a κ := by
    refine ⟨fun h x hx => mem.mp (h (e x) (mem.mpr hx)),fun h y hy => ?_⟩
    obtain ⟨x,hx,rfl⟩ := (ef a y).mp hy
    exact mem.mpr (h x hx)
  have nonstat {A} (sub : E.MemberSubset A (e κ)) : E.mem A J' ↔ ¬ Oc_stationary_d (e κ) A :=
    ⟨fun a st => ((ns_pos_iff_stationary_l ns A).mpr st).2 a,
      fun n => Classical.byContradiction fun a => n ((ns_pos_iff_stationary_l ns A).mp ⟨sub,a⟩)⟩
  apply co_ns_trace0_iff_l.mpr
  intro A
  constructor
  · intro aj
    obtain ⟨a,ha,rfl⟩ := (ef J₀ A).mp aj
    obtain_dep ⟨ay,aj⟩ := (co_ns_trace0_iff_l.mp trace (e a)).mp (mem.mpr ha)
    have aP := bound a (mem.mp aj)
    exact ⟨ay,(nonstat ((sub a).mpr ((power a).mp aP))).mpr ((old (e a) (mem.mpr aP)).mp aj)⟩
  · rintro ⟨ay,aj⟩
    obtain ⟨a,_,rfl⟩ := (ef Y A).mp ay
    have aS := ((ns (e a)).mp aj).1
    have aP := (power a).mpr ((sub a).mp aS)
    exact (co_ns_trace0_iff_l.mp trace (e a)).mpr ⟨ay,
      (old (e a) (mem.mpr aP)).mpr ((nonstat aS).mp aj)⟩

/-- 原片段的保持句沿原壳回嵌反射，再在指定的实际滤子中解释四个旧参数。 -/
theorem co_preparation_cut_collapse_l {ω χ K H c d S R f : M.Domain} (hw : M.IsOmega ω)
    (reg : M.IsRegularCardinal I χ) (wχ : M.mem ω χ) (hH : H_d I χ H)
    (src : Smem_d I c K R) (dst : Smem_d I d H S) (map : Smap_d I ω c d K H f)
    {Q T z p : (smdl_structure_l I (R := R) src.1.2.1).Domain}
    {Q' T' z' p' : (smdl_structure_l I (R := S) dst.1.2.1).Domain}
    (v : Fin 4 → (smdl_structure_l I (R := R) src.1.2.1).Domain)
    (w : Fin 4 → (smdl_structure_l I (R := S) dst.1.2.1).Domain)
    (qw : Rd_entry_d Q.val Q'.val f) (tw : Rd_entry_d T.val T'.val f)
    (zw : Rd_entry_d z.val z'.val f) (pw : Rd_entry_d p.val p'.val f)
    (args : ∀ i, Rd_entry_d (v i).val (w i).val f) (ww : (w 1).val = ω)
    (hκ : M.IsHartogsNumber I (w 0).val ω) (power : M.IsPowerSetOf (w 2).val (w 0).val)
    (ns : Ns_ideal_d (w 0).val (w 3).val)
    (O' : Cond_order_d M Q'.val T'.val z'.val) (pr : Co_cut_order_d I ω Q'.val T'.val z'.val)
    (pQ : M.mem p'.val Q'.val) (pz : p'.val ≠ z'.val)
    (k : (smdl_structure_l I (R := R) src.1.2.1).Models KP)
    (sep : Sep_schema_d (smdl_structure_l I (R := R) src.1.2.1))
    (powerL : ∀ X, ∃ P, (smdl_structure_l I (R := R) src.1.2.1).IsPowerSetOf P X)
    (wf : _root_.WellFounded (smdl_structure_l I (R := R) src.1.2.1).mem)
    (O : Cond_order_d (smdl_structure_l I (R := R) src.1.2.1) Q T z)
    {U : (smdl_structure_l I (R := R) src.1.2.1).Domain → Prop}
    (g : Generic_d (smdl_structure_l I (R := R) src.1.2.1) Q T z U) (pg : U p) :
    let L := smdl_structure_l I (R := R) src.1.2.1
    let E := ext_structure_l (il_weak_names_l k wf Q) U
    (L.IsPowerSetOf (v 2) (v 0) ∧ L.MemberSubset (v 3) (v 2)) ∧
    ∀ e : L.Domain → E.Domain, Function.Injective e →
      (∀ a x, E.mem x (e a) ↔ ∃ b, L.mem b a ∧ e b = x) →
      (∀ a, (e a).val = ground_map_l L wf a) →
      E.IsOmega (e (v 1)) ∧
      ∃ pair : ∀ a b, ∃ x, Pair_d E x a b,
        E.IsHartogsNumber (kpair_interpretation_l E (ext_extensional_l (il_weak_names_l k wf Q) U) pair)
          (e (v 0)) (e (v 1)) ∧
        ∃ J, Ns_ideal_d (e (v 0)) J ∧ ∀ Y J₀, Co_ns_trace0_d (e J₀) (e Y) (e (v 3)) →
          Co_ns_trace0_d (e J₀) (e Y) J := by
  let L := smdl_structure_l I (R := R) src.1.2.1
  let V := smdl_structure_l I (R := S) dst.1.2.1
  let E := ext_structure_l (il_weak_names_l k wf Q) U
  have kV := mh_h_kp_l CM hw reg.isLimitOrdinal wχ hH dst
  have forced := co_preparation_cut_force_l CM reg hH dst (Q := Q') (R := T') (z := z') (b := p')
    w (ww.symm ▸ hw) (ww.symm ▸ hκ) (ww.symm ▸ wχ) power ns O' (ww.symm ▸ pr) pQ pz
  have read := co_checked_force_collapse_l Z hw src dst map k.1 kV.1 qw tw zw pw
    co_prepared_cut_m co_prepared_cut_closed_l v w args forced
  let a : Fin 4 → Term 8 := fun i => .bound (i.natAdd 4)
  let ρ : Env L 8 := ⟨fun i => Fin.addCases (motive := fun _ => L.Domain) (fun j : Fin 4 => [Q,T,z,p].get j) v i,fun _ => Q⟩
  let σ : Env V 8 := ⟨fun i => Fin.addCases (motive := fun _ => V.Domain) (fun j : Fin 4 => [Q',T',z',p'].get j) w i,fun _ => Q'⟩
  have entry (i : Fin 8) : Rd_entry_d (ρ.bound i).val (σ.bound i).val f := Fin.addCases
    (motive := fun i => Rd_entry_d (ρ.bound i).val (σ.bound i).val f)
    (fun i : Fin 4 => by
      simp only [ρ,σ,Fin.addCases_left]
      exact Fin.cases qw (Fin.cases tw (Fin.cases zw (Fin.cases pw (fun i => Fin.elim0 i)))) i)
    (fun i : Fin 4 => by simpa only [ρ,σ,Fin.addCases_right] using args i) i
  have pull (φ : Formula 1 8) (cl : φ.FreeClosed) : Formula.satisfies ρ φ ↔ Formula.satisfies σ φ :=
    smap_source_l I Z hw src.1 dst.1 map φ cl ρ σ entry
  have powers : L.IsPowerSetOf (v 2) (v 0) ∧ L.MemberSubset (v 3) (v 2) := by
    have full := smem_full_l I dst (ZF.h_transitive_l I Z hH)
    have mv (a b : V.Domain) := smem_member_l I dst.1 dst.2 a b
    have hP : V.IsPowerSetOf (w 2) (w 0) := by
      intro x
      refine (mv x (w 2)).trans ((power x.val).trans ⟨fun h y hy => (mv y (w 0)).mpr (h y.val ((mv y x).mp hy)),?_⟩)
      intro h y hy
      obtain ⟨b,hb,rfl⟩ := (full x y).mp hy
      exact (mv b (w 0)).mp (h b hb)
    have sub : V.MemberSubset (w 3) (w 2) := fun x hx => (mv x (w 2)).mpr
      ((power x.val).mpr (((ns x.val).mp ((mv x (w 3)).mp hx)).1))
    let ψ : Formula 1 8 := .conj (Formula.isPowerSet (a 2) (a 0)) (Formula.subset (a 3) (a 2))
    have ψc : ψ.FreeClosed := ⟨Formula.isPowerSet_freeClosed _ _ rfl rfl,(Formula.subset_freeClosed_iff ..).mpr ⟨rfl,rfl⟩⟩
    have reflect (W : Structure.{u}) (η : Env W 8) : Formula.satisfies η ψ ↔
        W.IsPowerSetOf ((a 2).eval η) ((a 0).eval η) ∧ W.MemberSubset ((a 3).eval η) ((a 2).eval η) :=
      (Formula.satisfies_conj_iff ..).trans (and_congr (Formula.satisfies_isPowerSet_iff η _ _)
        (Formula.satisfies_subset_iff η _ _))
    have sψ : Formula.satisfies σ ψ := (reflect V σ).mpr (by
      simpa only [a,σ,Term.eval_bound,Fin.addCases_right] using And.intro hP sub)
    simpa only [a,ρ,Term.eval_bound,Fin.addCases_right] using (reflect L ρ).mp ((pull ψ ψc).mpr sψ)
  refine ⟨powers,?_⟩
  intro e ei ef ev
  have empty : ∃ a, Name_d L Q a := by
    obtain_dep ⟨a,ha⟩ := KP.exists_empty k
    exact ⟨a,name_empty_l L (KP.exists_pair k) Q a ha⟩
  let η : Env E 4 := ⟨e ∘ v,fun _ => e (v 0)⟩
  have truth : Formula.satisfies η co_prepared_cut_m :=
    co_checked_force_eval_l k sep wf O g pg co_prepared_cut_m co_prepared_cut_closed_l v read (v 0) e ev
  obtain ⟨ωS,more⟩ := (Formula.satisfies_conj_iff ..).mp truth
  obtain ⟨κ,old⟩ := (Formula.satisfies_conj_iff ..).mp more
  have ext := ext_extensional_l (il_weak_names_l k wf Q) U
  have pair := val_pair_l k wf (ground_setlike_l L) empty g
  have height : E.IsHartogsNumber (kpair_interpretation_l E ext pair) (e (v 0)) (e (v 1)) :=
    (hartogs_sat_l (kpair_interpretation_l E ext pair) ext η (.bound 0) (.bound 1)).mp κ
  have trace : Co_old_ns_d (e (v 0)) (e (v 2)) (e (v 3)) := (co_old_ns_sat_l η (.bound 0) (.bound 2) (.bound 3)).mp old
  obtain_dep ⟨J,nJ⟩ := il_weak_ns_l k sep powerL wf (A := v 0) O g pg (e (v 0)) (ev (v 0))
  exact_pack ⟨(Formula.satisfies_isOmega_iff η (.bound 1)).mp ωS,pair,height,J,nJ,
    fun Y J₀ h => co_prepared_trace_l e ei ef powers.1 powers.2 h trace nJ⟩

end YesMetaZFC.SetTheory.Pmax
