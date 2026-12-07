import YesMetaZFC.Model.SetTheory.Embedding.ElementaryTrace
import YesMetaZFC.Model.Forcing.Truth.CheckGroundExistence
import YesMetaZFC.SetTheory.Ideal.WeakWellFounded

/-! # 沿原回嵌传递并求值同一份检查名力迫句 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Ideal Model.Forcing Model.Forcing.Internal
universe u
variable {M : Structure.{u}}

/-- 任意有限参数的检查名力迫证书沿实际回嵌反射，包括名称的存在量词。 -/
theorem co_checked_force_collapse_l (Z : M.Models ZF) {ω K H c d R S f : M.Domain} (hw : M.IsOmega ω)
    {I : kpair_convention_l.Interpretation M} (src : Smem_d I c K R) (dst : Smem_d I d H S)
    (map : Smap_d I ω c d K H f)
    (eL : Extensional (smdl_structure_l I (R := R) src.1.2.1))
    (eV : Extensional (smdl_structure_l I (R := S) dst.1.2.1))
    {B T z b : (smdl_structure_l I (R := R) src.1.2.1).Domain}
    {B' T' z' b' : (smdl_structure_l I (R := S) dst.1.2.1).Domain}
    (qb : M.PairMember I B.val B'.val f) (qt : M.PairMember I T.val T'.val f)
    (qz : M.PairMember I z.val z'.val f) (qp : M.PairMember I b.val b'.val f)
    {n} (φ : Formula 1 n) (closed : φ.FreeClosed)
    (v : Fin n → (smdl_structure_l I (R := R) src.1.2.1).Domain)
    (w : Fin n → (smdl_structure_l I (R := S) dst.1.2.1).Domain)
    (args : ∀ i, M.PairMember I (v i).val (w i).val f)
    (force : ∃ s, (∀ i, Check_d _ b' (w i) (s i)) ∧ Forces_d _ B' T' z' φ ⟨s,fun _ => B'⟩ b') :
    ∃ t, (∀ i, Check_d _ b (v i) (t i)) ∧ Forces_d _ B T z φ ⟨t,fun _ => B⟩ b := by
  let L := smdl_structure_l I (R := R) src.1.2.1
  let V := smdl_structure_l I (R := S) dst.1.2.1
  let a : Fin n → Term (4+n) := fun i => .bound (i.natAdd 4)
  let r : Fin 4 → Term (4+n) := fun i => .bound (i.castAdd n)
  let ρ : Env L (4+n) := ⟨Fin.addCases (Fin.cases B (Fin.cases T (Fin.cases z (fun _ => b)))) v,fun _ => B⟩
  let σ : Env V (4+n) := ⟨Fin.addCases (Fin.cases B' (Fin.cases T' (Fin.cases z' (fun _ => b')))) w,fun _ => B'⟩
  have entry (i : Fin (4+n)) : M.PairMember I (ρ.bound i).val (σ.bound i).val f := Fin.addCases
    (motive := fun i => M.PairMember I (ρ.bound i).val (σ.bound i).val f)
    (fun i : Fin 4 => by
      simp only [ρ,σ,Fin.addCases_left]
      exact Fin.cases qb (Fin.cases qt (Fin.cases qz (Fin.cases qp (fun i => Fin.elim0 i)))) i)
    (fun i : Fin n => by simpa only [ρ,σ,Fin.addCases_right] using args i) i
  let ψ := ck_force_at_m φ a (r 0) (r 1) (r 2) (r 3) (r 3)
  have ψc : ψ.FreeClosed := ck_force_at_closed_l _ _ _ _ _ _ _ closed (fun _ => rfl) rfl rfl rfl rfl rfl
  have sat : Formula.satisfies σ ψ := (ck_force_at_sat_l eV σ φ closed a (r 0) (r 1) (r 2) (r 3) (r 3)).mpr (by
    simp only [a,r,σ,Term.eval_bound,Fin.addCases_left,Fin.addCases_right]
    exact force)
  have read := (ck_force_at_sat_l eL ρ φ closed a (r 0) (r 1) (r 2) (r 3) (r 3)).mp
    ((smap_source_l I Z hw src.1 dst.1 map ψ ψc ρ σ entry).mpr sat)
  simp only [a,r,ρ,Term.eval_bound,Fin.addCases_left,Fin.addCases_right] at read
  exact read

/-- 旧参数沿同一个弱地面泛型求值，使用原外部良基名称语义。 -/
theorem co_checked_force_eval_l {L : Structure.{u}} (kp : L.Models KP) (sep : Sep_schema_d L)
 (wf : _root_.WellFounded L.mem)
    {Q T z p : L.Domain} (O : Cond_order_d L Q T z)
    {U : L.Domain → Prop} (g : Generic_d L Q T z U) (pg : U p)
    {n} (φ : Formula 1 n) (closed : φ.FreeClosed) (v : Fin n → L.Domain)
    (force : ∃ t : Fin n → L.Domain, (∀ i, Check_d L p (v i) (t i)) ∧ Forces_d L Q T z φ ⟨t,fun _ => Q⟩ p)
    (a : L.Domain) :
    let E := ext_structure_l (il_weak_names_l kp wf Q) U
    ∀ e : L.Domain → E.Domain, (∀ x, (e x).val = ground_map_l L wf x) →
      Formula.satisfies (⟨e ∘ v,fun _ => e a⟩ : Env E n) φ := by
  intro E e ev
  obtain_dep ⟨t,check,ft⟩ := force
  obtain_dep ⟨s,cs,ns,_⟩ := check_weak_l L kp sep (fun _ _ step x => wf.induction x step) (g.proper p pg).1 a
  let ρ : Env L n := ⟨t,fun _ => s⟩
  let η : Env E n := ⟨e ∘ v,fun _ => e a⟩
  have val : ∀ τ : Term n, Val_d L Q U (τ.eval ρ) (τ.eval η).val := by
    intro τ
    cases τ with
    | bound i => exact (ev (v i)).symm ▸ check_ground_val_l L kp sep wf (g.proper p pg).1 pg (check i)
    | free _ => exact (ev a).symm ▸ check_ground_val_l L kp sep wf (g.proper p pg).1 pg cs
  have forced := (forces_env_l kp.1 φ closed ⟨t,fun _ => Q⟩ ρ (fun _ => rfl) p).mp ft
  exact (val_formula_eval_l O kp sep g wf (ground_setlike_l L) ⟨s,ns⟩ φ closed ρ η val).2.mp ⟨p,pg,forced⟩

end YesMetaZFC.SetTheory.Pmax
