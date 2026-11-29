import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.WoodinLowImage
import YesMetaZFC.SetTheory.Pmax.Prep.WoodinSemiproperNiceSet

/-! # 首段原子力迫沿同一个 Woodin 嵌入运输 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Prep LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local notation "I" => kp_pair_l (ZF.modelsKP Z)

/-- 原力迫公式已经在源模型内成立时，沿同一 Woodin 嵌入运输其全部参数。 -/
theorem co_woodin_force_l {ω δ L X R A V N S B i δ' : M.Domain}
    (hw : M.IsOmega ω) (strong : Wd_closed_strength_d Z ω δ L X R A V N S B i δ')
    (nx : Nonempty {a // M.mem a X}) (ny : Nonempty {a // M.mem a N})
    {P T z p : (rt_model_l X nx).Domain} {Q U w q : (rt_model_l N ny).Domain}
    (eP : Rd_entry_d P.val Q.val i) (eT : Rd_entry_d T.val U.val i)
    (ez : Rd_entry_d z.val w.val i) (ep : Rd_entry_d p.val q.val i)
    {n} (φ : Formula 1 n) (closed : φ.FreeClosed)
    (ξ : Env (rt_model_l X nx) n) (η : Env (rt_model_l N ny) n)
    (entries : ∀ k, Rd_entry_d (ξ.bound k).val (η.bound k).val i) :
    Forces_d (rt_model_l X nx) P T z φ ξ p ↔ Forces_d (rt_model_l N ny) Q U w φ η q :=
  spred_source_l I Z hw strong.embedding nx ny (force_code_m φ) (force_code_closed_l φ closed)
    (fenv_l ξ P T z p) (fenv_l η Q U w q)
    (Fin.cases ep (Fin.cases ez (Fin.cases eT (Fin.cases eP entries))))

/-- 两边都按真实传递模型读取原子力迫。源内的两个实际名称及其隶属力迫随同一张嵌入图搬运。 -/
theorem co_woodin_mem_force_l {ω δ L X R A V N S B i δ' : M.Domain}
    (hw : M.IsOmega ω) (trans : M.TransitiveSet X)
    (strong : Wd_closed_strength_d Z ω δ L X R A V N S B i δ')
    (v w : Fin 5 → M.Domain) (edges : ∀ k, Rd_entry_d (v k) (w k) i)
    (ns : Name_d M (v 0) (v 3)) (nt : Name_d M (v 0) (v 4))
    (force : Mem_force_d M (v 0) (v 1) (v 0) (v 2) (v 3) (v 4)) :
    Name_d M (w 0) (w 3) ∧ Name_d M (w 0) (w 4) ∧
      Mem_force_d M (w 0) (w 1) (w 0) (w 2) (w 3) (w 4) := by
  obtain ⟨_,_,mx,mn,map,zx,zn⟩ := strong.models
  let x (k : Fin 5) : {a // M.mem a X} := ⟨v k,map.1.1.input_mem_of_pairMember (edges k)⟩
  let y (k : Fin 5) : {a // M.mem a N} := ⟨w k,map.1.1.output_mem_of_pairMember (edges k)⟩
  let hx : Nonempty {a // M.mem a X} := ⟨x 0⟩
  let hy : Nonempty {a // M.mem a N} := ⟨y 0⟩
  let ξ : Env (rt_model_l X hx) 5 := ⟨x,fun _ => x 0⟩
  let η : Env (rt_model_l N hy) 5 := ⟨y,fun _ => y 0⟩
  let ZX := ZFC.models_zf_l (zx.membership_l I Z hw mx hx)
  let ZN := ZFC.models_zf_l (zn.membership_l I Z hw mn hy)
  have names (k : Fin 5) (n : Name_d M (v 0) (v k)) : Name_d M (w 0) (w k) := by
    let φ : Formula 1 5 := name_m (.bound 0) (.bound k)
    have src : Formula.satisfies ξ φ :=
      (name_sat_l (rt_model_l X hx) ZX.1 ξ (.bound 0) (.bound k)).mpr
        ((rt_name_iff_l Z trans hx ZX (B := x 0) (t := x k)).mp n)
    have dst := (spred_source_l I Z hw strong.embedding hx hy φ
      (name_m_freeClosed _ _ rfl rfl) ξ η edges).mp src
    exact (rt_name_iff_l Z strong.transitive hy ZN (B := y 0) (t := y k)).mpr
      ((name_sat_l (rt_model_l N hy) ZN.1 η (.bound 0) (.bound k)).mp dst)
  have ns' := names 3 ns
  have nt' := names 4 nt
  let φ : Formula 1 5 := mem_force_m (.bound 0) (.bound 1) (.bound 0) (.bound 2) (.bound 3) (.bound 4)
  have src : Formula.satisfies ξ φ :=
    (mem_force_sat_l (rt_model_l X hx) ZX.1 ξ (.bound 0) (.bound 1) (.bound 0) (.bound 2)
      (.bound 3) (.bound 4)).mpr ((rt_mem_force_iff_l Z trans hx ZX ns nt).mp force)
  have dst := (spred_source_l I Z hw strong.embedding hx hy φ
    (mem_force_m_freeClosed _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl) ξ η edges).mp src
  exact ⟨ns',nt',(rt_mem_force_iff_l Z strong.transitive hy ZN ns' nt').mpr
    ((mem_force_sat_l (rt_model_l N hy) ZN.1 η (.bound 0) (.bound 1) (.bound 0) (.bound 2)
      (.bound 3) (.bound 4)).mp dst)⟩

end YesMetaZFC.SetTheory.Pmax
