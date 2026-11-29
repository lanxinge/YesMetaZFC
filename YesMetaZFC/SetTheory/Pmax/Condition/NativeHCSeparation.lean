import YesMetaZFC.SetTheory.Pmax.Parameter.HCProgramTruth
import YesMetaZFC.Model.SetTheory.Source.SeparationCode

/-! # 原全分离公理在遗传可数层中的有限检验 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Model.Forcing.Internal
universe u
variable {M : Structure.{u}}

variable (K : M.Models KP) in
/-- 参数赋值是实际函数，分离见证仍必须是原模型的成员。 -/
set_predicate Co_sep_hc_d / co_sep_hc_m (ω X R J L) in M using K, K.1 :=
  ⟪∀ b n F r i f D, Fb_program_d(ω,b,n,L,F) → r ∈ n → i ∈ ω → Fn0_d(ω,X,f) → D ∈ X →
    ∃ A ∈ X, ∀ x ∈ X, rd_entry0_sat_l(x,A,R) ↔
      rd_entry0_sat_l(x,D,R) ∧ Kh_unary_d(ω,X,R,J,L,n,F,r,i,f,x)⟫

variable (CM : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l CM
local notation "K" => ZF.modelsKP Z
local notation "I" => kp_pair_l K

/-- 同一有限检验等价于原全分离代码。所有可用内部程序、任意参数列和全部分离输入均被检验。 -/
theorem co_sep_hc_iff_l {ω χ U c Q P : M.Domain} (hw : M.IsOmega ω)
    (reg : M.IsRegularCardinal I χ) (wχ : M.mem ω χ) (layer : H_d I χ U)
    (src : Smem_d I c U Q) (K₀ : (smdl_structure_l I (R := Q) src.1.2.1).Models KP)
    (w X R J L : (smdl_structure_l I (R := Q) src.1.2.1).Domain)
    (we : w.val = ω) (words : Fseq_space_d I ω X.val J.val)
    (pair : M.IsCartesianProduct I P ω ω) (letters : M.IsCartesianProduct I L.val ω P) :
    Co_sep_hc_d K₀ w X R J L ↔ Sc_separation_d I ω X.val R.val := by
  let N := smdl_structure_l I (R := Q) src.1.2.1
  have tr := ZF.h_transitive_l I Z layer
  have mem (a b : N.Domain) := smem_member_l I src.1 src.2 a b
  have entry (a b c : N.Domain) := image_entry_iff_l (Subtype.val : N.Domain → M.Domain)
    (fun _ _ e => Subtype.ext e) (smem_full_l I src tr) (KP.exists_pair K₀) Z.1 a b c
  have wU : M.mem ω U := we ▸ w.property
  have room n (nw : M.mem n ω) := tr ω wU n nw
  have fRoom {f} (fn : M.IsSetFunctionFromTo I f ω X.val) :=
    kq_function_hmem_l Z hw reg.isLimitOrdinal wχ layer wU X.property fn
  constructor
  · intro h E₀ F n r i f D space pg hr iw f₀ dX
    obtain ⟨b,bw,bound⟩ := sbound_exists_l I Z hw pg
    have nU := room n pg.1
    have nω := (hw.isOrdinal K).transitive n pg.1 r hr
    have ff := (space f).mp f₀
    have funF := sfm_letter_function_l K hw pg pair letters
    let n₁ : N.Domain := ⟨n,nU⟩
    let b₁ : N.Domain := ⟨b,room b bw⟩
    let F₁ : N.Domain := ⟨F,kq_function_hmem_l Z hw reg.isLimitOrdinal wχ layer nU L.property funF⟩
    let r₁ : N.Domain := ⟨r,room r nω⟩
    let i₁ : N.Domain := ⟨i,room i iw⟩
    let f₁ : N.Domain := ⟨f,fRoom ff⟩
    let D₁ : N.Domain := ⟨D,tr _ X.property D dX⟩
    have fn := fn0_of_function_l K funF
    have valid := (kh_program_guard_l CM src tr K₀ w b₁ n₁ L F₁).mpr (we.symm ▸ fb_program_of_l K pg bw bound fn)
    have ff₁ := (kh_function_iff_l CM src tr K₀ w X f₁).mpr (we.symm ▸ fn0_of_function_l K ff)
    obtain ⟨A,aX,check⟩ := h b₁ n₁ F₁ r₁ i₁ f₁ D₁ valid
      ((mem r₁ n₁).mpr hr) ((mem i₁ w).mpr (we.symm ▸ iw)) ff₁ ((mem D₁ X).mpr dX)
    refine ⟨A.val,(mem A X).mp aX,fun x xX => ?_⟩
    let x₁ : N.Domain := ⟨x,tr _ X.property x xX⟩
    have query := kh_unary_hc_l CM hw reg wχ layer src K₀ w X R J L n₁ F₁ r₁ i₁ f₁ x₁
      we words pg fn hr space f₀ iw xX
    exact (entry x₁ A R).symm.trans ((check x₁ ((mem x₁ X).mpr xX)).trans
      (and_congr (entry x₁ D₁ R) query))
  · intro h b n F r i f D valid hr hi ff dX
    have check := (kh_program_guard_l CM src tr K₀ w b n L F).mp valid
    have check' : Fb_program_d K ω b.val n.val L.val F.val := we ▸ check
    have pg := (check'.read_l Z hw).1
    have hr' := (mem r n).mp hr
    have hi' : M.mem i.val ω := we ▸ (mem i w).mp hi
    have fn : Fn0_d ω X.val f.val := we ▸ (kh_function_iff_l CM src tr K₀ w X f).mp ff
    obtain ⟨E₀,space⟩ := ZF.exists_functionSpace Z I ω X.val
    have f₀ := (space f.val).mpr (fn0_function_l K fn)
    obtain ⟨A,aX,read⟩ := h E₀ F.val n.val r.val i.val f.val D.val space pg hr' hi' f₀ ((mem D X).mp dX)
    let A₁ : N.Domain := ⟨A,tr _ X.property A aX⟩
    refine ⟨A₁,(mem A₁ X).mpr aX,fun x xX => ?_⟩
    have xX' := (mem x X).mp xX
    have query := kh_unary_hc_l CM hw reg wχ layer src K₀ w X R J L n F r i f x
      we words pg check'.2.2.1 hr' space f₀ hi' xX'
    exact (entry x A₁ R).trans ((read x.val xX').trans (and_congr (entry x D R).symm query.symm))

end YesMetaZFC.SetTheory.Pmax
