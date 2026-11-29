import YesMetaZFC.Model.SetTheory.EM.Indiscernibles
import YesMetaZFC.Model.SetTheory.EM.ParameterReading

/-! # 实际不可分辨集的标准有限坐标真值 -/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}}

/-- 同一个内部公式码读取两条实际递增元组上的原语言真值。 -/
theorem Mc_indiscernible_d.standard_l (z : M.Models ZF)
    {ω κ c X R B u H : M.Domain}
    (hw : M.IsOmega ω) (ord : M.IsOrdinal κ) (src : Smdl_d (kp_pair_l (ZF.modelsKP z)) c X R)
    (kx : M.MemberSubset κ X) (bx : M.MemberSubset B X) (ux : M.mem u X)
    (hk : M.MemberSubset H κ) (ind : Mc_indiscernible_d (kp_pair_l (ZF.modelsKP z)) ω c X B u H)
    {n m d : Nat} (φ : Formula d (n+m+1)) (closed : φ.FreeClosed)
    (a a' : Fin n → M.Domain) (b : Fin m → M.Domain)
    (ha : ∀ i, M.mem (a i) H) (ha' : ∀ i, M.mem (a' i) H) (hb : ∀ i, M.mem (b i) B)
    (inc : ∀ i j, i < j → M.mem (a i) (a j)) (inc' : ∀ i j, i < j → M.mem (a' i) (a' j)) :
    let I := kp_pair_l (ZF.modelsKP z)
    let ax i := kx _ (hk _ (ha i))
    let ax' i := kx _ (hk _ (ha' i))
    let h i := bx _ (hb i)
    Definitional.Semantics.satisfies Semantics.interpretation (pr_env_l I (R := R) src.2.1 a b u ax h ux) φ ↔
    Definitional.Semantics.satisfies Semantics.interpretation (pr_env_l I (R := R) src.2.1 a' b u ax' h ux) φ := by
  let k := ZF.modelsKP z
  let I := kp_pair_l k
  obtain ⟨a₀,l,F,r,code,read⟩ := pr_source_compile_l I z hw src φ closed bx ux
  obtain ⟨N,s,hN,ss,_,si⟩ := wt_increasing_sequence_l I k hw ord a (fun i => hk _ (ha i)) inc
  obtain ⟨N',t,hN',st,_,ti⟩ := wt_increasing_sequence_l I k hw ord a' (fun i => hk _ (ha' i)) inc'
  have eq := num_unique_l z.1 hN' hN
  subst N'
  obtain ⟨P,hP⟩ := num_exists_l k m
  obtain ⟨p,hp⟩ := wt_seq_exists_l I k b
  have tr := ind a₀ l F r N P p s t code (num_mem_l z.1 hw hN) (num_mem_l z.1 hw hP)
    (fn0_of_function_l k (hp.function_l I k hP hb))
    (fn0_of_function_l k (ss.function_l I k hN ha))
    (fn0_of_function_l k (st.function_l I k hN ha')) si ti
  exact (read a b N p s hN ss hp (fun i => kx _ (hk _ (ha i))) hb).symm.trans
    (tr.trans (read a' b N p t hN st hp (fun i => kx _ (hk _ (ha' i))) hb))

end YesMetaZFC.SetTheory.Internal
