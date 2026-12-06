import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.NormalSupportStage

/-! # 同一有限支撑末商中的序数种子列 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local notation "I" => kp_pair_l (ZF.modelsKP Z)

set_predicate Nm_seed_at_d / nm_seed_at_m (ω ℓ G q f i x) in M using Z :=
  ⟪∃ t, Nm_term_d(ω,ℓ,G,t) ∧ Nm_point_term_d(i,t) ∧ Nm_stage_value_d(q,f,t,x)⟫

/-- 用唯一值替代把所有正规种子放在同一个末商中。每条读数与该坐标的原项投影相同。 -/
theorem nm_seed_table_l {ω κ ℓ U S G X D A Q E q C T f Y : M.Domain}
    (hw : M.IsOmega ω) (oκ : M.IsOrdinal κ) (wκ : M.mem ω κ) (ol : M.IsOrdinal ℓ)
    (space : Fseq_space_d I ω κ S) (funs : M.IsFunctionSpace I G S X) (κX : M.MemberSubset κ X)
    (diag : ∀ x y, Rd_entry_d x y D ↔ M.mem x X ∧ x = y) (top : M.mem κ U)
    (terms : ∀ t, M.mem t A ↔ Nm_term_d Z ω ℓ G t)
    (edge : ∀ t u, Rd_entry_d t u Q ↔ M.mem t A ∧ M.mem u A ∧ ∃ H, M.mem H U ∧ Nm_edge_d Z H t u)
    (eqv : ∀ t u, Rd_entry_d t u E ↔ M.mem t A ∧ M.mem u A ∧ Nm_cmp_d Z U D t u)
    (quot : Nm_quotient_d Z A Q E q C T) (fn : M.IsSetFunctionFromTo I f C Y)
    (rel : ∀ a b x y, Rd_entry_d a x f → Rd_entry_d b y f → (Rd_entry_d a b T ↔ M.mem x y)) :
    ∃ F, M.IsSetFunctionFromTo I F ℓ Y ∧
      (∀ i x, Rd_entry_d i x F ↔ M.mem i ℓ ∧ Nm_seed_at_d Z ω ℓ G q f i x) ∧
      ∀ i j x y, M.mem i j → Rd_entry_d i x F → Rd_entry_d j y F → M.mem x y := by
  let ρ : Env M 5 := ⟨fun i => [ω,ℓ,G,q,f].get i,fun _ => ω⟩
  let φ : BinarySchema 5 := {
    code := closedₛ (nm_seed_at_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 1) .newest)}
  have sat i x : φ.denote ρ i x ↔ Nm_seed_at_d Z ω ℓ G q f i x := readₛ nm_seed_at_sat_l Z Z.1 ..
  obtain ⟨F,hF,read⟩ := ZF.exists_setFunctionFromTo_of_denote Z I φ ρ (source := ℓ) (target := Y) (by
    intro i hi
    obtain ⟨t,tt,ht⟩ := nm_seed_term_l Z hw oκ wκ ol hi space funs κX
    obtain ⟨a,ha,ta⟩ := quot.projection.function.2.1 t ((terms t).mpr tt)
    obtain ⟨b,_,ab⟩ := fn.2.2 a ha
    exact ⟨b,(sat i b).mpr ⟨t,tt,ht,a,ta,ab⟩⟩)
    (fun i _ x y hx hy => by
      obtain ⟨t,tt,ht,a,ta,ax⟩ := (sat i x).mp hx
      obtain ⟨u,ut,hu,b,ub,by₀⟩ := (sat i y).mp hy
      have tu := (eqv t u).mpr ⟨(terms t).mpr tt,(terms u).mpr ut,nm_point_compare_l Z funs diag top tt ht hu⟩
      have ab := (quot.projection.kernel_l Z.1 quot.equal ta ub).mpr tu
      exact fn.1.2 a x y ax (ab.symm ▸ by₀))
    (fun i x _ ix => by
      obtain ⟨_,_,_,_,_,ax⟩ := (sat i x).mp ix
      exact fn.output_mem_of_pairMember ax)
  have graph i x := (read i x).trans (and_congr_right fun _ => sat i x)
  refine ⟨F,hF,graph,?_⟩
  intro i j x y ij ix jy
  obtain ⟨_,t,tt,ht,a,ta,ax⟩ := (graph i x).mp ix
  obtain ⟨_,u,ut,hu,b,ub,by₀⟩ := (graph j y).mp jy
  obtain ⟨h,s,k,ts,ki⟩ := ht.1
  obtain ⟨h',s',l,us,lj⟩ := hu.1
  have tu : Nm_edge_d Z κ t u := ⟨h,s,h',s',ts,us,fun p pp sc uc m n tm un => by
    obtain ⟨v,iv⟩ := sc k i ki
    obtain ⟨w,jw⟩ := uc l j lj
    exact (ht.2.2 p v m iv tm).symm ▸ (hu.2.2 p w n jw un).symm ▸ pp.2 i j v w ij iv jw⟩
  exact (rel a b x y ax by₀).mp ((quot.membership t u a b ta ub).mpr
    ((edge t u).mpr ⟨(terms t).mpr tt,(terms u).mpr ut,κ,top,tu⟩))

end YesMetaZFC.SetTheory.LargeCardinal
