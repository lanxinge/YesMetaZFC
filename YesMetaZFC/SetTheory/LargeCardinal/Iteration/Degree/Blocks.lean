import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Degree.Input
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Degree.Tuple
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Degree.FixedEntry

/-! # 直极限上的单表存在块初等性
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S j γ f g P i a b A V n z t h H D : M.Domain}
variable {q p u v w β E B Q T U W G ρ σ τ θ K C l : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (sys : Ild_limit_d k G H P Y B)
include Z sys

/-- 对一个给定问题，只需每个后站能反射这一问题的解。
因此该论证也适用于统一解释内部公式的单一查询。 -/
theoremₛ Ild_limit_d.block_at_l (hw : M.IsOmega ω) (ob : M.IsOrdinal β)
    (sy : Spred_d I e Y B S) (dst : Rth_level_d k ω e Y β n E τ)
    (exact' : Ild_exact_d k ω H P n E τ)
    (src : Ild_row_d k ω H P n i X A f c R θ D ρ)
    {l : Nat} {φ : Formula 1 (l+3)} (pr : Pr_sigma1_d φ) (cl : φ.FreeClosed)
    {v w : Fin l → M.Domain} (val : ∀ h, Rd_entry_d (v h) (w h) f)
    (back : ∀ t U C g u Q γ V σ j, ∀ row : Ild_row_d k ω H P n t U C g u Q γ V σ,
      It_map_d G i t j → ∀ z : Fin l → M.Domain, (∀ h, Rd_entry_d (v h) (z h) j) →
        Rg_block_d row.2.1 V σ φ z → Rg_block_d src.2.1 D ρ φ v) :
    Rg_block_d src.2.1 D ρ φ v ↔ Rg_block_d sy E τ φ w := by
  have start := sys.elementary_l Z src.1 src.2.1 sy
  have first := exact' _ _ _ _ _ _ _ _ _ src
  refine ⟨first.block_up_l Z hw ob src.2.1 sy src.2.2.2 dst start pr cl val,?_⟩
  rintro ⟨T,ty,p,py,a,ay,hit⟩
  haveₛ⟨t,U,C,g,j,b,q,W,later,edge,ba,qp,wt⟩ := sys.triple_l Z src.1 ay py ty
  haveₛ⟨u,Q,γ,V,σ,row⟩ := sys.row_l Z hw dst.unfold_l.1 later
  have next := sys.elementary_l Z later row.2.1 sy
  haveₛ⟨z,vz,zw⟩ := sys.arguments_l Z src.1 later edge val
  have fn := next.inject.1
  refine back _ _ _ _ _ _ _ _ _ _ row edge z vz
    ⟨W,fn.input_mem_of_pairMember wt,q,fn.input_mem_of_pairMember qp,b,fn.input_mem_of_pairMember ba,?_⟩
  exact ((exact' _ _ _ _ _ _ _ _ _ row).case_l Z hw ob row.2.1 sy row.2.2.2 dst next pr cl
    (v := Fin.cases b (Fin.cases q (Fin.cases W z))) (w := Fin.cases a (Fin.cases p (Fin.cases T w)))
    (Fin.cases ba (Fin.cases qp (Fin.cases wt zw)))).mpr hit

/-- 极限投影保持并反映单表存在块，当且仅当站间箭头都这样做。
从极限返回时，先把整张表与界、参数取到同一站，再在该站核验单次查询。 -/
theoremₛ Ild_limit_d.blocks_l (hw : M.IsOmega ω) (ob : M.IsOrdinal β)
    (sy : Spred_d I e Y B S) (dst : Rth_level_d k ω e Y β n E τ)
    (exact' : Ild_exact_d k ω H P n E τ) (stable : Ild_stable_d k ω G H P n)
    (src : Ild_row_d k ω H P n i X A f c R θ D ρ) :
    Rg_map_d src.2.1 sy D ρ E τ f ↔
      ∀ t U C g u Q γ V σ j, ∀ row : Ild_row_d k ω H P n t U C g u Q γ V σ,
        It_map_d G i t j → Rg_map_d src.2.1 row.2.1 D ρ V σ j := by
  have start := sys.elementary_l Z src.1 src.2.1 sy
  constructor
  · intro reflected t U C g u Q γ V σ j row edge l φ pr cl v w val
    haveₛ⟨_,oa,lu⟩ := (sys.leg row.1).1
    haveₛ⟨_,xu⟩ := row.2.1.1.2.1
    have og := (row.2.2.1.nonempty_limit_l Z oa lu xu).1
    have step := sys.arrow_l Z src row edge
    refine ⟨(stable.move_l src row edge).block_up_l Z hw og src.2.1 row.2.1 src.2.2.2
      row.2.2.2 step pr cl val,fun hit => ?_⟩
    have target := sys.elementary_l Z row.1 row.2.1 sy
    haveₛ⟨z,out⟩ := ew_tuple_l fun i => start.inject.1.2.2 _ (step.inject.1.input_mem_of_pairMember (val i))
    have fz : ∀ i, Rd_entry_d (v i) (z i) f := fun i => (out i).2
    have gz : ∀ i, Rd_entry_d (w i) (z i) g := fun i =>
      sys.commutes_l Z src.1 row.1 edge (val i) (fz i)
    exact (reflected pr cl fz).mpr
      ((exact' _ _ _ _ _ _ _ _ _ row).block_up_l Z hw ob row.2.1 sy row.2.2.2 dst target pr cl gz hit)
  intro all l φ pr cl v w val
  exact sys.block_at_l Z hw ob sy dst exact' src pr cl val fun _ _ _ _ _ _ _ _ _ _ row edge _ vz =>
    (all _ _ _ _ _ _ _ _ _ _ row edge pr cl vz).mpr

end YesMetaZFC.SetTheory.LargeCardinal
