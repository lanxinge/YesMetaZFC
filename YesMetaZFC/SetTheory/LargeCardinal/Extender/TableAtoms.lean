import YesMetaZFC.SetTheory.LargeCardinal.Extender.TableSubstitution
open scoped YesMetaZFC.Tactic.Slim

/-! # 等号、序及固定序数在截断表下保持
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X j d d' P i x y a b r A V n t H D D' p μ E B : M.Domain}
variable {s W G K : M.Domain}

section
variable (p : Bool)

set_predicate Ek_atom_d / ek_atom_m[p] (ω d d' E) in M :=
  ⟪∀ n ∈ ω, ∀ i ∈ n, ∀ r ∈ n, ∀ A X, rd_entry0_sat_l(A,X,E) →
    (∀ s, Fn0_d(n,d,s) → (s ∈ A ↔ ea_test_sat_l[p] (d,i,r,s))) →
    ∀ s, Fn0_d(n,d',s) → (s ∈ X ↔ ea_test_sat_l[p] (d',i,r,s))⟫

private set_predicate Ek_column_d / ek_column_m[p] (d i r A D) in M :=
  ⟪∀ s ∈ D, s ∈ A ↔ ea_test_sat_l[p] (d,i,r,s)⟫

private theoremₛ ek_column_delta_l {l} (d i r A D : Term l) :
    (ek_column_m p d i r A D).IsDelta0 :=
  .forallMem _ (.iff (.mem ..) (ea_test_delta_l p ..))

theoremₛ Ek_atom_d.comp_l (comp : Ek_comp_d E H G)
    (one : Ek_atom_d p ω d d' E) (two : Ek_atom_d p ω d' μ H) : Ek_atom_d p ω d μ G := by
  intro n nw i hi r hr A X ax law
  haveₛ⟨B,ab,bx⟩ := (comp _ _).mp ax
  exact two _ nw _ hi _ hr _ _ bx (one _ nw _ hi _ hr _ _ ab law)

end

set_predicate Ek_constant_d / ek_constant_m (ω d d' E) in M :=
  ⟪∀ n ∈ ω, ∀ i ∈ n, ∀ a ∈ d, ∀ A X, rd_entry0_sat_l(A,X,E) →
    (∀ s, Fn0_d(n,d,s) → (s ∈ A ↔ rd_entry0_sat_l(i,a,s))) →
    ∀ s, Fn0_d(n,d',s) → (s ∈ X ↔ rd_entry0_sat_l(i,a,s))⟫

private set_predicate Ek_at_d / ek_at_m (i a A D) in M :=
  ⟪∀ s ∈ D, s ∈ A ↔ rd_entry0_sat_l(i,a,s)⟫

private theoremₛ ek_at_delta_l {l} (i a A D : Term l) : (ek_at_m i a A D).IsDelta0 :=
  .forallMem _ (.iff (.mem ..) (rd_entry0_delta_l ..))

theoremₛ Ek_constant_d.comp_l (sub : M.MemberSubset d d') (comp : Ek_comp_d E H G)
    (one : Ek_constant_d ω d d' E) (two : Ek_constant_d ω d' μ H) : Ek_constant_d ω d μ G := by
  intro n nw i hi a ad A X ax law
  haveₛ⟨B,ab,bx⟩ := (comp _ _).mp ax
  exact two _ nw _ hi _ (sub _ ad) _ _ bx (one _ nw _ hi _ ad _ _ ab law)

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (hw : M.IsOmega ω) (src : Eg_source_d ω d V)
    (map : Ra_delta_map_d k V W j) (crit : Wd_crit_d I V j d b)
    (space : Fseq_space_d I ω d' K) (image : Ex_derived_d j K E)
include hw src map crit space image
variable (low : M.MemberSubset d' b)
include low

theoremₛ Ex_derived_d.constant_l : Ek_constant_d ω d d' E := by
  intro n nw i hi a ad A X ax law t ft
  have ii : Rd_entry_d i i j := crit.fixed _ (hw.subset_limitOrdinal k
    (crit.limit_l Z map) _ (hw.transitive k _ nw _ hi))
  have aa : Rd_entry_d a a j := crit.fixed _ ad
  haveₛ⟨D,D',_,sp,dd,sp'⟩ := src.spaces_l Z hw map crit.image nw
  haveₛ⟨P,ap,sx⟩ := image _ _ ax
  have small : Ek_at_d i a A D := fun s sd => law s ((sp _).mp sd)
  have big : Ek_at_d i a P D' := by
    transferₛ from small via map.delta using [ii,aa,ap,dd,ek_at_delta_l] reading ek_at_sat_l
  exact (sx t).trans ((and_iff_right ((space _).mpr ⟨n,nw,fn0_function_l k ft⟩)).trans
    (big _ ((sp' _).mpr (ft.mono_target_l low))))

/-- p 为真时读取相等，为假时读取序。原子真值只依赖列中这两个坐标。 -/
theoremₛ Ex_derived_d.atom_l (p : Bool) : Ek_atom_d p ω d d' E := by
  intro n nw i hi r hr A X ax law t ft
  have fix i (hi : M.mem i n) : Rd_entry_d i i j :=
    crit.fixed _ (hw.subset_limitOrdinal k (crit.limit_l Z map) _ (hw.transitive k _ nw _ hi))
  haveₛ⟨D,D',_,sp,dd,sp'⟩ := src.spaces_l Z hw map crit.image nw
  haveₛ⟨P,ap,sx⟩ := image _ _ ax
  have small : Ek_column_d p d i r A D := fun s sd => law s ((sp _).mp sd)
  have big : Ek_column_d p b i r P D' := by
    transferₛ from small via map.delta using [crit.image,fix i hi,fix r hr,ap,dd,ek_column_delta_l]
      reading ek_column_sat_l
  have full := ft.mono_target_l low
  haveₛ⟨x,_,ix⟩ := ft.2.1 i hi
  haveₛ⟨y,_,ry⟩ := ft.2.1 r hr
  rw [sx,and_iff_right ((space _).mpr ⟨n,nw,fn0_function_l k ft⟩),big _ ((sp' _).mpr full)]
  exact (ea_test_read_l p full ix ry).trans (ea_test_read_l p ft ix ry).symm

end YesMetaZFC.SetTheory.LargeCardinal
