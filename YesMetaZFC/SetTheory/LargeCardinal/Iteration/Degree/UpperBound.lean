import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Degree.FixedEntry

/-! # 投射像的最小越界点
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S j γ f g P i y a b A n z t H D u : M.Domain}
variable {β m E B Q U W G ρ σ τ θ K C l : M.Domain}

variable (l : M.Models KP) in
/-- 从 i 站开始，投射 ρ 作为对象的像等于各后站的实际投射。 -/
set_predicate Ild_aligned_d / ild_aligned_m (ω G H P n i ρ) in M using l,l.1,(kp_pair_l l) :=
  ⟪∀ t U C g e S β E τ j, Ild_row_d(ω,H,P,n,t,U,C,g,e,S,β,E,τ) →
    It_map_d(G,i,t,j) → rd_entry0_sat_l(ρ,τ,j)⟫

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (sys : Ild_limit_d k G H P Y B)
include Z sys
variable (sy : Spred_d I e Y B S)
    (stable : Ild_stable_d k ω G H P n)
include sy stable

/-- 从严格落入 τ 的全部站投射像中取最小的一个。
若某个后站的实际投射低于该站投射的像，就给出了更小的候选。 -/
theoremₛ Ild_limit_d.boundary_l (ot : M.IsOrdinal τ) :
    (∀ i X A f c R θ D ρ, Ild_row_d k ω H P n i X A f c R θ D ρ →
      ∀ a b, Rd_entry_d a b f → M.mem b τ → M.mem a ρ) ∨
    ∃ i X A f c R θ D ρ y, Ild_row_d k ω H P n i X A f c R θ D ρ ∧
      M.mem ρ θ ∧ Rd_entry_d ρ y f ∧ M.mem y τ ∧ Ild_aligned_d k ω G H P n i ρ := by
  letₛ W := ⟪y ∈ τ | ∃ i X A f c R θ D ρ, Ild_row_d(ω,H,P,n,i,X,A,f,c,R,θ,D,ρ) ∧
    ρ ∈ θ ∧ rd_entry0_sat_l(ρ,y,f)⟫ with read
  by_cases ne : ∃ y, M.mem y W
  · haveₛ⟨y,yw,first⟩ := KP.mem_minimal_exists_d k ne
    haveₛ⟨yt,i,X,A,f,c,R,θ,D,ρ,src,rt,ry⟩ := (read y).mp yw
    refine .inr ⟨i,X,A,f,c,R,θ,D,ρ,y,src,rt,ry,yt,?_⟩
    intro t U C g u Q γ E σ j row edge
    have leg := sys.elementary_l Z row.1 row.2.1 sy
    have step := sys.arrow_l Z src row edge
    haveₛ⟨_,oa,lx⟩ := (sys.leg src.1).1
    haveₛ⟨_,ob,lu⟩ := (sys.leg row.1).1
    have rx := ((src.2.2.1 _).mp rt).1
    haveₛ⟨b,bu,rb⟩ := step.inject.1.2.2 _ rx
    have by' := sys.commutes_l Z src.1 row.1 edge rb ry
    have ord := (row.2.2.1.nonempty_limit_l Z ob lu bu).1
    have os := row.2.2.2.unfold_l.2.1.ordinal_l ord
    have ob' := ((step.s0_l I).ordinal_l k src.2.1 row.2.1 (ja_value_trans_l K lx)
      (ja_value_trans_l K lu) rb).mp ((src.2.2.1 _).mp rt).2
    rcases KP.ordinal_trichotomy_l k ob' os with eq | bs | sb
    · exact eq ▸ rb
    · exact (KP.mem_irrefl_d k _ ((stable.move_l src row edge _ _ rb).1.mpr bs)).elim
    have sg := ord.transitive _ ((row.2.2.1 _).mpr ⟨bu,ob'⟩) _ sb
    haveₛ⟨z,_,sz⟩ := leg.inject.1.2.2 _ ((row.2.2.1 _).mp sg).1
    have zy := ((leg.s0_l I).mem_l k row.2.1 sy sz by').mp sb
    exact (first z ((read _).mpr ⟨ot.transitive _ yt _ zy,t,U,C,g,u,Q,γ,E,σ,row,sg,sz⟩) zy).elim
  refine .inl fun i X A f c R θ D ρ row a b ab bt => ?_
  have m := sys.elementary_l Z row.1 row.2.1 sy
  haveₛ⟨_,oa,lx⟩ := (sys.leg row.1).1
  haveₛ⟨_,_,ly⟩ := sys.level
  have ax := m.inject.1.input_mem_of_pairMember ab
  have ord := (row.2.2.1.nonempty_limit_l Z oa lx ax).1
  have low := m.s0_l I
  have or' := ((low.ordinal_l k row.2.1 sy (ja_value_trans_l K lx)
    (ja_value_trans_l K ly) ab)).mpr (ot.mem bt)
  have at' := (row.2.2.1 _).mpr ⟨ax,or'⟩
  have no {z} (rt : M.mem ρ θ) (rz : Rd_entry_d ρ z f) (zt : M.mem z τ) : False :=
    ne ⟨z,(read _).mpr ⟨zt,i,X,A,f,c,R,θ,D,ρ,row,rt,rz⟩⟩
  rcases KP.ordinal_trichotomy_l k or' (row.2.2.2.unfold_l.2.1.ordinal_l ord) with eq | ar | ra
  · subst a
    exact (no at' ab bt).elim
  · exact ar
  have rt := ord.transitive _ at' _ ra
  haveₛ⟨z,_,rz⟩ := m.inject.1.2.2 _ ((row.2.2.1 _).mp rt).1
  exact (no rt rz (ot.transitive _ bt _ ((low.mem_l k row.2.1 sy rz ab).mp ra))).elim

end YesMetaZFC.SetTheory.LargeCardinal
