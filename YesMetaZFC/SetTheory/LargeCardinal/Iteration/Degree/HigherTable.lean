import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Degree.QueryTransfer

/-! # 在任意后继行反射整张理论
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S j γ f g P i a b A V n z t H D F : M.Domain}
variable {q p u w β m E B J L Q T U G T' a' ρ σ τ ν θ p' K : M.Domain}
variable {C : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (sys : Ild_limit_d k G H P Y B)
include Z sys

/-- 从第 n 行的投射和条目判据得到第 n+1 行的整表反射。
向前时要处理目标中新出现的自变量，向后时只需考察原站已有的自变量。 -/
theoremₛ Ild_limit_d.next_tables_l (hw : M.IsOmega ω) (su : M.SuccessorOf m n)
    (sy : Spred_d I e Y B S) (ht : Ra_height_d β Y)
    (prev : Rth_level_d k ω e Y β n E τ) (next : Rth_next_d k ω e Y β E τ F)
    (exact' : Ild_exact_d k ω H P n E τ) (tests : Ild_queries_d k ω G H P n)
    (stable : Ild_stable_d k ω G H P m) : Ild_tables_d k ω H P m F := by
  haveₛ⟨_,oy,ly⟩ := sys.level
  haveₛ⟨_,dy⟩ := sy.1.2.1
  have ob := (ht.nonempty_limit_l Z oy ly dy).1
  intro i X A f c R θ D ρ src a b p q T V ab pq tv
  have fn := (sys.elementary_l Z src.1 src.2.1 sy).inject.1
  constructor
  · intro hit
    haveₛ⟨_,oa,lx⟩ := (sys.leg src.1).1
    have ot := (src.2.2.1.nonempty_limit_l Z oa lx (fn.input_mem_of_pairMember ab)).1
    have at' := ((src.2.2.2.entry_l Z hw ot).mp hit).1
    have vy := fn.output_mem_of_pairMember tv
    refine next.read_l.mpr ⟨(sys.ordinal_l Z src sy ht ab).mp at',fn.output_mem_of_pairMember pq,
      vy,Rth_positive_d.of_lines_l Z hw oy ly (fn.output_mem_of_pairMember ab) vy ?_⟩
    intro z zy
    haveₛ⟨t,U,C,g,j,w,leg,edge,wz⟩ := sys.later src.1 z zy
    haveₛ⟨u,Q,γ,J,σ,later⟩ := sys.row_l Z hw src.2.2.2.unfold_l.1 leg
    have step := (sys.arrow_l Z src later edge).inject.1
    haveₛ⟨a',_,aa⟩ := step.2.2 _ (fn.input_mem_of_pairMember ab)
    haveₛ⟨p',_,pp⟩ := step.2.2 _ (fn.input_mem_of_pairMember pq)
    haveₛ⟨T',_,tt⟩ := step.2.2 _ (fn.input_mem_of_pairMember tv)
    have image := (stable.move_l src later edge _ _ aa).2 _ _ _ _ pp tt hit
    haveₛ⟨L,ν,lev,up⟩ := later.2.2.2.prev_l hw su
    have row : Ild_row_d k ω H P n t U C g u Q γ L ν := ⟨leg,later.2.1,later.2.2.1,lev⟩
    have test := sys.query_l Z hw ob sy ht prev exact' tests row
    have map := (sys.elementary_l Z leg later.2.1 sy).s0_l I
    have mem := map.mem_l k later.2.1 sy wz (sys.commutes_l Z src.1 leg edge tt tv)
    have tab := (up.read_l.mp image).2.2.2
    exact mem.symm.trans (tab.line_l.trans (test _ _ _ _ _ _
      (sys.commutes_l Z src.1 leg edge aa ab) (sys.commutes_l Z src.1 leg edge pp pq) wz))
  intro hit
  haveₛ⟨_,oa,lx⟩ := (sys.leg src.1).1
  haveₛ⟨L,ν,lev,up⟩ := src.2.2.2.prev_l hw su
  have row : Ild_row_d k ω H P n i X A f c R θ L ν := ⟨src.1,src.2.1,src.2.2.1,lev⟩
  have test := sys.query_l Z hw ob sy ht prev exact' tests row
  haveₛ⟨bt,_,_,tab⟩ := next.read_l.mp hit
  have tx := fn.input_mem_of_pairMember tv
  refine up.read_l.mpr ⟨(sys.ordinal_l Z src sy ht ab).mpr bt,fn.input_mem_of_pairMember pq,
    tx,Rth_positive_d.of_lines_l Z hw oa lx (fn.input_mem_of_pairMember ab) tx ?_⟩
  intro z zx
  haveₛ⟨w,_,zw⟩ := fn.2.2 z zx
  have map := (sys.elementary_l Z src.1 src.2.1 sy).s0_l I
  exact (map.mem_l k src.2.1 sy zw tv).trans (tab.line_l.trans (test _ _ _ _ _ _ ab pq zw).symm)

end YesMetaZFC.SetTheory.LargeCardinal
