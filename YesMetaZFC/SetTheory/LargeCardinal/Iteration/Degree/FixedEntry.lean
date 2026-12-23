import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Degree.FirstTable
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Degree.Row

/-! # 站间真表的传递与第零行极限
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S j f g P i a b A V n t H D q p β : M.Domain}
variable {E B T U G T' a' ρ τ S' θ p' K C l : M.Domain}

variable (l : M.Models KP) in
/-- 所有投影保持并反映第 n 行和目标行 E 之间的实际记录。 -/
set_predicate Ild_tables_d / ild_tables_m (ω H P n E) in M using l,l.1,(kp_pair_l l) :=
  ⟪∀ i X A f c R θ D ρ, Ild_row_d(ω,H,P,n,i,X,A,f,c,R,θ,D,ρ) →
    ∀ a b p q T V, rd_entry0_sat_l(a,b,f) → rd_entry0_sat_l(p,q,f) → rd_entry0_sat_l(T,V,f) →
      (Rth_at_d(D,a,p,T) ↔ Rth_at_d(E,b,q,V))⟫

variable (l : M.Models KP) in
/-- 投影同时保持实际记录，并反映序数低于本行投射的判定。 -/
set_predicate Ild_exact_d / ild_exact_m (ω H P n E τ) in M using l,l.1,(kp_pair_l l) :=
  ⟪∀ i X A f c R θ D ρ, Ild_row_d(ω,H,P,n,i,X,A,f,c,R,θ,D,ρ) → Ild_move_d(f,D,ρ,E,τ)⟫

variable {l : M.Models KP}

theoremₛ Ild_stable_d.move_l (stable : Ild_stable_d l ω G H P n)
    (src : Ild_row_d l ω H P n i X A f c R θ D ρ)
    (dst : Ild_row_d l ω H P n t U C g e S β E τ) (edge : It_map_d G i t j) :
    Ild_move_d j D ρ E τ :=
  stable _ _ _ _ _ _ _ _ _ src _ _ _ _ _ _ _ _ _ _ dst edge

theoremₛ Ild_tables_d.table_l (tabs : Ild_tables_d l ω H P n E)
    (src : Ild_row_d l ω H P n i X A f c R θ D ρ)
    (ab : Rd_entry_d a b f) (pq : Rd_entry_d p q f) (tv : Rd_entry_d T V f) :
    Rth_at_d D a p T ↔ Rth_at_d E b q V :=
  tabs _ _ _ _ _ _ _ _ _ src _ _ _ _ _ _ ab pq tv

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (sys : Ild_limit_d k G H P Y B)
include Z sys

theoremₛ Ild_limit_d.ordinal_l (src : Ild_row_d k ω H P n i X A f c R θ D ρ)
    (sy : Spred_d I e Y B S) (ht : Ra_height_d β Y) (ab : Rd_entry_d a b f) :
    M.mem a θ ↔ M.mem b β := by
  haveₛ⟨_,_,lx⟩ := (sys.leg src.1).1
  haveₛ⟨_,_,ly⟩ := sys.level
  have map := (sys.elementary_l Z src.1 src.2.1 sy).s0_l I
  rw [src.2.2.1 a,ht b,and_iff_right (map.inject.1.input_mem_of_pairMember ab),
    and_iff_right (map.inject.1.output_mem_of_pairMember ab)]
  exact map.ordinal_l k src.2.1 sy (ja_value_trans_l K lx) (ja_value_trans_l K ly) ab

/-- 第零行的站间真表传递已经足够推出每张投影下的真表传递。 -/
theoremₛ Ild_limit_d.first_tables_l (hw : M.IsOmega ω) (zero : Num_d 0 n)
    (sy : Spred_d I e Y B S) (ht : Ra_height_d β Y) (base : Rth_base_d k ω e Y β E)
    (stable : Ild_stable_d k ω G H P n) : Ild_tables_d k ω H P n E := by
  intro i X A f c R θ D ρ src a b p q T V ab pq tv
  have map := sys.elementary_l Z src.1 src.2.1 sy
  have fn := map.inject.1
  constructor
  · intro line
    have ax := (src.2.2.2.zero_l zero).read_l.mp line
    refine base.read_l.mpr ⟨(sys.ordinal_l Z src sy ht ab).mp ax.1,
      fn.output_mem_of_pairMember pq,fn.output_mem_of_pairMember tv,
      (sys.master_l Z hw src.1 sy ab pq tv).mpr ?_⟩
    intro t U C g j e' S' a' p' T' leg edge su aa pp tt
    haveₛ⟨_,_,_,_,_,dst⟩ := sys.row_l Z hw src.2.2.2.unfold_l.1 leg
    obtain ⟨rfl,rfl⟩ := spred_unique_l I Z.1 dst.2.1 su
    have hit := (stable.move_l src dst edge _ _ aa).2 _ _ _ _ pp tt line
    exact ((dst.2.2.2.zero_l zero).read_l.mp hit).2.2.2
  intro line
  haveₛ⟨_,oa,lx⟩ := (sys.leg src.1).1
  haveₛ⟨_,ob,ly⟩ := sys.level
  haveₛ⟨bt,_,_,tab⟩ := base.read_l.mp line
  exact (src.2.2.2.zero_l zero).read_l.mpr ⟨(sys.ordinal_l Z src sy ht ab).mpr bt,
    fn.input_mem_of_pairMember pq,fn.input_mem_of_pairMember tv,
    map.mc_preimage_l Z hw oa lx ob ly src.2.1 sy (ja_value_closed_l K oa lx)
      (ja_value_closed_l K ob ly) ab pq tv tab⟩

end YesMetaZFC.SetTheory.LargeCardinal
