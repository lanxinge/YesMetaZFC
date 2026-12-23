import YesMetaZFC.SetTheory.LargeCardinal.Extender.TableProjection
open scoped YesMetaZFC.Tactic.Slim

/-! # 有限坐标代入与截断可交换
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y S j d d' P i b A V n t h H D D' q μ E B Q : M.Domain}
variable {s W G K m : M.Domain}

/-- 任意位置图 q 允许重复、遗漏、重排坐标。 -/
set_predicate Ek_preimage_d / ek_preimage_m (m n d q A B) in M :=
  ⟪∀ s t, Fn0_d(n,d,s) → Cp0_d(m,n,d,q,s,t) → (s ∈ B ↔ t ∈ A)⟫

set_predicate Ek_subst_d / ek_subst_m (ω d d' E) in M :=
  ⟪∀ m ∈ ω, ∀ n ∈ ω, ∀ q A B X Y, Fn0_d(m,n,q) →
    rd_entry0_sat_l(A,X,E) → rd_entry0_sat_l(B,Y,E) →
    Ek_preimage_d(m,n,d,q,A,B) → Ek_preimage_d(m,n,d',q,X,Y)⟫

theoremₛ Ek_subst_d.comp_l (comp : Ek_comp_d E H G)
    (one : Ek_subst_d ω d d' E) (two : Ek_subst_d ω d' μ H) : Ek_subst_d ω d μ G := by
  intro m mw n nw q A B X Y fn ax by' law
  haveₛ⟨P,ap,px⟩ := (comp _ _).mp ax
  haveₛ⟨Q,bq,qy⟩ := (comp _ _).mp by'
  exact two m mw n nw q _ _ _ _ fn px qy (one m mw n nw q _ _ _ _ fn ap bq law)

private set_predicate Ek_on_d / ek_on_m (m n d q A B D S) in M :=
  ⟪∀ s ∈ S, ∀ t ∈ D, Cp0_d(m,n,d,q,s,t) → (s ∈ B ↔ t ∈ A)⟫

private theoremₛ ek_on_delta_l {l} (m n d q A B D S : Term l) :
    (ek_on_m m n d q A B D S).IsDelta0 :=
  .forallMem _ (.forallMem _ (.imp (cp0_delta_l ..) (.iff (.mem ..) (.mem ..))))

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (hw : M.IsOmega ω) (src : Eg_source_d ω d V)
    (map : Ra_delta_map_d k V W j) (crit : Wd_crit_d I V j d b)
    (space : Fseq_space_d I ω d' K) (image : Ex_derived_d j K E)
include hw src map crit space image

omit space image in
/-- 在源里把任意代入写在两张有限幂的乘积上。传递时位置图逐点固定，
因而目标中的所有有限列也满足同一个代入等式。 -/
theoremₛ Ek_preimage_d.image_l (mw : M.mem m ω) (nw : M.mem n ω)
    (fn : Fn0_d m n q) (ap : Rd_entry_d A P j) (bq : Rd_entry_d B Q j)
    (law : Ek_preimage_d m n d q A B) : Ek_preimage_d m n b q P Q := by
  have below := hw.subset_limitOrdinal k (crit.limit_l Z map)
  have mm : Rd_entry_d m m j := crit.fixed _ (below _ mw)
  have nn : Rd_entry_d n n j := crit.fixed _ (below _ nw)
  haveₛ⟨D,D',dv,sp,dd,sp'⟩ := src.spaces_l Z hw map crit.image mw
  haveₛ⟨S,S',_,sq,ss,sq'⟩ := src.spaces_l Z hw map crit.image nw
  have fq := fn.mono_target_l (fun i hi => below i (hw.transitive k n nw i hi))
  have qq := crit.fixed_seq_l Z map (below _ mw) (src.transitive _ dv _ ((sp _).mpr fq)) fq
  have small : Ek_on_d m n d q A B D S := fun s h t _ => law s t ((sq _).mp h)
  have big : Ek_on_d m n b q P Q D' S' := by
    transferₛ from small via map.delta using [mm,nn,crit.image,qq,ap,bq,dd,ss,ek_on_delta_l] reading ek_on_sat_l
  exact fun s t fs cp => big s ((sq' _).mpr fs) t ((sp' _).mpr cp.1) cp

/-- 代入后的列仍落在截断字母表内。 -/
theoremₛ Ex_derived_d.subst_l (low : M.MemberSubset d' b) : Ek_subst_d ω d d' E := by
  intro m mw n nw q A B X Y fn ax by' law
  haveₛ⟨P,ap,sx⟩ := image _ _ ax
  haveₛ⟨Q,bq,sy⟩ := image _ _ by'
  intro s t fs cp
  have sk := (space _).mpr ⟨n,nw,fn0_function_l k fs⟩
  have tk := (space _).mpr ⟨m,mw,fn0_function_l k cp.1⟩
  rw [sy,sx,and_iff_right sk,and_iff_right tk]
  exact law.image_l Z hw src map crit mw nw fn ap bq s t (fs.mono_target_l low) (cp0_mono_l low cp)

end YesMetaZFC.SetTheory.LargeCardinal
