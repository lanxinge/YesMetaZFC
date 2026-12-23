import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateClubMap
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateImageUnion

/-! # 谓词变化点沿共尾嵌入的反射
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {β X Y c e R j d γ P i x a b r A V n h H D F q p : M.Domain}
variable {α η m B Q T U W V' W' ρ K : M.Domain}

/-- 从第 i 层进入后继层时读到一个先前不在载体中的谓词元素。 -/
def Ra_change_d (P i V : M.Domain) : Prop :=
  Ja_value_d P i V ∧ ∃ W p, Ja_step_d P V W ∧ M.mem p P ∧ M.mem p W ∧ ¬ M.mem p V

variable (l : M.Models KP) in
/-- 在同一个传递界 T 内核对层号、历史及一个新元素。Q 是谓词在 T 上的迹。 -/
private set_predicate Ra_mark_d / ra_mark_m (T Q i V p) in M using l,l.1 :=
  ⟪∃ b ∈ T, ∃ W ∈ T, ∃ H ∈ T, KP.succ0_sat_l(b,i) ∧ Ra_history_d(Q,b,W,H) ∧
    rd_entry0_sat_l(i,V,H) ∧ p ∈ W ∧ p ∉ V⟫

private theoremₛ ra_mark_delta_l {n} (T Q i V p : Term n) : (ra_mark_m T Q i V p).IsDelta0 :=
  .existsMem _ (.existsMem _ (.existsMem _ (.conj (KP.succ0_delta_l ..)
    (.conj (ra_history_delta_l ..) (.conj (rd_entry0_delta_l ..)
      (.conj (.mem ..) (.neg (.mem ..))))))))

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
include Z

/-- 在一对互为像的界和谓词迹之间反射带有界检验的变化点。 -/
private theoremₛ ra_mark_pull_l (map : Ra_delta_map_d k X Y j)
    (tu : Rd_entry_d T U j) (qr : Rd_entry_d Q R j)
    (φ : Formula 1 4) (d : φ.IsDelta0) (c : φ.FreeClosed)
    (pr : M.mem p R) (it : M.mem i U) (vt : M.mem V U) (mark : Ra_mark_d U R i V p)
    (test : Formula.satisfies (⟨Fin.cases V (Fin.cases i (Fin.cases p (fun _ => R))),fun _ => j⟩ : Env M 4) φ) :
    ∃ q a W, M.mem q Q ∧ M.mem a T ∧ M.mem W T ∧ Ra_mark_d T Q a W q ∧
      Formula.satisfies (⟨Fin.cases W (Fin.cases a (Fin.cases q (fun _ => Q))),fun _ => j⟩ : Env M 4) φ := by
  let e : Fin 4 → Fin 5 := Fin.cases 0 (Fin.cases 1 (Fin.cases 2 (fun _ => 4)))
  let ψ : Formula 1 2 := .existsMem (.bound 1) (.existsMem (.bound 1) (.existsMem (.bound 2)
    (.conj (ra_mark_m (.bound 3) (.bound 4) (.bound 1) (.bound 0) (.bound 2)) (φ.rename e))))
  let ρ (T Q : M.Domain) : Env M 2 := ⟨Fin.cases T (fun _ => Q),fun _ => j⟩
  let σ (W a q Q : M.Domain) : Env M 4 := ⟨Fin.cases W (Fin.cases a (Fin.cases q (fun _ => Q))),fun _ => j⟩
  have read T Q : Formula.satisfies (ρ T Q) ψ ↔
      ∃ q a W, M.mem q Q ∧ M.mem a T ∧ M.mem W T ∧ Ra_mark_d T Q a W q ∧
        Formula.satisfies (σ W a q Q) φ := by
    have eq q a W : Env.reindex ((((ρ T Q).push q).push a).push W) e = σ W a q Q := by
      have eb : (Env.reindex ((((ρ T Q).push q).push a).push W) e).bound = (σ W a q Q).bound :=
        funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun _ => rfl))))
      exact congrArg (fun b => Env.mk b (fun _ => j)) eb
    simp only [ψ,Formula.satisfies_existsMem_iff,Formula.satisfies_conj_iff,
      ra_mark_sat_l k,Formula.satisfies_rename,eq]
    exact ⟨fun ⟨q,qq,a,at',W,wt,m,h⟩ => ⟨q,a,W,qq,at',wt,m,h⟩,
      fun ⟨q,a,W,qq,at',wt,m,h⟩ => ⟨q,qq,a,at',W,wt,m,h⟩⟩
  have law := map.delta (φ := ψ) (.existsMem _ (.existsMem _ (.existsMem _ (.conj
    (ra_mark_delta_l ..) (d.rename_l e))))) (by
      exact ⟨⟨rfl,rfl⟩,⟨⟨rfl,rfl⟩,⟨⟨rfl,rfl⟩,⟨by closedₛ,(Definitional.Formula.freeClosed_rename _ φ).mpr c⟩⟩⟩⟩)
    (ρ T Q) (ρ U R) (Fin.cases tu (fun _ => qr))
  exact (read T Q).mp (law.mpr ((read U R).mpr ⟨p,i,V,pr,it,vt,mark,test⟩))

/-- 无需指定行号或该层的原像。用共尾性一次罩住两个层、两个层号
及一张历史表。检验同时读取旧层、层号、实际新增的谓词条目和后继层上的谓词迹。 -/
theoremₛ Ra_fin_map_d.change_l (fin : Ra_fin_map_d k X A Y P j)
    (co : Ra_cofinal_d Y j) (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (lim : M.IsLimitOrdinal γ) (ly : Ja_value_d P γ Y)
    (eg : M.mem η γ) (lv : Ja_value_d P η V) (step : Ja_step_d P V W)
    (pp : M.mem p P) (pw : M.mem p W) (out : ¬ M.mem p V)
    (φ : Formula 1 4) (d : φ.IsDelta0) (c : φ.FreeClosed)
    (test : ∀ R, (∀ x, M.mem x W → (M.mem x R ↔ M.mem x P)) →
      Formula.satisfies (⟨Fin.cases V (Fin.cases η (Fin.cases p (fun _ => R))),fun _ => j⟩ : Env M 4) φ) :
    ∃ i U D q Q, M.mem i α ∧ Ja_value_d A i U ∧ Ja_step_d A U D ∧
      M.mem q A ∧ M.mem q D ∧ ¬ M.mem q U ∧
      (∀ x, M.mem x D → (M.mem x Q ↔ M.mem x A)) ∧
      Formula.satisfies (⟨Fin.cases U (Fin.cases i (Fin.cases q (fun _ => Q))),fun _ => j⟩ : Env M 4) φ := by
  have ty := ja_value_trans_l K ly
  have oe := lim.1.mem eg
  haveₛ⟨b,ob,succ⟩ := KP.ordinal_successor_l k oe
  have bg : M.mem b γ := by
    haveₛ⟨r,rg,er⟩ := lim.2.2 _ eg
    apply KP.ordinal_mem_transitive_of_subset_l k ob (lim.1.mem rg) _ lim.1.transitive rg
    intro x xb
    rcases (succ _).mp xb with xe | eq
    · exact (lim.1.mem rg).transitive _ er _ xe
    exact (Z.1.eq_of_same_members x η eq).symm ▸ er
  haveₛ⟨W',lw⟩ := ja_value_exists_l K P b
  obtain rfl := ja_step_unique_l K step (ja_successor_l K oe succ lv lw)
  have wy := ja_value_mem_l K bg lw ly
  haveₛ⟨H,hy,hist⟩ := ra_history_local_l Z ob lw wy ty (ja_value_closed_l K lim.1 ly)
  haveₛ⟨V',_,iv⟩ := hist.2.1.2.1 η succ.predecessor_mem
  obtain rfl := ja_value_unique_l K lv ((ra_history_sound_l Z hist).2 _ _ iv)
  have vy := ja_value_mem_l K eg lv ly
  haveₛ⟨T,U,tu,tt,ut,all⟩ := fin.cover_l Z ⟨α,oa,lx⟩ co [η,V,b,W,H] (by
    intro x h
    have ey := ja_value_ordinals_l K lim.1 ly _ eg
    have by' := ja_value_ordinals_l K lim.1 ly _ bg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> assumption) ⟨V,vy⟩
  have tx := fin.inject.1.input_mem_of_pairMember tu
  have map := fin.delta_l Z ⟨α,oa,lx⟩ ty ⟨T,tx⟩
  haveₛ⟨Q,cut⟩ := ra_cut_exists_l k A T
  haveₛ⟨R,_,qr⟩ := fin.inject.1.2.2 Q ((ja_value_closed_l K oa lx).2 _ tx _ cut)
  have dst := fin.cut tu qr cut
  have wu := all W (by simp)
  have pr := dst.2 _ (ut _ wu _ pw) pp
  have mark : Ra_mark_d U R η V p :=
    ⟨b,all _ (by simp),W,wu,H,all _ (by simp),succ,ra_history_congr_l Z hist
      (fun x xw => ⟨dst.2 _ (ut _ wu _ xw),fun xr => (dst.1 _ xr).2⟩),iv,
      pw,out⟩
  haveₛ⟨q,i,B,qq,_,bt,⟨a,_,D,dt,F,_,next,hist',ib,qd,qb⟩,ok⟩ :=
    ra_mark_pull_l Z map tu qr φ d c pr (all _ (by simp)) (all _ (by simp)) mark
      (test R fun _ xw => ⟨fun xr => (dst.1 _ xr).2,dst.2 _ (ut _ wu _ xw)⟩)
  have same x (xd : M.mem x D) : M.mem x Q ↔ M.mem x A :=
    ⟨fun xq => (cut.1 _ xq).2,cut.2 _ (tt _ dt _ xd)⟩
  have real := ra_history_congr_l Z hist' (B := A) same
  haveₛ⟨ld,prev⟩ := ra_history_sound_l Z real
  have lb := prev i B ib
  have oi := real.1.mem next.predecessor_mem
  exact ⟨i,B,D,q,Q,ra_level_lt_l K oa oi lx lb (ja_value_trans_l K lx _ tx _ bt),
    lb,ja_successor_l K oi next lb ld,(cut.1 _ qq).2,qd,qb,same,ok⟩

/-- 极限源的共尾像仍是极限层。直接取初段像的并即可得到整个目标。 -/
theoremₛ Ra_fin_map_d.limit_level_l (fin : Ra_fin_map_d k X A Y P j)
    (co : Ra_cofinal_d Y j) (lim : M.IsLimitOrdinal β) (lx : Ja_value_d A β X)
    (ty : M.TransitiveSet Y) : ∃ γ, M.IsLimitOrdinal γ ∧ Ja_value_d P γ Y ∧ Ra_image_union_d j β γ := by
  haveₛ⟨i,ib⟩ := lim.2.1
  have map := fin.delta_l Z ⟨β,lim.1,lx⟩ ty ⟨i,ja_value_ordinals_l K lim.1 lx _ ib⟩
  haveₛ⟨γ,W,lg,sup,lw,all⟩ := map.initial_limit_l Z fin lim.1 lx lim lx (fun _ h => h)
  have eq : W = Y := by
    apply Z.1.eq_of_same_members
    intro y
    rw [all]
    refine ⟨fun ⟨_,_,_,ab,yb⟩ => ty _ (fin.inject.1.output_mem_of_pairMember ab) _ yb,?_⟩
    intro yv
    haveₛ⟨a,b,ab,yb⟩ := co y yv
    exact ⟨a,fin.inject.1.input_mem_of_pairMember ab,b,ab,yb⟩
  subst W
  exact ⟨γ,lg,lw,sup⟩

end YesMetaZFC.SetTheory.InnerModel
