import YesMetaZFC.SetTheory.LargeCardinal.Extender.NameTruth

/-! # 一份片段同时读出所有低序数的成员真值

把投影函数和代表函数固定在同一 Jensen 层 U。每次合并支撑得到的
真值表也属于 U。故任何测试池包含 U 的片段都可以逐点恢复代表的值。
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable {ω X Y c e R S j d d' γ γ' f f' g g' P P' i x y a b r δ : M.Domain}
variable {A V n z t h H D D' F F' q p u v w : M.Domain}
variable {α β η χ μ l m u' v' w' E E' B B' C J L Q s T c' r : M.Domain}

variable {U W : M.Domain}

variable (o : Bool) in
set_predicate Eg_decode_d / eg_decode_m (ω U d χ C H m f n a g R y) in M using o,(Extensional M) :=
  ⟪∃ q ∈ H, Co_inj0_d(m,χ,q) ∧ (∀ i ∈ m, rd_entry0_sat_l(i,y,q)) ∧
    ∃ c ∈ H, ∃ T ∈ U, Eg_check_d(ω,U,d,χ,C,m,q,f,n,a,g,c,T) ∧ rd_entry0_sat_l(c,T,R)⟫

theoremₛ eg_decode_delta_l (o : Bool) {l₀} (ω U d χ C H m f n a g R y : Term l₀) :
    (eg_decode_m o ω U d χ C H m f n a g R y).IsDelta0 :=
  .existsMem _ (.conj (co_inj0_delta_l ..) (.conj (.forallMem _ (rd_entry0_delta_l ..))
    (.existsMem _ (.existsMem _ (.conj (eg_check_delta_l ..) (rd_entry0_delta_l ..))))))

/-- 用单点投影与给定名字作一次比较。o 为真时读等号，否则读隶属。 -/
theoremₛ Eg_piece_d.decode_l (o : Bool) (hw : M.IsOmega ω) (ou : M.IsOrdinal i)
    (lu : InnerModel.Ja_value_d A i U) (du : M.mem d U) (cu : M.mem C U)
    (ux : M.MemberSubset U X) (src : Eg_source_d ω d X) (emb : Ra_delta_map_d k X Y j)
    (crit : Wd_crit_d I X j d d') (cd : M.MemberSubset χ d') (cl : M.MemberSubset χ L)
    (trace : Eg_trace_d ω d L X j F)
    (close : Rd_closed_d H) (ch : M.MemberSubset χ H)
    (one : Num_d 1 m) (mw : M.mem m ω) (fu : M.mem f U) (fn : Ep_fun_d d C m f)
    (proj : ∀ q y, Fn0_d m d' q → (∀ i, M.mem i m → Rd_entry_d i y q) → Ee_value_d j q f y)
    (name : Eg_name_d ω U d χ C n a g) (val : Ee_value_d j a g x)
    (uw : M.MemberSubset U W) (piece : Eg_piece_d ω χ F W R) (yc : M.mem y χ) :
    Eg_decode_d o ω U d χ C H m f n a g R y ↔ if o then y = x else M.mem y x := by
  have low {l t} (lw : M.mem l ω) (inj : Co_inj0_d l χ t) :=
    rd_finite_seq_mem_l Z hw close (ch _ yc) lw (fn0_function_l k (inj.1.mono_target_l ch))
  have test {q c T} (inj : Co_inj0_d m χ q) (all : ∀ i, M.mem i m → Rd_entry_d i y q)
      (tu : M.mem T U) (check : Eg_check_d o ω U d χ C m q f n a g c T) :
      Rd_entry_d c T R ↔ if o then y = x else M.mem y x := by
    have first : Eg_name_d ω U d χ C m q f := ⟨mw,inj,fu,fn⟩
    haveₛ fy := proj via [inj.1.mono_target_l cd]
    have ok : Eg_hit_d F c T ↔ if o then y = x else M.mem y x :=
      check.read_l Z hw ou lu du cu first name src emb crit.image ux cd trace cl fy val tu
    haveₛ⟨l,lw,cc,_⟩ := check
    exact (piece.entry_l k lw cc (uw _ tu)).trans ok
  constructor
  · rintro ⟨q,_,inj,all,c,_,T,tu,check,hit⟩
    balance [test]
  · intro yx
    haveₛ⟨z,zero,step⟩ := one
    obtainₛ q,hq,at' := ⟪m ↦ y ∈ χ⟫ using I
    have single i (hi : M.mem i m) : i = z :=
      ((step i).mp hi).elim (fun h => (zero _ h).elim) (Z.1.eq_of_same_members i z)
    have inj : Co_inj0_d m χ q :=
      ⟨fn0_of_function_l k hq,fun i hi u hu _ _ _ _ => (single i hi).trans (single u hu).symm⟩
    have all i (h : M.mem i m) := (at' i y).mpr ⟨h,rfl⟩
    have first : Eg_name_d ω U d χ C m q f := ⟨mw,inj,fu,fn⟩
    haveₛ⟨c,T,tu,check⟩ := eg_check_exists_l Z hw ou lu du cu first name o
    have hit := (fillₛ test via []).mpr yx
    have ch' : M.mem c H := by
      haveₛ⟨l,lw,cc,_⟩ := check
      exact low lw cc
    exact ⟨q,low mw inj,inj,all,c,ch',T,tu,check,hit⟩

end YesMetaZFC.SetTheory.LargeCardinal
