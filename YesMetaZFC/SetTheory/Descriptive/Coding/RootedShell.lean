import YesMetaZFC.SetTheory.CumulativeOmega
import YesMetaZFC.SetTheory.CumulativeFunction
import YesMetaZFC.Model.SetTheory.EM.FiniteTerm

/-! # 单实参数任务的传递壳 -/
namespace YesMetaZFC.SetTheory.Descriptive
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}

/-- 六个保留节点依序为任务、外层双元集、参数列、参数边、内层双元集、实数。 -/
noncomputable def rc_anchor_l (o c d e : M.Domain) : Fin 5 → Option M.Domain :=
  Fin.cases (some e) (Fin.cases (some c) (Fin.cases none (Fin.cases (some d) (fun _ => some o))))

structure Rc_shell_d (o c d e b : M.Domain) (s : Fin 6 → M.Domain) : Prop where
  real : s (Fin.last 5) = b
  row : ∀ i : Fin 5, ∀ x, M.mem x (s i.castSucc) ↔
    x = s i.succ ∨ rc_anchor_l (M := M) o c d e i = some x

variable (z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP z)

theorem rc_anchor_mem_l {V o c d e : M.Domain} (oV : M.mem o V) (cV : M.mem c V)
    (dV : M.mem d V) (eV : M.mem e V) (i : Fin 5) {x : M.Domain}
    (h : rc_anchor_l (M := M) o c d e i = some x) : M.mem x V := by
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun _ => ?_)))) i h
  · exact fun h => Option.some.inj h ▸ eV
  · exact fun h => Option.some.inj h ▸ cV
  · exact fun h => nomatch h
  · exact fun h => Option.some.inj h ▸ dV
  · exact fun h => Option.some.inj h ▸ oV

theorem rc_real_rank_l {ω V b : M.Domain} (hw : M.IsOmega ω) (r : V_d I ω V)
    (f : Fn0_d ω ω b) : M.MemberSubset b V ∧ ¬ M.mem b V := by
  let kp := ZF.modelsKP z
  let ord := hw.isOrdinal kp
  have lim : M.IsLimitOrdinal ω := ⟨ord, by
    obtain_dep ⟨o,_,ow⟩ := hw.1.1
    exact ⟨o,ow⟩, fun a aw => by
      obtain_dep ⟨t,ht,tw⟩ := hw.1.2 a aw
      exact ⟨t,tw,ht.predecessor_mem⟩⟩
  have g := fn0_function_l kp f
  refine ⟨?_,?_⟩
  · intro p pb
    obtain_dep ⟨i,v,iv⟩ := g.1.1 p pb
    have edge : Rd_entry_d i v b := ⟨p,iv,pb⟩
    exact ZF.v_kpair_mem_l z lim r (ZF.v_ordinal_mem_l I z r (g.input_mem_of_pairMember edge))
      (ZF.v_ordinal_mem_l I z r (g.output_mem_of_pairMember edge)) iv
  · intro bV
    obtain_dep ⟨β,W,βw,rW,sub⟩ := (ZF.v_unfold_l I z r b).mp bV
    obtain_dep ⟨v,_,p,edge,pb⟩ := g.2.2 β βw
    have βW := (KPair_d.mem_l M edge (v_transitive_l I rW) (sub p pb)).1
    exact KP.mem_irrefl_d kp β (ZF.v_ordinal_height_l z rW (ord.mem βw) βW)

/-- 对同一固定内层对，六个新节点各不相同且均不属于 Vω。 -/
theorem rc_shell_exists_l {ω V o c d e b : M.Domain} (hw : M.IsOmega ω) (r : V_d I ω V)
    (ow : M.mem o ω) (cV : M.mem c V) (hd : M.IsSingletonOf d o) (he : M.IsSingletonOf e c)
    (f : Fn0_d ω ω b) :
    ∃ (s : Fin 6 → M.Domain) (p T : M.Domain), Rc_shell_d (M := M) o c d e b s ∧
      (∃ v, M.IsSingletonOf p v ∧ KPair_d M v o b) ∧ KPair_d M (s 0) c p ∧
      Function.Injective s ∧ (∀ i, ¬ M.mem (s i) V) ∧ M.TransitiveSet T ∧
      ∀ x, M.mem x T ↔ M.mem x V ∨ ∃ i, s i = x := by
  let kp := ZF.modelsKP z
  let ord := hw.isOrdinal kp
  have lim : M.IsLimitOrdinal ω := ⟨ord,⟨o,ow⟩,fun a aw => by
    obtain_dep ⟨t,ht,tw⟩ := hw.1.2 a aw
    exact ⟨t,tw,ht.predecessor_mem⟩⟩
  have oV := ZF.v_ordinal_mem_l I z r ow
  have sing {x y : M.Domain} (h : M.IsSingletonOf x y) : ∀ a, M.mem a x ↔ a = y ∨ a = y :=
    fun a => (h a).trans ⟨Or.inl,fun h => h.elim id id⟩
  have dV := ZF.v_doubleton_mem_l z I lim r oV oV (sing hd)
  have eV := ZF.v_doubleton_mem_l z I lim r cV cV (sing he)
  obtain_dep ⟨t,ht⟩ := KP.exists_pair kp o b
  obtain_dep ⟨v,hv⟩ := KP.exists_pair kp d t
  obtain_dep ⟨p,hp⟩ := KP.exists_singleton kp v
  obtain_dep ⟨w,hW⟩ := KP.exists_pair kp c p
  obtain_dep ⟨j,hj⟩ := KP.exists_pair kp e w
  let s : Fin 6 → M.Domain :=
    Fin.cases j (Fin.cases w (Fin.cases p (Fin.cases v (Fin.cases t (fun _ => b)))))
  have h : Rc_shell_d (M := M) o c d e b s := by
    refine ⟨rfl,fun i => Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ ?_))) i⟩
    · exact fun x => (hj x).trans (or_comm.trans (or_congr_right ⟨fun e => congrArg some e.symm,fun e => (Option.some.inj e).symm⟩))
    · exact fun x => (hW x).trans (or_comm.trans (or_congr_right ⟨fun e => congrArg some e.symm,fun e => (Option.some.inj e).symm⟩))
    · exact fun x => (hp x).trans ⟨Or.inl,fun h => h.elim id (fun e => nomatch e)⟩
    · exact fun x => (hv x).trans (or_comm.trans (or_congr_right ⟨fun e => congrArg some e.symm,fun e => (Option.some.inj e).symm⟩))
    · intro i
      have e : i = 0 := Fin.ext (by have := i.isLt; omega)
      subst i
      exact fun x => (ht x).trans (or_comm.trans (or_congr_right ⟨fun e => congrArg some e.symm,fun e => (Option.some.inj e).symm⟩))
  have next (i : Fin 5) := (h.row i _).mpr (Or.inl rfl)
  obtain_dep ⟨sub,out⟩ := rc_real_rank_l z hw r f
  have outside (i : Fin 6) : ¬ M.mem (s i) V :=
    Fin.reverseInduction (h.real ▸ out)
      (fun i ih hi => ih (v_transitive_l I r _ hi _ (next i))) i
  obtain_dep ⟨a,ha⟩ := wt_collect_l (fun i : Fin 6 => ZF.rk_exists_l I z (s i))
  have oa (i : Fin 6) := (ha i).ordinal I
  have step (i : Fin 5) := ZF.rk_member_l I z (ha i.succ) (ha i.castSucc) (next i)
  have down {k l : Nat} (kl : k < l) (l₀ : l < 6) :
      M.mem (a ⟨l,l₀⟩) (a ⟨k,Nat.lt_trans kl l₀⟩) := by
    induction l generalizing k with
    | zero => omega
    | succ l ih =>
      by_cases eq : k = l
      · subst k
        exact step ⟨l, by omega⟩
      · have lt : k < l := by omega
        exact (oa ⟨k,by omega⟩).transitive _ (ih lt (by omega)) _ (step ⟨l,by omega⟩)
  have inj (i j : Fin 6) (ij : s i = s j) : i = j := by
    have eq := rk_unique_l I z.1 (ij ▸ ha i) (ha j)
    rcases Nat.lt_trichotomy i.val j.val with lt | e | gt
    · exact (KP.mem_irrefl_d kp (a j) (eq ▸ down lt j.isLt)).elim
    · exact Fin.ext e
    · exact (KP.mem_irrefl_d kp (a i) (eq.symm ▸ down gt i.isLt)).elim
  obtain_dep ⟨S,set⟩ := wt_set_l kp s
  obtain_dep ⟨T,union⟩ := KP.exists_unionOfTwo kp V S
  have cover x := (union x).trans (or_congr_right (set x))
  refine_pack ⟨s,p,T,h,⟨v,hp,d,t,hd,ht,hv⟩,⟨e,w,he,hW,hj⟩,inj,outside,?_,cover⟩
  intro a aT x xa
  apply (cover x).mpr
  rcases (cover a).mp aT with aV | ⟨i,rfl⟩
  · exact .inl (v_transitive_l I r a aV x xa)
  · revert xa
    refine Fin.lastCases (fun xa => ?_) (fun i xa => ?_) i
    · exact .inl (sub x (h.real ▸ xa))
    · exact ((h.row i x).mp xa).elim (fun e => .inr ⟨i.succ,e.symm⟩)
        (fun e => .inl (rc_anchor_mem_l oV cV dV eV i e))

end YesMetaZFC.SetTheory.Descriptive
