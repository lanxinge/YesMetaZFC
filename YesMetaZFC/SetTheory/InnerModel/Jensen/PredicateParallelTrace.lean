import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateParallelColumn
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateBlockFirstReflection

/-! # 可编号域上全部输入的正次数截面取像
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S j d d' f f' g P i x y a b A n t h : M.Domain}
variable {D q p v β m E B Q T U ρ τ θ K ε l : M.Domain}

variable (ε : Extensional M) in
/-- f 把每个输入送到序数编号。P 的正负答案都在已有的有界表里核对。 -/
set_predicate Rj_check_d / rj_check_m (a d f P T t) in M using ε :=
  ⟪∀ x ∈ a, ∀ i ∈ d, rd_entry0_sat_l(x,i,f) → (x ∈ P ↔ rd_entry0_sat_l(i,t,T))⟫

theoremₛ rj_check_delta_l {l} (a d f P T t : Term l) : (rj_check_m a d f P T t).IsDelta0 :=
  .forallMem _ (.forallMem _ (.imp (rd_entry0_delta_l ..) (.iff (.mem ..) (rd_entry0_delta_l ..))))

/-- 精确截面在整个目标输入集上取像，包括不在图值域内的新输入。 -/
def Rj_trace_d {Jp : kpair_convention_l.Interpretation M}
    (sx : Spred_d Jp c X A R) (sy : Spred_d Jp e Y B S) (j : M.Domain) (g h : Ru_kind M)
    (a b : M.Domain) : Prop :=
  ∀ (Φ Ψ : M.Domain → Prop) P Q, Rd_entry_d P Q j →
    Rj_def_d sx sy j g h (l := 1) (fun v => Φ (v 0)) (fun v => Ψ (v 0)) →
    (∀ x, M.mem x a → (M.mem x P ↔ Φ x)) → ∀ y, M.mem y b → (M.mem y Q ↔ Ψ y)

def Rj_at_d (X f : M.Domain) (Φ : M.Domain → Prop) (i : M.Domain) : Prop :=
  ∃ x, M.mem x X ∧ Rd_entry_d x i f ∧ Φ x

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable {sx : Spred_d I c X A R} {sy : Spred_d I e Y B S}
    {g h : Ru_kind M} (lang : Rj_lang_d k X Y j g h)
    {l m : Nat} {Φ Ψ Φ' Ψ' : (Fin l → M.Domain) → Prop}
include Z lang

theoremₛ Rj_def_d.number_l (ff : Rd_entry_d f f' j) {Φ Ψ : M.Domain → Prop}
    (test : Rj_def_d sx sy j g h (l := 1) (fun v => Φ (v 0)) (fun v => Ψ (v 0))) :
    Rj_def_d sx sy j g h (l := 1) (fun v => Rj_at_d X f Φ (v 0)) (fun v => Rj_at_d Y f' Ψ (v 0)) := by
  have edge : Rj_form_d sx sy (l := 3) (fun v => Rd_entry_d (v 1) (v 2) (v 0))
      (fun v => Rd_entry_d (v 1) (v 2) (v 0)) :=
    rj_delta_l Z sx sy lang.tx lang.ty (set! (f x i) ⟪⌜rd_entry0_m⌝ₚ(x,i,f)⟫)
      (rd_entry0_delta_l ..) (by closedₛ) (fun _ => rd_entry0_sat_l Z.1 ..)
  have key := (edge.bind_l ff).raise_l lang.ix lang.iy
  exact (key.and_l Z lang (test.rename_l (fun _ => 0))).ex_l

omit lang in
theoremₛ Rj_col_d.number_l (sub : M.MemberSubset a X) (inj : M.IsSetInjectionFromTo I f a d)
    {Φ : M.Domain → Prop} (col : Rj_col_d X D p t (Rj_at_d X f Φ)) (od : M.IsOrdinal d)
    (low : M.MemberSubset d X) (tab : Rth_at_d D d p T) :
    Rj_check_d a d f P T t ↔ ∀ x, M.mem x a → (M.mem x P ↔ Φ x) := by
  have read x i (xa : M.mem x a) (id : M.mem i d) (xi : Rd_entry_d x i f) :
      Rd_entry_d i t T ↔ Φ x := by
    refine (col _ _ od low tab i).trans ?_
    refine ⟨?_,fun h => ⟨id,x,sub _ xa,xi,h⟩⟩
    rintro ⟨_,y,_,yi,h⟩
    exact (inj.2 y x i yi xi) ▸ h
  constructor
  · intro check x xa
    haveₛ⟨i,id,xi⟩ := inj.1.2.2 _ xa
    exact (check x xa i id xi).trans (read x i xa id xi)
  exact fun cut x xa i id xi => (cut x xa).trans (read x i xa id xi).symm

theoremₛ Rth_lift_d.trace_l (hw : M.IsOmega ω) (cy : Rd_closed_d Y)
    (low : g.low X) (sub : h.low Y) (src : Ru_row_d k ω c X θ D g) (dst : Ru_row_d k ω e Y β E h)
    (lev : Rth_level_d k ω c X θ n D ρ) (lift : Rth_lift_d j D ρ E τ)
    (od : M.IsOrdinal d) (dr : M.mem d ρ) (dd : Rd_entry_d d d' j)
    (ab : Rd_entry_d a b j) (fx : M.mem f X) (inj : M.IsSetInjectionFromTo I f a d) :
    Rj_trace_d sx sy j g h a b := by
  have map := lang.map
  have fn := map.inject.1
  chaseₛ [fn] at f as ⟨f',_,ff⟩
  have od' : M.IsOrdinal d' := by
    transferₛ from od via map.delta using [dd,k,KP.ord0_delta_l] reading KP.ord0_sat_l
  have num := (co_inj0_iff_l k).mpr inj
  have num' : Co_inj0_d b d' f' := by
    transferₛ from num via map.delta using [ab,dd,ff,co_inj0_delta_l] reading co_inj0_sat_l
  intro Φ Ψ P Q PQ test cut
  haveₛ⟨p,q,t,pq,tt,left,right⟩ := (test.number_l Z lang ff).column_l Z hw lang cy low sub src dst
  haveₛ⟨T,U,srcT,tu,dstU⟩ := lift.tables_l lev fn dr dd pq
  have check := (left.number_l Z (lang.tx _ (fn.input_mem_of_pairMember ab)) inj od
    (lang.tx _ (fn.input_mem_of_pairMember dd)) srcT (P := P)).mpr cut
  refine (right.number_l Z (lang.ty _ (fn.output_mem_of_pairMember ab)) ((co_inj0_iff_l k).mp num')
    od' (lang.ty _ (fn.output_mem_of_pairMember dd)) dstU).mp ?_
  transferₛ from check via map.delta using [ab,dd,ff,PQ,tu,tt,rj_check_delta_l] reading rj_check_sat_l

end YesMetaZFC.SetTheory.InnerModel
