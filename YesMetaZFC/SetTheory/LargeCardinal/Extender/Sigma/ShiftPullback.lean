import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.ShiftMap

/-! # 支撑投影的共同公式
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S d d' f g P P' i x y a b r δ A n z : M.Domain}
variable {t h H D p u v w m B L T H' π K l : M.Domain}

/-- 用位置函数 r 读出较小支撑的实参，再在它上面求值。 -/
def Ej_at_d (m n d X r : M.Domain) (Φ : M.Domain → M.Domain → Prop) (t y : M.Domain) : Prop :=
  ∃ v, M.mem v X ∧ (Fn0_d n d t ∧ Cp0_d m n d r t v) ∧ Φ v y

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable {g h : Ru_kind M}
variable (shift : Ej_map_d k ω c X A R d H P e Y B S δ H' P' d' π g h)
include Z shift

/-- 位置函数只在两个有限序数间作用，因而被图固定。
两边支撑的实际坐标可以完全不同。 -/
theoremₛ Ej_map_d.pull_l (mw : M.mem m ω) (nw : M.mem n ω) (fr : Fn0_d m n r)
    {Φ Ψ : M.Domain → M.Domain → Prop}
    (body : Rj_def_d shift.src.model shift.dst.model π g h (l := 2)
      (fun v => Φ (v 0) (v 1)) (fun v => Ψ (v 0) (v 1))) :
    Rj_def_d shift.src.model shift.dst.model π g h (l := 2)
      (fun v => Ej_at_d m n d X r Φ (v 0) (v 1)) (fun v => Ej_at_d m n d' Y r Ψ (v 0) (v 1)) := by
  have lang := shift.lang
  have hw := shift.src.omega
  have dx := lang.map.inject.1.input_mem_of_pairMember shift.bound
  have wx := lang.cx.naturals_l Z hw dx
  have rx := rd_finite_seq_mem_l Z hw lang.cx dx mw
    (fn0_function_l k (fr.mono_target_l (lang.tx _ (wx n nw))))
  haveₛ rr := lang.map.positions_l via [lang.tx]
  have mm := lang.map.natural_l Z hw lang.tx mw (wx m mw)
  have nn := lang.map.natural_l Z hw lang.tx nw (wx n nw)
  let test := fun v : Fin 7 → M.Domain =>
    Fn0_d (v 1) (v 2) (v 5) ∧ Cp0_d (v 0) (v 1) (v 2) (v 3) (v 5) (v 4)
  have guard' : Rj_form_d shift.src.model shift.dst.model test test :=
    rj_delta_l Z shift.src.model shift.dst.model lang.tx lang.ty
      (set! (m n d r v t _) ⟪⌜fn0_m⌝ₚ(n,d,t) ∧ ⌜cp0_m⌝ₚ(m,n,d,r,t,v)⟫)
      (.conj (fn0_delta_l ..) (cp0_delta_l ..)) (by closedₛ)
      (fun _ => (Formula.satisfies_conj_iff ..).trans (and_congr (fn0_sat_l Z.1 ..) (cp0_sat_l Z.1 ..)))
  have sizes := (guard'.bind_l mm).put_l Z lang.tx lang.ty lang.cx lang.map nn
  have domain := sizes.put_l Z lang.tx lang.ty lang.cx lang.map shift.bound
  have proj := (domain.put_l Z lang.tx lang.ty lang.cx lang.map rr).raise_l lang.ix lang.iy
  exact (proj.and_l Z lang (body.rename_l (fun i => ([0,2] : List (Fin 3)).get i))).ex_l

omit shift in
/-- 共同支撑上的任意一个代表，逐点等于原函数沿位置函数的复合。 -/
theoremₛ Ew_rep_d.pull_l (src : Eg_source_d ω d X) (ne : ∃ x, M.mem x d)
    (np : Eg_word_d ω P d L X p) (pt : Rd_triple_d p m a f)
    (mw : M.mem m ω) (ha : Fn0_d m L a) (hc : Co_inj0_d n L u)
    (fr : Fn0_d m n r) (proj : Cp0_d m n L r u a) (rep : Ew_rep_d d L P X p n u b) :
    Rd_entry_d t y b ↔ Ej_at_d m n d X r (fun v z => Rd_entry_d v z f) t y := by
  haveₛ⟨D,dx,sp⟩ := src.space _ mw
  constructor
  · intro ty
    haveₛ⟨T,sq,fn⟩ := rep.2.1
    have ft := (sq _).mp (fn.bound_l ty).1
    haveₛ⟨w,fw,cw⟩ := ew_extend_l Z ne hc ft
    haveₛ⟨z,cz,zy⟩ := (Ew_value_d.read_l pt).mp (rep.2.2 _ fw _ cw _ ty)
    haveₛ⟨v,pv⟩ := cp0_exists_l k fr ft
    obtain rfl := cp0_unique_l Z.1 ha fw (Cp0_d.assoc_l hc.1 fr proj fw cw pv) cz
    exact ⟨v,src.transitive _ dx _ ((sp v).mpr pv.1),⟨ft,pv⟩,zy⟩
  rintro ⟨v,_,⟨ft,pv⟩,vy⟩
  haveₛ⟨w,fw,cw⟩ := ew_extend_l Z ne hc ft
  exact (rep.read_l Z np fw cw).mp ((Ew_value_d.read_l pt).mpr
    ⟨v,Cp0_d.assoc_l hc.1 fr proj fw cw pv,vy⟩)

end YesMetaZFC.SetTheory.LargeCardinal
