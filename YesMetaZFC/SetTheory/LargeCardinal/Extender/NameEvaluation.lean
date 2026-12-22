import YesMetaZFC.SetTheory.LargeCardinal.Extender.GeneratedFragment
import YesMetaZFC.SetTheory.LargeCardinal.Extender.GeneratedNames

/-! # 用低片段判定名字落入给定集合的像

低片段 R 只保留 χ 以下支撑和 V 中的测试，不要求 R 本身属于 V。
已知 y = j(f)(q)，取 f 对 x 的逆像 P，就可用 (q,P) ∈ R 判定 y ∈ j(x)。
这里 y 自己可以是含高坐标的支撑。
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

include Z in
theoremₛ eg_piece_exists_l (hw : M.IsOmega ω) (χ F T : M.Domain) :
    ∃ R, Eg_piece_d ω χ F T R := by
  obtain_dep ⟨H,fin⟩ := KP.fseq_space_exists_l k (ZF.exists_powerSet Z) hw χ
  letₛ R := ⟪p ∈ (H × T as B) |
    ∃ n ∈ ω, ∃ a, Co_inj0_d(n,χ,a) ∧ ∃ x ∈ T, kpair0_sat_l(p,a,x) ∧ Eg_hit_d(F,a,x)⟫ using I with read
  refine ⟨R,fun p => (read p).trans ⟨And.right,fun h => ⟨?_,h⟩⟩⟩
  obtain_dep ⟨n,nw,a,inj,x,xt,tag,_⟩ := h
  exact (hB p).mpr ⟨a,(fin a).mpr ⟨n,nw,fn0_function_l k inj.1⟩,x,xt,tag⟩

theoremₛ Eg_piece_d.entry_l (l : M.Models KP) (piece : Eg_piece_d ω χ F V R)
    (nw : M.mem n ω) (inj : Co_inj0_d n χ q) (xv : M.mem x V) :
    Rd_entry_d q x R ↔ Eg_hit_d F q x := by
  constructor
  · rintro ⟨p,qx,pr⟩
    obtain_dep ⟨_,_,a,_,u,_,au,hit⟩ := (piece p).mp pr
    chaseₛ
  · intro hit
    obtain_dep ⟨p,tag⟩ := (kp_pair_l l).total q x
    exact ⟨p,tag,(piece p).mpr ⟨n,nw,q,inj,x,xv,tag,hit⟩⟩

set_predicate Eg_inv_at_d / eg_inv_at_m (C f x s) in M :=
  ⟪∃ z ∈ C, rd_entry0_sat_l(s,z,f) ∧ z ∈ x⟫

set_predicate Eg_inverse_d / eg_inverse_m (D C f x P) in M :=
  ⟪P ⊆ D ∧ ∀ s ∈ D, s ∈ P ↔ Eg_inv_at_d(C,f,x,s)⟫

theoremₛ eg_inverse_delta_l {l} (D C f x P : Term l) :
    (eg_inverse_m D C f x P).IsDelta0 :=
  .conj (.atom ..) (.forallMem _ (.iff (.mem ..)
    (.existsMem _ (.conj (rd_entry0_delta_l ..) (.mem ..)))))

variable (emb : Ra_delta_map_d k X Y j) (trace : Eg_trace_d ω d L X j F)
    (cl : M.MemberSubset χ L) (piece : Eg_piece_d ω χ F V R)
include emb trace cl piece

/-- 给定一个片段内的合法测试，用同一条嵌入的实际像读出真值。 -/
theoremₛ Eg_piece_d.test_l (nw : M.mem n ω) (inj : Co_inj0_d n χ q)
    (xv : M.mem x V) (arity : Eg_arity_d d n x) (xx : Rd_entry_d x y j) :
    Rd_entry_d q x R ↔ M.mem q y := by
  have wide : Co_inj0_d n L q := (co_inj0_iff_l k).mpr
    ⟨fn0_function_l k (inj.1.mono_target_l cl),((co_inj0_iff_l k).mp inj).2⟩
  apply (piece.entry_l k nw inj xv).trans
  apply (trace n nw q wide x (emb.inject.1.input_mem_of_pairMember xx)).trans
  exact ⟨fun ⟨_,z,xz,qz⟩ => emb.inject.1.1.2 x z y xz xx ▸ qz,fun h => ⟨arity,y,xx,h⟩⟩

theoremₛ Eg_name_d.inverse_l (hw : M.IsOmega ω) (ob : M.IsOrdinal b)
    (lv : InnerModel.Ja_value_d A b V) (dv : M.mem d V) (vx : M.MemberSubset V X)
    (cv : M.mem C V) (name : Eg_name_d ω V d χ C n q f) (val : Ee_value_d j q f y)
    (xv : M.mem x V) (xx : Rd_entry_d x z j) :
    ∃ D P, M.mem D V ∧ Ep_space_d d n D ∧ M.mem P V ∧ Eg_inverse_d D C f x P ∧
      (M.mem y z ↔ Rd_entry_d q P R) := by
  obtain_dep ⟨nω,inj,fv,fun'⟩ := name
  obtain_dep ⟨D,Dv,space⟩ := ja_finite_space_l Z hw ob lv dv nω
  have sp : Ep_space_d d n D := fun s => (space s).trans ⟨fn0_of_function_l k,fn0_function_l k⟩
  let φ : Delta0UnarySchema 3 := {
    code := closedₛ eg_inv_at_m (.bound 1) (.bound 2) (.bound 3) .newest
    delta0 := deltaₛ .existsMem _ (.conj (rd_entry0_delta_l ..) (.mem ..)) }
  let ρ : Env M 3 := ⟨fun i => [C,f,x].get i,fun _ => X⟩
  have sat s : φ.toUnarySchema.denote ρ s ↔ Eg_inv_at_d C f x s := readₛ eg_inv_at_sat_l Z.1 ..
  obtain_dep ⟨P,pv,read⟩ := ja_separation_l Z ob lv Dv φ ρ
    (Fin.cases cv (Fin.cases fv (Fin.cases xv (fun i => i.elim0))))
  have inv : Eg_inverse_d D C f x P := ⟨fun s h => ((read s).mp h).1,
    fun s sd => (read s).trans ((and_iff_right sd).trans (sat s))⟩
  obtain_dep ⟨P',_,pp⟩ := emb.inject.1.2.2 P (vx P pv)
  obtain_dep ⟨D',_,dd⟩ := emb.inject.1.2.2 D (vx D Dv)
  obtain_dep ⟨C',_,cc⟩ := emb.inject.1.2.2 C (vx C cv)
  obtain_dep ⟨g,fg,qy⟩ := val
  have fn := fun'.at_l Z.1 sp
  have fn' : Fn0_d D' C' g := by
    transferₛ from fn via emb.delta using [dd,cc,fg,fn0_delta_l] reading fn0_sat_l
  have dst : Eg_inverse_d D' C' g z P' := by
    transferₛ from inv via emb.delta using [dd,cc,fg,xx,pp,eg_inverse_delta_l] reading eg_inverse_sat_l
  have arity : Eg_arity_d d n P := fun s h => (sp s).mp (inv.1 s h)
  refine ⟨D,P,Dv,sp,pv,inv,?_⟩
  apply Iff.trans _ (piece.test_l Z emb trace cl nω inj pv arity pp).symm
  apply Iff.trans _ (dst.2 q (fn'.bound_l qy).1).symm
  exact ⟨fun h => ⟨y,(fn'.bound_l qy).2,qy,h⟩,
    fun ⟨u,_,qu,h⟩ => (fn0_function_l k fn').1.2 q u y qu qy ▸ h⟩

end YesMetaZFC.SetTheory.LargeCardinal
