import YesMetaZFC.SetTheory.LargeCardinal.Extender.FragmentPredicate
import YesMetaZFC.SetTheory.LargeCardinal.Extender.FragmentReading
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateLayerReading

/-! # 由原活动询问恢复带高度的片段谓词

先在原载体中找出两段指定高度的 Jensen 层，再在第二段中搜索
第一段的完整片段。最后一次询问直接使用原支撑，不在片段上截断。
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

variable (l₀ : M.Models KP) in
private set_predicate Eg_window_d / eg_window_m (ω d P Q T b ξ γ a x) in M using l₀,l₀.1 :=
  ⟪d ∈ ξ ∧ ξ ∈ b ∧ KP.ord0_sat_l(γ) ∧ P ∈ Q ∧ x ∈ T ∧ Eg_valid_d(ω,d,γ,a,x)⟫

private theoremₛ eg_window_delta_l {l₀} (ω d P Q T b ξ γ a x : Term l₀) :
    (eg_window_m ω d P Q T b ξ γ a x).IsDelta0 :=
  .conj (.mem ..) (.conj (.mem ..) (.conj (KP.ord0_delta_l ..) (.conj (.mem ..)
    (.conj (.mem ..) (.existsMem _ (.conj (co_inj0_delta_l ..) (.forallMem _ (fn0_delta_l ..))))))))

variable (dst : Spred_d I c X Q S)
local_alias "U" => smdl_structure_l I (R := S) dst.1.2.1
variable (ob : M.IsOrdinal β) (lx : InnerModel.Ja_value_d A β X) (ht : Ra_height_d β X)
include ob lx ht

private theoremₛ eg_star_window_l (ω d χ F : M.Domain) (b i h a x : U.Domain) :
    Eg_star_d ω A A d b.val χ β F i.val h.val a.val x.val ↔ ∃ T H P : U.Domain,
      Eg_window_d ω d P.val H.val T.val b.val i.val h.val a.val x.val ∧
      Ra_layer_d A i.val T.val ∧ Ra_layer_d A h.val H.val ∧ Eg_piece_d ω χ F T.val P.val ∧
      Eg_valid_d ω d β a.val x.val ∧ Eg_hit_d F a.val x.val := by
  constructor
  · rintro ⟨di,ib,hb,T,H,P,lt,lh,piece,ph,xt,⟨n,nw,inj,ar⟩,hit⟩
    have big : Ra_layer_d A β X := ⟨β,ob,lx,ht⟩
    have hx := lh.mem_l Z big hb
    have oi : M.IsOrdinal i.val := by
      obtain_dep ⟨r,or',lr,part⟩ := lt
      exact (part.nonempty_limit_l Z or' lr xt).1
    have tx := lt.mem_l Z big ((ht i.val).mpr ⟨i.property,oi⟩)
    exact ⟨⟨T,tx⟩,⟨H,hx⟩,⟨P,ja_value_trans_l K lx _ hx _ ph⟩,
      ⟨di,ib,ob.mem hb,ph,xt,n,nw,inj,ar⟩,lt,lh,piece,
      ⟨n,nw,eg_support_mono_l k inj (ob.transitive _ hb),ar⟩,hit⟩
  · rintro ⟨T,H,P,⟨di,ib,oh,ph,xt,valid⟩,lt,lh,piece,_,hit⟩
    exact ⟨di,ib,(ht h.val).mpr ⟨h.property,oh⟩,T.val,H.val,P.val,lt,lh,piece,ph,xt,valid,hit⟩

variable {N : Structure.{u}} {l₀ : Nat} {σ : Env N l₀} {D₀ : UnarySchema l₀} {G₀ : BinarySchema l₀}
    {name : N.Domain → M.Domain → Prop}
    (read : Iq_read_d (N := U) D₀ G₀ σ (fun p x => name p x.val))
local_alias "Def" => Iq_def_d (N := U) σ (fun p x => name p x.val)
include read

/-- 参数 b 作为第一个变元，后面依次是 ξ、γ、a、x。 -/
theoremₛ eg_star_def_l (hw : M.IsOmega ω) (cut : Ra_cut_d A X Q)
    (wx : M.mem ω X) (dx : M.mem d X) (cc : M.mem χ X) (cb : M.mem χ β)
    (trace : Eg_trace_d ω d β X j F) {i₀ i₁ i₂ : Fin l₀}
    (iw : name (σ.bound i₀) ω) (id' : name (σ.bound i₁) d) (ic : name (σ.bound i₂) χ)
    (active : Def (fun y : Fin 2 → U.Domain =>
      Eg_valid_d ω d β (y 0).val (y 1).val ∧ Eg_hit_d F (y 0).val (y 1).val)) :
    Def (fun y : Fin 5 → U.Domain =>
      Eg_star_d ω A A d (y 0).val χ β F (y 1).val (y 2).val (y 3).val (y 4).val) := by
  have tx := ja_value_trans_l K lx
  have layer := ja_layer_def_l Z (name := name) dst ob lx cut read
  have piece := eg_piece_def_l Z (name := name) dst hw tx (ja_value_closed_l K ob lx).1 cc
    (ob.transitive χ cb) trace read wx iw ic active
  let φ : Formula 1 10 := eg_window_m (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)
    (.bound 5) (.bound 6) (.bound 7) (.bound 8) (.bound 9)
  have closed : φ.FreeClosed := by simp -implicitDefEqProofs [φ]
  have win : Def (fun y : Fin 10 → U.Domain =>
      Eg_window_d (y 0).val (y 1).val (y 2).val (y 3).val (y 4).val
        (y 5).val (y 6).val (y 7).val (y 8).val (y 9).val) := by
    apply read.define_l (pr_base_m φ) (pr_base_closed_l φ closed)
    intro η
    apply (pr_base_sat_l I k dst tx η φ (eg_window_delta_l ..)).trans
    exact eg_window_sat_l k ..
  -- 剩余八个位置按 P、H、T、b、ξ、γ、a、x 排列。
  have guard := (win.at_l i₀ (z := ⟨ω,wx⟩) iw).at_l i₁ (z := ⟨d,dx⟩) id'
  let pair (i j : Fin 8) : Fin 2 → Fin 8 := Fin.cases i (fun _ => j)
  have data := guard.and_l ((layer.subst_l (pair 4 2)).and_l ((layer.subst_l (pair 5 1)).and_l
    ((piece.subst_l (pair 2 0)).and_l (active.subst_l (pair 6 7)))))
  apply (((data.some_l read).some_l read).some_l read).congr_l
  intro y
  exact (eg_star_window_l Z dst ob lx ht ω d χ F (y 0) (y 1) (y 2) (y 3) (y 4)).symm

end YesMetaZFC.SetTheory.LargeCardinal
