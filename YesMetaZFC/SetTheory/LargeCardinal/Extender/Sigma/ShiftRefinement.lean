import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.ShiftPullback

/-! # 正次数移位与支撑加细交换
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S d d' f g P P' x y a b r δ A n z t : M.Domain}
variable {h H q p u v w m u' B L s T H' b' π L' K t' l : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable {g h : Ru_kind M}
variable (shift : Ej_map_d k ω c X A R d H P e Y B S δ H' P' d' π g h)
include Z shift

/-- 放到共同支撑后，源代表的同一公式在新支撑恰好读出目标名字。
这里只移动支撑及位置，绝不对可能在 X 外的代表函数本身取 π 像。 -/
theoremₛ Ej_move_d.refine_l (ne : ∃ x, M.mem x d)
    (fs : Fn0_d L L' s) (np : Eg_word_d ω P d L X p) (move : Ej_move_d shift L L' s p q)
    (nw : M.mem n ω) (hu : Co_inj0_d n L u) (cov : Ew_covers_d p u)
    (rep : Ew_rep_d d L P X p n u z) (uu : Cp0_d n L L' u s u') :
    ∃ Ψ : M.Domain → M.Domain → Prop,
      Rj_def_d shift.src.model shift.dst.model π g h (l := 2)
        (fun v => Rd_entry_d (v 0) (v 1) z) (fun v => Ψ (v 0) (v 1)) ∧
      ∀ w, Fn0_d L' δ w → ∀ t, Cp0_d n L' δ u' w t →
        ∀ y, M.mem y Y → (Ψ t y ↔ Ew_value_d δ L' q w y) := by
  haveₛ⟨m,a,f,b,v,T,pt,qt,ab,sp,⟨Φ,test,read⟩⟩ := move
  haveₛ⟨_,_,_,tag,mw,ha,_,_⟩ := id np
  obtain ⟨rfl,rfl,rfl⟩ := pt.unique_l tag
  haveₛ⟨r,fr,proj⟩ := (cov m a f pt).map_l Z ha.1 hu
  have both := shift.pull_l Z mw nw fr test (Φ := fun t y => Rd_entry_d t y f)
  haveₛ⟨b',proj'⟩ := cp0_exists_l k fr uu.1
  obtain rfl := cp0_unique_l Z.1 ha.1 fs ab (Cp0_d.assoc_l hu.1 fr proj fs uu proj')
  have src := (shift.src.source_l Z).1
  haveₛ⟨_,_,_,_,tt,_,sub⟩ := shift.spaces_l Z mw sp
  have small t (tT : M.mem t T) :=
    shift.lang.ty _ (shift.lang.map.inject.1.output_mem_of_pairMember tt) t (sub _ tT)
  refine ⟨Ej_at_d m n d' Y r Φ,both.congr_l (fun _ _ =>
    (rep.pull_l Z src ne np pt mw ha.1 hu fr proj).symm) (fun _ _ => Iff.rfl),?_⟩
  intro w fw t ct y yy
  rw [Ew_value_d.read_l qt]
  have ft := ct.1.mono_target_l shift.sub
  constructor
  · rintro ⟨l,_,⟨_,cl⟩,hit⟩
    have low := cl.retarget_l ct.1
    exact ⟨l,Cp0_d.assoc_l uu.1 fr proj' fw ct low,(read _ ((sp l).mpr low.1) y yy).mpr hit⟩
  rintro ⟨l,cl,ly⟩
  haveₛ⟨t',pull⟩ := cp0_exists_l k fr ct.1
  obtain rfl := cp0_unique_l Z.1 proj'.1 fw cl (Cp0_d.assoc_l uu.1 fr proj' fw ct pull)
  have lt := (sp l).mpr pull.1
  exact ⟨l,small l lt,⟨ft,pull.retarget_l ft⟩,(read _ lt _ yy).mp ly⟩

end YesMetaZFC.SetTheory.LargeCardinal
