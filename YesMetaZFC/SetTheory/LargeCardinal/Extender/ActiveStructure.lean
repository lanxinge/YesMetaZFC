import YesMetaZFC.SetTheory.LargeCardinal.Extender.ActiveLanguage
import YesMetaZFC.SetTheory.LargeCardinal.Extender.NameActive

/-! # 在同一份名字上解释被动序列和带高度的活动行 -/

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

variable {N : Structure.{u}} {l₀ : Nat} {σ : Env N l₀} {D₀ : UnarySchema l₀} {G₀ : BinarySchema l₀}
    {name : N.Domain → M.Domain → Prop} {U ξ : M.Domain}
    (dst : Spred_d I c X Q S)
local_alias "J₀" => smdl_structure_l I (R := S) dst.1.2.1
variable (read : Iq_read_d (N := J₀) D₀ G₀ σ (fun p x => name p x.val))
local_alias "Def" => Iq_def_d (N := J₀) σ (fun p x => name p x.val)
include read

/-- 给定四元判据，拼成完整活动结构的边公式。两个结构沿用同一份名字。 -/
theoremₛ Eg_active_d.interpret_l (tx : M.TransitiveSet X) (cut : Ra_cut_d A X Q)
    (act : Eg_active_d ω A X d b χ β F U) (full : Spred_d I e X U R)
    (star : Def (fun y : Fin 4 → J₀.Domain =>
      Eg_star_d ω A A d b χ β F (y 0).val (y 1).val (y 2).val (y 3).val)) :
    ∃ G', Iq_read_d (N := smdl_structure_l I (R := R) full.1.2.1) D₀ G' σ
      (fun p x => name p x.val) := by
  have old : Def (fun y : Fin 2 → J₀.Domain => M.mem (y 0).val A) := by
    apply read.define_l (.mem .newest .newest) (by simp -implicitDefEqProofs [Definitional.Formula.FreeClosed])
    intro η
    exact (Formula.satisfies_mem_iff η .newest .newest).trans
      ((spred_read_l I k dst (η.bound 0).val (η.bound 0).val).1.trans
        ⟨fun h => (cut.1 _ h).2,cut.2 _ (η.bound 0).property⟩)
  have zero := Iq_read_d.tag_l k (name := name) (n := 2) dst tx read 0 1 0
  have one := Iq_read_d.tag_l k (name := name) (n := 2) dst tx read 1 1 0
  have record := Iq_read_d.quad_l k (name := name) (n := 6) dst tx read 4 3 2 1 0
  let order : Fin 4 → Fin 6 := fun i => [3,2,1,0].get i
  have quad := record.and_l (star.subst_l order)
  have marked := (((quad.some_l read).some_l read).some_l read).some_l read
  have both := ((zero.and_l old).some_l read).or_l ((one.and_l marked).some_l read)
  apply Iq_read_d.predicate_l k (name := name) dst full tx read
  apply both.congr_l
  intro y
  apply Iff.trans _ ((act (y 0).val).trans (and_iff_right (y 0).property)).symm
  constructor
  · rintro (⟨t,tg,ta⟩ | ⟨t,tg,i,h,a,x,tag,query⟩)
    · exact .inl ⟨t.val,t.property,tg,ta⟩
    · exact .inr ⟨t.val,t.property,tg,i.val,i.property,h.val,h.property,a.val,a.property,x.val,x.property,tag,query⟩
  · rintro (⟨t,tx,tg,ta⟩ | ⟨t,tx,tg,i,ix,h,hx,a,ax,x,xx,tag,query⟩)
    · exact .inl ⟨⟨t,tx⟩,tg,ta⟩
    · exact .inr ⟨⟨t,tx⟩,tg,⟨i,ix⟩,⟨h,hx⟩,⟨a,ax⟩,⟨x,xx⟩,tag,query⟩

end YesMetaZFC.SetTheory.LargeCardinal
