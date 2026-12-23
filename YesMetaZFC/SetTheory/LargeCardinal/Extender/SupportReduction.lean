import YesMetaZFC.SetTheory.LargeCardinal.Extender.SupportInterpretation
import YesMetaZFC.SetTheory.LargeCardinal.Extender.SupportDifference

/-! # 低层名字的前驱仍有低层代表

先在低层截取代表函数与 dⁿ × C 的交，再把截得的部分图补成全函数。
只要每张代表图对低层可截，这一步就同时适用于内部函数和可定义函数。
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
variable {α β η χ μ m u' v' w' E E' B B' C J L Q s T c' r : M.Domain}
variable {U W G N ξ ζ Q' Y' T' X' V' W' H' U' A' a' b' x' y' i' m' n' k' : M.Domain}
variable {ρ σ τ γ₀ Y₀ S₀ W₀ D₀ U₀ A₀ X₀ V₀ H₀ d₀ b₀ j₀ : M.Domain}
variable {π κ ν θ τ' h' L' N' ι G' T₀ α' δ' C' R' p' q' : M.Domain}
variable {E₀ q₀ r₀ t₀ t₁ y₀ y₁ z₀ z₁ x₀ x₁ p₀ p₁ q₁ C₀ C₁ r₁ e₀ e₁ G₀ G₁ J₀ J₁ : M.Domain}

include Z in
/-- 零次代表在同幂集的低层上可截。 -/
theoremₛ _root_.YesMetaZFC.SetTheory.InnerModel.Ra_agree_d.sections_l (agree : Ra_agree_d d V X) (cv : Rd_closed_d V)
    (cx : Rd_closed_d X) (f : M.Domain) (fx : M.mem f X) : Ra_closed_d f V := by
  refine ⟨cv,fun B bv T cut => agree.subset_l k cv cx bv ?_ (fun _ h => (cut.1 _ h).1)⟩
  have bx := agree.sub _ bv
  haveₛ⟨D,dx,diff⟩ := cx.exists_l k .diff bx fx bx
  refine cx .diff B D B bx dx bx T (fun p => ?_)
  change M.mem p T ↔ M.mem p B ∧ ¬ M.mem p D
  rw [ra_cut_iff_l.mp cut,diff]
  exact ⟨fun h => ⟨h.1,fun a => a.2 h.2⟩,fun h => ⟨h.1,Classical.byContradiction fun a => h.2 ⟨h.1,a⟩⟩⟩

variable (low : Eg_source_d ω d V) (section' : ∀ f, M.mem f A → Ra_closed_d f V)
    (base : Ew_source_d k ω d ζ H F)
include low section' base

theoremₛ Eg_word_d.reduce_l (np : Eg_word_d ω A d ζ X p) (cv : M.mem C V)
    (large : Ew_big_d ω d ζ F (fun e => ∀ x, Ew_value_d d ζ p e x → M.mem x C)) :
    ∃ q, Eg_word_d ω V d ζ V q ∧ Ew_cmp_d true ω d ζ F p q := by
  haveₛ⟨e,fe,hit⟩ := large.point_l Z base
  haveₛ⟨x,_,px,_⟩ := np.value_l k fe
  haveₛ⟨n,a,f,pt,nw,inj,fx,fun'⟩ := np
  haveₛ⟨D,dv,sp⟩ := low.space n nw
  haveₛ⟨B,bv,prod⟩ := ja_prod_l k low.closed dv cv
  haveₛ⟨r,cut⟩ := ra_cut_exists_l k f B
  have rv := (section' _ fx).2 _ bv _ cut
  have fn := (fn0_function_l k (fun'.at_l Z.1 sp)).1
  have sub {t y} (ty : Rd_entry_d t y r) : Rd_entry_d t y f := by
    obtain ⟨s,ts,sr⟩ := ty
    exact ⟨s,ts,(cut.1 _ sr).2⟩
  have fr : M.IsSetFunction I r := ⟨fun s sr => fn.1 _ (cut.1 _ sr).2,
    fun _ _ _ a b => fn.2 _ _ _ (sub a) (sub b)⟩
  haveₛ⟨g,gv,gn,keep⟩ := low.retarget_l Z nw sp cv ⟨x,hit x px⟩ rv fr
  haveₛ⟨q,qt⟩ := pc_triple_exists_l k n a g
  have nq : Eg_word_d ω V d ζ V q :=
    ⟨n,a,g,qt,nw,inj,gv,D,sp,gn.mono_target_l (low.transitive _ cv)⟩
  refine ⟨q,nq,(ew_cmp_iff_l true).mpr (large.mono_l fun u hu h y z py qz => ?_)⟩
  haveₛ⟨t,ct,ty⟩ := (Ew_value_d.read_l pt).mp py
  have td := (sp t).mpr ct.1
  have yc := h y py
  haveₛ⟨s,tag,sf⟩ := ty
  have sr := cut.2 s ((prod s).mpr ⟨t,td,y,yc,tag⟩) sf
  exact nq.unique_l k hu ((Ew_value_d.read_l qt).mpr
    ⟨t,ct,keep t td y yc ⟨s,tag,sr⟩⟩) qz

theoremₛ Eg_word_d.below_l (lv : InnerModel.Ja_value_d P b V) (np) (nq : Eg_word_d ω V d ζ V q)
    (pq : Ew_cmp_d false ω d ζ F p q) :
    ∃ r, Eg_word_d ω V d ζ V r ∧ Ew_cmp_d true ω d ζ F p r := by
  haveₛ⟨n,a,f,tag,name⟩ := nq
  haveₛ⟨C,cv,tc,fc⟩ := ja_transitive_enclosure_l Z lv name.2.2.1
  refine np.reduce_l Z low section' base cv (((ew_cmp_iff_l false).mp pq).mono_l ?_)
  intro e fe h x px
  haveₛ⟨t,ct⟩ := cp0_exists_l k name.2.1.1 fe
  haveₛ⟨D,sp,fn⟩ := (name.bound_l tc fc).2.2.2
  chaseₛ [fn, ((sp t).mpr ct.1)] at t as ⟨y,yc,ty⟩
  exact tc _ yc _ (h x y px ((Ew_value_d.read_l tag).mpr ⟨t,ct,ty⟩))

end YesMetaZFC.SetTheory.LargeCardinal
