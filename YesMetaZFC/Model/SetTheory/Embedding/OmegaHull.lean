import YesMetaZFC.Model.SetTheory.Embedding.ElementaryTrace
import YesMetaZFC.SetTheory.FinitaryOmega
import YesMetaZFC.SetTheory.Card.CountablePower

/-! # 对可数列封闭的内部初等子结构

使用同一张 Skolem 图闭包，故在可数列封闭之外，所得子结构保留
对象模型中全部公式的真值。幂集界的特例无需给出额外的基数算术条件。
-/

namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
variable {ω μ ν X A c R P : M.Domain} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z

variable (hw : M.IsOmega ω) (model : Smdl_d I c X R)
    (lines : ∀ f, M.IsSetFunctionFromTo I f ω X → M.mem f X) (ax : M.MemberSubset A X)
include C hw model lines ax

theoremₛ selem_omega_hull_l (cm : M.IsCardinal I μ) (wm : M.mem ω μ)
    (count : Ca_count_bound_d I ω μ) (am : M.CardinalLessOrEqual I A μ) :
    ∃ H d S, Ssub_d I c d X R H S ∧ Selem_d I ω c d ∧ M.MemberSubset A H ∧
      M.CardinalLessOrEqual I H μ ∧ ∀ f, M.IsSetFunctionFromTo I f ω H → M.mem f H := by
  have low := cm.1.transitive ω wm
  have inf : M.IsInfiniteCardinal I ω μ := ⟨cm,ZF.exists_inclusionInjection Z I low⟩
  obtain_dep ⟨θ,ht⟩ := ZF.exists_hartogsNumber Z I ω
  have self := ZF.exists_inclusionInjection Z I (show M.MemberSubset ω ω from fun _ h => h)
  have wt := (ht.2 ω (hw.isOrdinal k)).mpr self
  have reg := ZFC.hartogs_regular_l I C hw ⟨ZF.omega_cardinal_l I Z hw,self⟩ ht
  have sub : M.MemberSubset θ μ := by
    rcases KP.ordinal_trichotomy_l k ht.1 cm.1 with rfl | lt | gt
    · exact fun _ h => h
    · exact cm.1.transitive θ lt
    · exact (ZF.cardinal_not_le_member_l I Z cm wm ((ht.2 μ cm.1).mp gt)).elim
  obtainₛ F,space := ⟪ω ⟶ μ⟫ using I
  obtain_dep ⟨u,L,S,T,D,K,g⟩ := ssk_exists_l I C hw c model.2.1
  obtain_dep ⟨r,ri⟩ := ZF.countable_product_l I Z hw (scode_countable_l I Z hw g.codes) self g.labels
  obtainₛ b,inc := ⟪ω ↪ μ⟫ using I via low
  obtain_dep ⟨H,ah,hx,hm,cl,closed⟩ := ZFC.fc_omega_hull_l I C hw inf space (count F space)
    lines ax am g.graph (ZF.exists_compositionInjection Z I ri inc) reg wt sub
  obtain_dep ⟨d,Q,hs,elem⟩ := selem_of_skolem_l I Z hw model g.codes hx
    (g.point_mem_l I Z hw model cl) (g.closed_l I hx cl)
  exact ⟨H,d,Q,hs,elem,ah,hm,closed⟩

theoremₛ selem_power_hull_l (inf : M.IsInfiniteCardinal I ω ν) (pow : M.IsPowerSetOf P ν)
    (ap : M.CardinalLessOrEqual I A P) :
    ∃ H d S, Ssub_d I c d X R H S ∧ Selem_d I ω c d ∧ M.MemberSubset A H ∧
      M.CardinalLessOrEqual I H P ∧ ∀ f, M.IsSetFunctionFromTo I f ω H → M.mem f H := by
  obtain_dep ⟨μ,⟨cm,eq⟩,vm,count⟩ := ZFC.count_bound_l I C hw inf pow
  have wm := ((ZF.omega_cardinal_l I Z hw).eq_or_mem_of_cardinalLessOrEqual Z I inf.1 inf.2).elim
    (fun e => e.symm ▸ vm) (cm.1.transitive ν vm ω)
  obtain_dep ⟨_,rev⟩ := eq.symm Z I
  obtain_dep ⟨_,inc⟩ := ap
  obtain_dep ⟨H,d,S,hs,elem,ah,⟨_,hm⟩,closed⟩ := selem_omega_hull_l I C hw model lines ax cm wm
    count (ZF.exists_compositionInjection Z I inc rev.1)
  obtain_dep ⟨_,bij⟩ := eq
  exact ⟨H,d,S,hs,elem,ah,ZF.exists_compositionInjection Z I hm bij.1,closed⟩

end YesMetaZFC.SetTheory.Internal
