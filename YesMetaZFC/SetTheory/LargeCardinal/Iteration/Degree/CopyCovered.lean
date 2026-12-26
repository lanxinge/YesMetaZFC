import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Degree.CopyTrace

/-! # 极限和填充处的复制真表 -/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S f g P i x a b r A V t h H : M.Domain}
variable {D F p u α β m E B L Q s T U W G N ρ σ π : M.Domain}
variable {θ O C τ v q y l : M.Domain}
variable {D₀ E₀ G' N' O' P' Q₀ R₀ S₀ T' W₀ c₀ e₀ i' p₀ q₀ x₀ y₀ α' β₀ : M.Domain}
variable {θ₀ ρ₀ σ₀ : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (hw : M.IsOmega ω)
    (one : Ili_tree_d k ω α T O G P) (two : Ili_tree_d k ω α' T' O' G' P')
    (src : Ilc_path_d k ω m T N O G P i) (dst : Ilc_path_d k ω m T' N' O' G' P' i')
    (raw : Ilc_raw_d k N O G N' O' G' L)
    (small : Ilc_small_d k O P O' P' N L)
include Z hw one two src dst raw small

/-- 在旧代表覆盖的站，把查询界、参数和整表同时拉回一个旧站。
目标只需有对应的来箭头，既不要求它也是极限站，也不要求两边的站号相同。 -/
theoremₛ Ilc_raw_d.covered_l (rn : M.mem r N) (ir : M.mem i r)
    (cover : Itp_covered_d T N O G r)
    (before : ∀ t, M.mem t N → M.mem t r → Ilc_good_d k ω O P O' P' L m t) :
    Ilc_good_d k ω O P O' P' L m r := by
  intro s τ edge X A c R θ a Y B e S β b D ρ E σ lev out x y p q Q W xy pq qw hit
  have sn := raw.index rn edge
  have fn := (small rn edge a b).inject.1
  haveₛ⟨H,pre⟩ := one.prefix_l Z N r
  have sys := one.limit_l Z pre a (src.inside_l Z one rn) cover
  haveₛ⟨_,_,_,_,_,start⟩ := one.view_l Z (src.inside_l Z one src.start)
  haveₛ⟨f,first⟩ := one.graph.map_l Z (src.below _ rn)
  have leg := one.leg_l Z pre a start ((pre _ _).mpr ⟨src.start,ir,first⟩)
  haveₛ⟨t,U,C,g,_,x₀,p₀,Q₀,earlier,_,xx,pp,qq⟩ := sys.triple_l Z leg
    (fn.input_mem_of_pairMember xy) (fn.input_mem_of_pairMember pq) (fn.input_mem_of_pairMember qw)
  haveₛ⟨tn,tr,step⟩ := (pre _ _).mp earlier.1
  haveₛ⟨v,π,link⟩ := raw.total _ tn
  have vn := raw.index tn link
  haveₛ⟨h,step',comm⟩ := raw.squares tn rn link edge step
  haveₛ⟨c₀,R₀,θ₀,left⟩ := one.node_l Z pre a earlier
  haveₛ⟨V,F,e₀,S₀,β₀,right⟩ := two.view_l Z (dst.inside_l Z two vn)
  have ot := (one.data_l Z (src.inside_l Z one tn) left).2.2.2
  have ov := (two.data_l Z (dst.inside_l Z two vn) right).2.2.2
  haveₛ⟨D₀,ρ₀,l⟩ := rth_level_exists_l Z hw ot c₀ U m lev.unfold_l.1
  haveₛ⟨E₀,σ₀,u⟩ := rth_level_exists_l Z hw ov e₀ V m lev.unfold_l.1
  have low := (one.arrow_l Z hw left a step).mp (src.station _ rn _ tn _ step)
  have high := (two.arrow_l Z hw right b step').mp (dst.station _ sn _ vn _ step')
  have fj := (one.map_l Z left a step).inject
  have fk := (two.map_l Z right b step').inject
  have old := ((low (.inr rfl) l lev).move.low_iff_l Z l lev fj xx pp qq).mpr hit
  have source := (small tn link left right).inject.1
  haveₛ⟨y₀,_,xx'⟩ := source.2.2 _ (fj.1.input_mem_of_pairMember xx)
  haveₛ⟨q₀,_,pp'⟩ := source.2.2 _ (fj.1.input_mem_of_pairMember pp)
  haveₛ⟨W₀,_,qq'⟩ := source.2.2 _ (fj.1.input_mem_of_pairMember qq)
  have lifted := before t tn tr _ _ link _ _ _ _ _ left _ _ _ _ _ right _ _ _ _ l u
    _ _ _ _ _ _ xx' pp' qq' old
  exact ((high (.inr rfl) u out).move.low_iff_l Z u out fk
    (comm _ _ _ _ xx xx' xy) (comm _ _ _ _ pp pp' pq) (comm _ _ _ _ qq qq' qw)).mp lifted

end YesMetaZFC.SetTheory.LargeCardinal
