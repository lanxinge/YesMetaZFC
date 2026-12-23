import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.StageCofinalPositions
import YesMetaZFC.SetTheory.LargeCardinal.Extender.GeneratorGap
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFixedOrder
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.StageInitial

/-! # 小界理论的短截面恢复
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c R S j d f f' g P P' i x y a b δ A V n z : M.Domain}
variable {h H D F q p α β η m E B J L Q T U W G W' a' x' ρ : M.Domain}
variable {τ θ C' p' K C : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable {kind : Ru_kind M}
variable (act : Eu_action_d k ω c X B R d H P L F G Q Y J b U S j kind)
include Z act
variable (top : Ru_top_d k ω c X θ d n A ρ kind)
include top
variable (dst : Rth_level_d k ω b Y β n E τ) (keep : Eu_preserve_d ω d L F J A θ E)
    (img : Ra_image_union_d j ρ τ)
    (aa : Rd_entry_d a a' j) (pp : Rd_entry_d p p' j)
    (src : Rth_positive_d k ω c X A ρ a p W) (tab : Rth_positive_d k ω b Y E τ a' p' T)
include dst keep img aa pp src tab

variable (hx : M.mem h X) (gen : Rp_gen_d ω ρ act.quot.source.model kind h)
include hx gen

/-- 小界的先后关系若在源层中，像表有多余条目时就可用 d 列截出准确理论。
列由代表的实际值索引，故不要求像中的先后关系在外部良基。 -/
theoremₛ Eu_action_d.short_cut_l (ar : M.mem a ρ) (ww : Rd_entry_d W W' j)
    (le : M.mem C X)
    (before : ∀ x y, M.mem x W → M.mem y W →
      (Rd_entry_d x y C ↔ Rst_lt_d k ω act.quot.source.model A ρ kind h a p x y)) :
    T = W' ∨ ∃ f f', Rd_entry_d f f' j ∧ ∀ z, M.mem z T ↔ M.mem z W' ∧ ∃ i, M.mem i d ∧ Rd_entry_d z i f' := by
  have uq := act.quot
  have hw := uq.source.omega
  have fn := act.elementary.inject.1
  haveₛ⟨_,_,oa,lx,_⟩ := uq.order
  have wx := fn.input_mem_of_pairMember ww
  haveₛ⟨_,crit,_⟩ := act.critical
  have sub := act.upper_table_l Z top dst keep img aa pp src tab (fun _ h => h) ww
  refine Classical.or_iff_not_imp_left.mpr fun ne => ?_
  have bad : ∃ z, M.mem z W' ∧ ¬ M.mem z T := by
    apply Classical.byContradiction
    intro no
    exact ne (Z.1.eq_of_same_members T W' fun z =>
      ⟨sub z,fun zw => Classical.byContradiction fun out => no ⟨z,zw,out⟩⟩)
  haveₛ⟨z,zw,out⟩ := bad
  haveₛ⟨m,D,f,mw,space,fx,ff,cof⟩ := act.extra_l Z top dst keep img aa pp src tab hx gen ar ww zw out
  haveₛ⟨dx,g,gx,inj⟩ := act.index_l Z mw space
  have ord := top.layer.theory.unfold_l.2.1.ordinal_l (top.height.nonempty_limit_l Z oa lx wx).1
  have rise δ (dr : M.mem δ ρ) :
      ∃ x, M.mem x W ∧ ¬ Rst_true_d k ω uq.source.model A ρ kind h a p δ x := by
    apply Classical.byContradiction
    intro no
    have eq := act.bounded_next_l Z top dst keep img aa pp src tab hx gen ar dr
      (fun x xw => Classical.byContradiction fun miss => no ⟨x,xw,miss⟩)
    exact ne (fn.1.2 _ _ _ eq ww)
  have all x := src.success_l Z hw oa lx uq.source.model uq.source.amenable top.layer
    (fn.input_mem_of_pairMember pp) gen (x := x)
  haveₛ⟨P',ux,cols⟩ := rst_columns_l Z oa lx ord top.layer.wide wx crit.source dx fx ff gx inj
    le all rise cof before
  haveₛ⟨f',_,map⟩ := fn.2.2 _ ux
  exact ⟨P',f',map,act.columns_cut_l Z top dst keep img aa pp src tab hx gen ar ww map cols⟩

omit hx in
/-- 小界 α 的理论只要已经在源层内，目标 j(α) 上的准确理论
就仍为目标层的元素。先后关系由原理论本身给出。 -/
theoremₛ Eu_action_d.small_table_l (ar : M.mem a ρ) (wa : M.MemberSubset ω a)
    (key : KPair_d M p q h) (wx : M.mem W X) :
    M.mem T Y ∧ Rst_image_d j W T := by
  have uq := act.quot
  have fn := act.elementary.inject.1
  haveₛ⟨_,_,oa,lx,_⟩ := uq.order
  have px := fn.input_mem_of_pairMember pp
  have hx := (key.mem_l M (ja_value_trans_l K lx) px).2
  haveₛ⟨C,le,before⟩ := src.order_l Z uq.source.omega oa lx uq.source.model uq.source.amenable
    top.height top.layer top.prior px ar wa key wx
  haveₛ⟨W',wy,ww⟩ := fn.2.2 _ wx
  refine ⟨?_,?old,?cut⟩
  case old =>
    intro x x' xx hit
    haveₛ⟨_,tab',yes⟩ := (act.sup_entry_l Z top dst keep img aa pp xx).mp ⟨W,src,hit⟩
    exact Rth_positive_d.unique_l tab' tab ▸ yes
  case cut =>
    haveₛ⟨C',_,cc⟩ := fn.2.2 _ le
    have ord := top.layer.theory.unfold_l.2.1.ordinal_l (top.height.nonempty_limit_l Z oa lx wx).1
    refine ⟨C,C',W',cc,ww,?_,act.initial_l Z top dst keep img aa pp src tab hx gen ar ww cc before⟩
    intro x xw y yw xy yx
    exact Rst_before_d.asymm_l Z ord ((before x y xw yw).mp xy) ((before y x yw xw).mp yx)
  rcases act.short_cut_l Z top dst keep img aa pp src tab hx gen ar ww le before with eq | ⟨f,f',ff,cut⟩
  · exact eq.symm ▸ wy
  haveₛ⟨_,crit,_⟩ := act.critical
  have dy := uq.collapse.transitive _ (fn.output_mem_of_pairMember crit.image) _
    (crit.moves_l Z (act.bounded_l Z))
  have fy := fn.output_mem_of_pairMember ff
  haveₛ⟨⟨_,_,_,_,_,_,ob,ly⟩,_⟩ := uq.level_l Z
  let φ : Delta0UnarySchema 2 := {
    code := closedₛ set! (z d f) ⟪∃ i ∈ d, ⌜rd_entry0_m⌝ₚ(z,i,f)⟫
    delta0 := deltaₛ .existsMem _ (rd_entry0_delta_l ..) }
  let η := envₛ[d,f']
  have sat z : φ.toUnarySchema.denote η z ↔ ∃ i, M.mem i d ∧ Rd_entry_d z i f' := by
    simp only [φ,schema_read,Formula.satisfies_existsMem_iff,rd_entry0_sat_l Z.1]
    rfl
  haveₛ⟨V,vy,sep⟩ := ja_separation_l Z ob ly wy φ η (by rowₛ)
  exact Z.1.eq_of_same_members V T (fun z =>
    (sep z).trans ((and_congr Iff.rfl (sat z)).trans (cut z).symm)) ▸ vy

end YesMetaZFC.SetTheory.LargeCardinal
