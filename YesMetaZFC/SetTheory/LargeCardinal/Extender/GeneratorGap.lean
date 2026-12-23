import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicatePrefixType
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.WoodinInitial
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateCofinalImage

/-! # 临界点之上一段序数的单坐标表示

若 f 从临界点 d 满射到 γ，令 g(t) 为 f[t] 的序型。由于 j 固定每个 t < d，
j(f)[d] 的成员恰为 j[γ]，故 j(g)(d) = γ。计算 g 只需要源层中的 KP 和 d 的内部基数性。
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable {ω X Y c e R S j d d' γ γ' f f' g g' P P' i x y a b r δ : M.Domain}

private set_predicate Eg_exact_d / eg_exact_m (γ' δ j r x) in M :=
  ⟪∀ y ∈ γ', ∀ a ∈ δ, rd_entry0_sat_l(x,y,j) → rd_entry0_sat_l(y,a,r) →
    Formula.satisfies_extensionalEq_iff_eq(x,a)⟫

variable (emb : Ra_delta_map_d k X Y j) (crit : Wd_crit_d I X j d d')
include emb
private theoremₛ eg_fn_l {A A' B B'}
    (aa : Rd_entry_d A A' j) (bb : Rd_entry_d B B' j) (ff : Rd_entry_d f f' j) :
    Fn0_d A B f ↔ Fn0_d A' B' f' := by
  transferₛ via emb.delta using [aa,bb,ff,fn0_delta_l] reading fn0_sat_l

include crit

theoremₛ Wd_crit_d.moves_l : M.mem d d' := by
  rcases KP.ordinal_trichotomy_l k crit.ordinal crit.ordinal_image with eq | lt | gt
  · exact (crit.moved eq).elim
  · exact lt
  · have self : M.mem d' d' := by
      transferₛ from gt via emb.delta using [crit.fixed _ gt,crit.image] reading Formula.satisfies_mem_iff
    exact (KP.mem_irrefl_d k d' self).elim

private theoremₛ eg_type_l (sub : M.MemberSubset γ X) (og : M.IsOrdinal γ) (od : M.IsOrdinal δ)
    (gg : Rd_entry_d γ γ' j) (ff)
    (fn : M.IsSetFunctionFromTo I f d γ) (onto : M.IsSetSurjectiveOnto I f d γ)
    (line : Ra_prefix_type_d γ' f' d δ r) : δ = γ := by
  have mem {x y x' y'} (xx : Rd_entry_d x x' j) (yy : Rd_entry_d y y' j) : M.mem x y ↔ M.mem x' y' := by
    transferₛ via emb.delta using [xx,yy] reading Formula.satisfies_mem_iff
  have edge {i x y} (id' : M.mem i d) (ix : Rd_entry_d i x f) (xy : Rd_entry_d x y j) : Rd_entry_d i y f' := by
    transferₛ from ix via emb.delta using [crit.fixed i id',xy,ff,rd_entry0_delta_l] reading rd_entry0_sat_l
  have mapped x (xg : M.mem x γ) : ∃ y, M.mem y γ' ∧ Rd_entry_d x y j := by
    haveₛ⟨y,_,xy⟩ := emb.inject.1.2.2 x (sub x xg)
    exact ⟨y,(mem xy gg).mp xg,xy⟩
  have total x (xg : M.mem x γ) :
      ∃ y, M.mem y γ' ∧ Rd_entry_d x y j ∧ ∃ a, M.mem a δ ∧ Rd_entry_d y a r := by
    haveₛ⟨i,id',ix⟩ := onto x xg
    haveₛ⟨y,yg,xy⟩ := mapped x xg
    exact ⟨y,yg,xy,line.1 i id' y yg (edge id' ix xy)⟩
  have fn' := fn0_function_l k ((eg_fn_l Z emb crit.image gg ff).mp (fn0_of_function_l k fn))
  have cover a (ad : M.mem a δ) :
      ∃ x, M.mem x γ ∧ ∃ y, M.mem y γ' ∧ Rd_entry_d x y j ∧ Rd_entry_d y a r := by
    haveₛ⟨i,id',v,vg,iv,va⟩ := line.2.1 a ad
    haveₛ⟨x,xg,ix⟩ := fn.2.2 i id'
    haveₛ⟨y,yg,xy⟩ := mapped x xg
    obtain rfl := fn'.1.2 i y v (edge id' ix xy) iv
    exact ⟨x,xg,y,yg,xy,va⟩
  have exact' x (xg : M.mem x γ) : Eg_exact_d γ' δ j r x := by
    obtainₛ B,read := ⟪z ∈ γ | ¬ Eg_exact_d(γ',δ,j,r,z)⟫
    apply Classical.byContradiction
    intro bad
    haveₛ⟨u,ub,first⟩ := KP.mem_minimal_exists_d k ⟨x,(read x).mpr ⟨xg,bad⟩⟩
    obtain ⟨ug,miss⟩ := (read u).mp ub
    have ih v (vu : M.mem v u) : Eg_exact_d γ' δ j r v :=
      Classical.byContradiction fun h => first v ((read v).mpr ⟨og.transitive u ug v vu,h⟩) vu
    apply miss
    intro y yg a ad uy ya
    apply Z.1.eq_of_same_members
    intro v
    constructor
    · intro vu
      haveₛ⟨w,wg,vw,b,bd,wb⟩ := total v (og.transitive u ug v vu)
      have ba := (line.2.2 w wg y yg b bd a ad wb ya).mp ((mem vw uy).mp vu)
      exact (ih v vu w wg b bd vw wb).symm ▸ ba
    · intro va
      have vd := od.transitive a ad v va
      haveₛ⟨z,_,w,wg,zw,wv⟩ := cover v vd
      have zu := (mem zw uy).mpr ((line.2.2 w wg y yg v vd a ad wv ya).mpr va)
      exact ih z zu w wg v vd zw wv ▸ zu
  apply Z.1.eq_of_same_members
  intro z
  refine ⟨fun zd => ?_,fun zg => ?_⟩
  · haveₛ⟨x,xg,y,yg,xy,yz⟩ := cover z zd
    exact exact' x xg y yg z zd xy yz ▸ xg
  · haveₛ⟨y,yg,zy,a,ad,ya⟩ := total z zg
    exact (exact' z zg y yg a ad zy ya).symm ▸ ad

private theoremₛ eg_types_transfer_l (gg ff)
    (hg : Rd_entry_d g g' j) (hp : Rd_entry_d P P' j) :
    Ra_types_d d γ f g P ↔ Ra_types_d d' γ' f' g' P' := by
  have dd := crit.image
  transferₛ via emb.delta using [dd,gg,ff,hg,hp,ra_types_delta_l] reading ra_types_sat_l

/-- 任意满射的初段序型函数在临界点处取回原满射的值域序数。 -/
theoremₛ Wd_crit_d.evaluate_types_l (sub og)
    (gx : M.mem γ X) (fx : M.mem f X) (px : M.mem P X)
    (fn onto)
    (types : Ra_types_d d γ f g P) (hg) : Rd_entry_d d γ g' := by
  have moved := crit.moves_l Z emb
  chaseₛ [emb.inject] at γ as ⟨γ',_,gg⟩
  chaseₛ [emb.inject] at f as ⟨f',_,ff⟩
  chaseₛ [emb.inject] at P as ⟨P',_,hp⟩
  haveₛ⟨δ,hδ,dδ,r,_,line⟩ := (eg_types_transfer_l Z emb crit gg ff hg hp).mp types d moved
  exact eg_type_l Z emb crit sub og (crit.ordinal_image.mem hδ) gg ff fn onto line ▸ dδ

private set_predicate Eg_onto_d / eg_onto_m (i d g) in M :=
  ⟪∀ y ∈ d, ∃ x ∈ i, rd_entry0_sat_l(x,y,g)⟫

omit emb crit in
private theoremₛ eg_onto_delta_l {n} (i d g : Term n) : (eg_onto_m i d g).IsDelta0 :=
  .forallMem _ (.existsMem _ (rd_entry0_delta_l ..))

private theoremₛ eg_onto_l (id' : M.mem i d) (gg : Rd_entry_d g g' j) :
    Eg_onto_d i d g ↔ Eg_onto_d i d' g' := by
  have ii := crit.fixed _ id'
  have dd := crit.image
  transferₛ via emb.delta using [ii,dd,gg,eg_onto_delta_l] reading eg_onto_sat_l

/-- 较小定义域上的满射，其所有值都被 j 固定，因而不可能满到 j(d)。 -/
theoremₛ Wd_crit_d.no_onto_l (id') (gx : M.mem g X)
    (fn : M.IsSetFunctionFromTo I g i d) (onto : M.IsSetSurjectiveOnto I g i d) : False := by
  have ii := crit.fixed _ id'
  chaseₛ [emb.inject] at g as ⟨g',_,gg⟩
  have map := fn0_function_l k ((eg_fn_l Z emb ii crit.image gg).mp (fn0_of_function_l k fn))
  haveₛ⟨x,xi,xd⟩ := (eg_onto_l Z emb crit id' gg).mp onto d
    (crit.moves_l Z emb)
  chaseₛ [fn] at x as ⟨y,yd,xy⟩
  have xx := crit.fixed x (crit.ordinal.transitive i id' x xi)
  have xy' : Rd_entry_d x y g' := by
    transferₛ from xy via emb.delta using [xx,crit.fixed _ yd,gg,rd_entry0_delta_l] reading rd_entry0_sat_l
  have eq := map.1.2 x y d xy' xd
  exact KP.mem_irrefl_d k d (eq ▸ yd)

private set_predicate Eg_fiber_d / eg_fiber_m (d f y) in M :=
  ⟪∃ x ∈ d, rd_entry0_sat_l(x,y,f)⟫

omit emb crit in
private theoremₛ eg_fiber_delta_l {n} (d f y : Term n) : (eg_fiber_m d f y).IsDelta0 :=
  .existsMem _ (rd_entry0_delta_l ..)

/-- 直接排除压小临界点的单射。j(f)(d) 在固定段内，非空纤维反射到 d
后，在 j(f) 下有两个原像。无需在源中构造逆函数或指定源的 Jensen 层级。 -/
theoremₛ Wd_crit_d.card_l {V} (sub : M.MemberSubset V X) (dv : M.mem d V) : Ra_card_d d V := by
  refine ⟨dv,crit.ordinal,?_⟩
  rintro i id' ⟨f,fv,inj⟩
  haveₛ⟨g,_,fg⟩ := emb.inject.1.2.2 _ (sub _ fv)
  have ii := crit.fixed _ id'
  have dd := crit.image
  have large : Co_inj0_d d' i g := by
    transferₛ from inj via emb.delta using [dd,ii,fg,co_inj0_delta_l] reading co_inj0_sat_l
  have move := crit.moves_l Z emb
  haveₛ⟨y,yi,dy⟩ := large.1.2.1 _ move
  have yy := crit.fixed _ (crit.ordinal.transitive _ id' _ yi)
  have hit : Eg_fiber_d d f y ↔ Eg_fiber_d d' g y := by
    transferₛ via emb.delta using [dd,fg,yy,eg_fiber_delta_l] reading eg_fiber_sat_l
  haveₛ⟨x,xd,xy⟩ := hit.mpr ⟨d,move,dy⟩
  have xy' : Rd_entry_d x y g := by
    transferₛ from xy via emb.delta using [crit.fixed _ xd,yy,fg,rd_entry0_delta_l] reading rd_entry0_sat_l
  have eq := large.2 _ (crit.ordinal_image.transitive _ move _ xd) _ move _ yi xy' dy
  exact KP.mem_irrefl_d k d (eq ▸ xd)

/-- 计算初段序型只用含 d、γ 和编号的低层 V。 -/
theoremₛ Wd_crit_d.single_seed_l {A V} (oa : M.IsOrdinal a) (lx : Ja_value_d A a V)
    (sub : M.MemberSubset V X) (dv)
    (kp : (rt_model_l V ⟨⟨d,dv⟩⟩).Models KP) (og)
    (gv : M.mem γ V) (dg : M.mem d γ) (num : Ra_number_d d V γ) :
    ∃ g g', M.mem g V ∧ Fn0_d d d g ∧ Rd_entry_d g g' j ∧ Rd_entry_d d γ g' := by
  haveₛ⟨u,uv,inj⟩ := num
  haveₛ⟨f,fv,fn,onto,_⟩ := ja_retract_l Z oa lx dv gv ⟨d,dg⟩ uv ((co_inj0_iff_l k).mp inj)
  haveₛ card := crit.card_l via []
  haveₛ⟨g,P,hv,pv,low,types⟩ := ja_prefix_types_l via [lx, fn, kp]
  haveₛ⟨g',_,gg⟩ := emb.inject.1.2.2 g (sub g hv)
  exact ⟨g,g',hv,low,gg,crit.evaluate_types_l Z emb
    (fun x h => sub x (ja_value_trans_l K lx _ gv x h)) og (sub _ gv) (sub _ fv) (sub _ pv) fn onto types gg⟩

private set_predicate Eg_rise_d / eg_rise_m (d x) in M :=
  ⟪∃ y ∈ d, x ∈ y⟫

omit emb crit in
private theoremₛ eg_rise_delta_l {n} (d x : Term n) : (eg_rise_m d x).IsDelta0 :=
  .existsMem _ (.mem ..)

/-- 只用有界反射，临界点就是非零极限序数。 -/
theoremₛ Wd_crit_d.limit_l : M.IsLimitOrdinal d := by
  have dd := crit.image
  have move := crit.moves_l Z emb
  refine ⟨crit.ordinal,?_,fun x xd => ?_⟩
  · apply Classical.byContradiction
    intro none
    have zero : Num_d 0 d := fun y yd => none ⟨y,yd⟩
    have bad : Num_d 0 d' := by
      transferₛ from zero via emb.delta using [dd,num0_delta_l,num0_closed_l 0 (.bound 0 : Term 1) rfl] reading num0_sat_l
    exact bad d move
  · have xx := crit.fixed _ xd
    have q : Eg_rise_d d' x := ⟨d,move,xd⟩
    have h : Eg_rise_d d x ↔ Eg_rise_d d' x := by
      transferₛ via emb.delta using [dd,xx,eg_rise_delta_l] reading eg_rise_sat_l
    exact h.mpr q

/-- 在可接受的源层中，内部后继 b 以下的整个开区间 (d,b)
都由临界点单独生成，所用函数属于同一份 J_b。 -/
theoremₛ Wd_crit_d.gap_l {A} (hw : M.IsOmega ω) (oa)
    (lx : Ja_value_d A a X) (acc : Ra_acceptable_d k A a)
    (db : M.mem d b) (card : Ra_card_d b X) (small : Ra_local_size_d d b X) :
    ∃ V, Ja_value_d A b V ∧ M.mem V X ∧
      ∀ γ, M.mem d γ → M.mem γ b →
        ∃ g g', M.mem g V ∧ Fn0_d d d g ∧ Rd_entry_d g g' j ∧ Rd_entry_d d γ g' := by
  have ld := crit.limit_l Z emb
  haveₛ⟨ba,lim,V,lv,ht,low,cut⟩ := card.successor_level_l via []
  have vx := ja_value_mem_l K ba lv lx
  have dv := ((ht d).mp db).1
  have ne : Nonempty {x // M.mem x V} := ⟨⟨d,dv⟩⟩
  have kp := ZFCMinus.models_kp_l (cut.model_l Z hw ld lim lv ht db low vx ne)
  exact ⟨V,lv,vx,fun γ dg gb => crit.single_seed_l Z emb lim.1 lv (ja_value_trans_l K lx V vx)
    dv kp (lim.1.mem gb) ((ht γ).mp gb).1 dg (low γ gb)⟩

end YesMetaZFC.SetTheory.LargeCardinal
