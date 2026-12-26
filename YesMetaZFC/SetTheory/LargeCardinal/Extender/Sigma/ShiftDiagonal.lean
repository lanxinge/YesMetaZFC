import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.ShiftQuotient
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.Action
import YesMetaZFC.SetTheory.LargeCardinal.Extender.ShiftSeed

/-! # 常值嵌入的交换方块与种子像
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S j d d' f g P P' x y a b r δ A V n : M.Domain}
variable {t h H F F' q p u v w B B' J L s T c' U G N V' H' U' : M.Domain}
variable {A' τ S' π L' G' R' K J' e' j' : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable {g h : Ru_kind M}
variable (shift : Ej_map_d k ω c X A R d H P e Y B S δ H' P' d' π g h)
include Z shift

/-- 当原函数属于源时，移动其定义与直接移动函数再限制输入域一致。 -/
theoremₛ Ej_move_d.internal_l (inj : Co_inj0_d L L' s) (np : Eg_word_d ω X d L X p)
    (nq : Eg_word_d ω P' δ L' Y q) (move : Ej_move_d shift L L' s p q) :
    Ew_move_d L L' δ π s p q := by
  have src := (shift.src.source_l Z).1
  have dst := (shift.dst.source_l Z).1
  haveₛ⟨r,nr,low⟩ := np.move_l Z shift.src.omega src dst shift.lang.map shift.bound shift.sub inj
  have next : Eg_word_d ω P' δ L' Y r := nr.enlarge_l (shift.dst.internal_l Z) (fun _ t => t)
  have copy : Ej_move_d shift L L' s p r := by
    haveₛ⟨n,a,f,b,u,v,pt,rt,ab,fu,read⟩ := low
    haveₛ⟨_,_,_,tag,nw,_⟩ := nr
    obtain ⟨rfl,rfl,rfl⟩ := rt.unique_l tag
    haveₛ⟨T,_,sp⟩ := dst.space _ nw
    exact ⟨n,a,f,b,v,T,pt,rt,ab,sp,shift.lang.restrict_l Z _ _ fu fun t tt y _ =>
      (read t y).trans (and_iff_right ((sp t).mp tt))⟩
  obtain rfl := move.unique_l Z shift inj.1 (np.enlarge_l (shift.src.internal_l Z) (fun _ t => t)) nq next copy
  exact low


variable (inj : Co_inj0_d L L' s)
    (src : Eu_quot_d k ω c X A R d H P L F G V U J c' A' R' g)
    (dst : Eu_quot_d k ω e Y B S δ H' P' L' F' G' V' U' J' e' B' S' h)
    (motion : Ej_motion_d shift L L' s G G' N)
    (sq : Ew_square_d J N J' τ)
include inj src dst motion sq

/-- 常值图的交换方块。取一个源内常值代表即可，给定的常值名字可与它不同。 -/
theoremₛ Ej_motion_d.diagonal_l (old : Ew_diag_d d L J j) (new : Ew_diag_d δ L' J' j')
    (xy : Rd_entry_d x y π) (xu : Rd_entry_d x u j) (yv : Rd_entry_d y v j') :
    Rd_entry_d u v τ := by
  have hw := src.source.omega
  have low := (src.source.source_l Z).1
  haveₛ⟨p,np,px⟩ := low.constant_l Z hw L (shift.lang.map.inject.1.input_mem_of_pairMember xy)
  have pg := (src.raw.node p).mpr (np.enlarge_l (src.source.internal_l Z) (fun _ t => t))
  haveₛ⟨q,qg,pq⟩ := motion.1.2.1 p pg
  have move := (motion.2 pq).internal_l Z shift inj np ((dst.raw.node _).mp qg)
  have qy := px.move_l Z hw low src.measures.nonempty shift.lang.map shift.bound shift.sub np move xy
  haveₛ⟨r,ru,rx⟩ := old xu
  haveₛ⟨t,tv,ty⟩ := new yv
  haveₛ⟨_,_,oa,lx,first⟩ := src.order
  haveₛ⟨_,_,ob,ly,second⟩ := dst.order
  have sep := src.source.separates_l Z src.measures oa lx first
  have sep' := dst.source.separates_l Z dst.measures ob ly second
  refine (sq u v).mpr ⟨p,q,?_,pq,?_⟩
  · exact src.raw.replace_l Z hw src.measures sep src.collapse pg ru fun w fw => ⟨x,px w fw,rx w fw⟩
  exact dst.raw.replace_l Z hw dst.measures sep' dst.collapse qg tv fun w fw => ⟨y,qy w fw,ty w fw⟩

/-- 同一条移位图同时给出全部有限支撑的种子像。 -/
theoremₛ Ej_motion_d.seed_l (old : Ew_seeds_d ω d L J) (new : Ew_seeds_d ω δ L' J')
    (nw : M.mem n ω) (ha : Co_inj0_d n L a) (ab : Cp0_d n L L' a s b) : Rd_entry_d a b τ := by
  have hw := src.source.omega
  have low := (src.source.source_l Z).1
  haveₛ⟨p,np,left,right⟩ := low.projection_move_l Z hw shift.lang.map shift.bound shift.sub inj nw ha ab
  have pg := (src.raw.node p).mpr (np.enlarge_l (src.source.internal_l Z) (fun _ t => t))
  haveₛ⟨q,qg,pq⟩ := motion.1.2.1 p pg
  have move := (motion.2 pq).internal_l Z shift inj np ((dst.raw.node _).mp qg)
  haveₛ⟨r,ra,eval⟩ := old nw ha
  haveₛ⟨t,tb,value⟩ := new nw (ew_move_inj_l k ha inj ab)
  haveₛ⟨_,_,oa,lx,first⟩ := src.order
  haveₛ⟨_,_,ob,ly,second⟩ := dst.order
  have sep := src.source.separates_l Z src.measures oa lx first
  have sep' := dst.source.separates_l Z dst.measures ob ly second
  refine (sq a b).mpr ⟨p,q,?_,pq,?_⟩
  · apply src.raw.replace_l Z hw src.measures sep src.collapse pg ra
    intro w fw
    haveₛ⟨u,cu⟩ := cp0_exists_l k ha.1 fw
    exact ⟨u,left w u cu,(eval w fw u).mpr cu⟩
  apply dst.raw.replace_l Z hw dst.measures sep' dst.collapse qg tb
  intro w fw
  haveₛ⟨u,cu⟩ := cp0_exists_l k ab.1 fw
  exact ⟨u,right q move w u cu,(value w fw u).mpr cu⟩

end YesMetaZFC.SetTheory.LargeCardinal
