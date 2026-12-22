import YesMetaZFC.SetTheory.LargeCardinal.Extender.NamePredicate

/-! # 两个名字在共同支撑上的原子真值集

r 和 s 分别是两个旧支撑到新支撑的位置映射。用 d 的有限幂作量词界，
逐点比较两个投影值。真值集只依赖函数和位置，不读新支撑中的实际序数。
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

variable {U G G' W : M.Domain}

section
variable (o : Bool)

set_predicate Eg_atom_d / eg_atom_m (d C m n l D E r s f g u) in M using o,(Extensional M) :=
  ⟪∃ x ∈ C, ∃ y ∈ C, Eg_pull_at_d(m,l,d,r,D,f,x,u) ∧ Eg_pull_at_d(n,l,d,s,E,g,y,u) ∧
    (if o then Formula.satisfies_extensionalEq_iff_eq(x,y) else x ∈ y)⟫

theoremₛ eg_atom_delta_l {z} (d C m n l D E r s f g u : Term z) :
    (eg_atom_m o d C m n l D E r s f g u).IsDelta0 := by
  cases o
  · exact .existsMem _ (.existsMem _ (.conj (eg_pull_at_delta_l ..) (.conj (eg_pull_at_delta_l ..) (.mem ..))))
  · exact .existsMem _ (.existsMem _ (.conj (eg_pull_at_delta_l ..) (.conj (eg_pull_at_delta_l ..) (.atom ..))))

set_predicate Eg_truth_d / eg_truth_m (d C m n l D E r s f g G T) in M using o,(Extensional M) :=
  ⟪T ⊆ G ∧ ∀ u ∈ G, u ∈ T ↔ Eg_atom_d(d,C,m,n,l,D,E,r,s,f,g,u)⟫

theoremₛ eg_truth_delta_l {z} (d C m n l D E r s f g G T : Term z) :
    (eg_truth_m o d C m n l D E r s f g G T).IsDelta0 :=
  .conj (.atom ..) (.forallMem _ (.iff (.mem ..) (eg_atom_delta_l ..)))

end

theoremₛ eg_pull_at_iff_l (k₀ : M.Models KP) (sp : Ep_space_d d m D)
    (fn : Fn0_d D C f) (proj : Fn0_d m l r) (seed : Fn0_d l d c)
    (comp : Cp0_d m l d r c a) (val : Rd_entry_d a x f) :
    Eg_pull_at_d m l d r D f z c ↔ z = x := by
  constructor
  · rintro ⟨a',_,proj',az⟩
    obtain rfl := cp0_unique_l k₀.1 proj seed comp proj'
    exact (fn0_function_l k₀ fn).1.2 a z x az val
  · rintro rfl
    exact ⟨a,(sp a).mpr comp.1,comp,val⟩

theoremₛ Eg_truth_d.read_l {o : Bool} (l₀ : M.Models KP) (sp : Ep_space_d d m D)
    (sq : Ep_space_d d n E) (sc : Ep_space_d d l G) (fn : Fn0_d D C f) (gn : Fn0_d E C g)
    (seed : Fn0_d l d c) (fr : Fn0_d m l r) (fs : Fn0_d n l s)
    (ca : Cp0_d m l d r c a) (cb : Cp0_d n l d s c b)
    (ax : Rd_entry_d a x f) (by' : Rd_entry_d b y g) (truth : Eg_truth_d o d C m n l D E r s f g G T) :
    M.mem c T ↔ if o then x = y else M.mem x y := by
  have left z := eg_pull_at_iff_l (z := z) l₀ sp fn fr seed ca ax
  have right z := eg_pull_at_iff_l (z := z) l₀ sq gn fs seed cb by'
  apply (truth.2 c ((sc c).mpr seed)).trans
  constructor
  · rintro ⟨u,_,v,_,cu,cv,h⟩
    obtain rfl := (left u).mp cu
    obtain rfl := (right v).mp cv
    exact h
  · exact fun h => ⟨x,(fn.bound_l ax).2,y,(gn.bound_l by').2,(left x).mpr rfl,(right y).mpr rfl,h⟩

include Z in
theoremₛ eg_truth_exists_l (o : Bool) (ob : M.IsOrdinal β) (lv : InnerModel.Ja_value_d A β V)
    (dv : M.mem d V) (cv : M.mem C V) (mv : M.mem m V) (nv : M.mem n V) (lv' : M.mem l V)
    (Dv : M.mem D V) (Ev : M.mem E V) (rv : M.mem r V) (sv : M.mem s V)
    (fv : M.mem f V) (gv : M.mem g V) (Gv : M.mem G V) :
    ∃ T, M.mem T V ∧ Eg_truth_d o d C m n l D E r s f g G T := by
  let φ : Delta0UnarySchema 11 := {
    code := closedₛ (eg_atom_m o) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5)
      (.bound 6) (.bound 7) (.bound 8) (.bound 9) (.bound 10) (.bound 11) .newest
    delta0 := deltaₛ eg_atom_delta_l .. }
  let ρ : Env M 11 := ⟨fun i => [d,C,m,n,l,D,E,r,s,f,g].get i,fun _ => V⟩
  have sat u : φ.toUnarySchema.denote ρ u ↔ Eg_atom_d o d C m n l D E r s f g u :=
    readₛ eg_atom_sat_l o Z.1 ..
  obtain_dep ⟨T,tv,sep⟩ := ja_separation_l Z ob lv Gv φ ρ
    (Fin.cases dv (Fin.cases cv (Fin.cases mv (Fin.cases nv (Fin.cases lv' (Fin.cases Dv
      (Fin.cases Ev (Fin.cases rv (Fin.cases sv (Fin.cases fv (Fin.cases gv (fun i => i.elim0))))))))))))
  exact ⟨T,tv,fun u h => ((sep u).mp h).1,fun u ug => (sep u).trans ((and_iff_right ug).trans (sat u))⟩

variable (hw : M.IsOmega ω) (src : Eg_source_d ω d X)
    (emb : Ra_delta_map_d k X Y j) (image : Rd_entry_d d d' j)
include hw src emb image

/-- 把整张表的定义送往目标。位置映射是短列，故转移后仍是原来的映射。 -/
theoremₛ Eg_truth_d.image_l {o : Bool} (mw : M.mem m ω) (nw : M.mem n ω) (lw : M.mem l ω)
    (sp : Ep_space_d d m D) (sq : Ep_space_d d n E) (sc : Ep_space_d d l G)
    (cx : M.mem C X) (fn : Fn0_d D C f) (gn : Fn0_d E C g)
    (seed : Fn0_d l d' c) (fr : Fn0_d m l r) (fs : Fn0_d n l s)
    (ca : Cp0_d m l d' r c a) (cb : Cp0_d n l d' s c b)
    (ax : Ee_value_d j a f x) (by' : Ee_value_d j b g y) (tu : Rd_entry_d T U j)
    (truth : Eg_truth_d o d C m n l D E r s f g G T) :
    M.mem c U ↔ if o then x = y else M.mem x y := by
  have dx := emb.inject.1.input_mem_of_pairMember image
  have wx := src.closed.naturals_l Z hw dx
  have fix i (iw : M.mem i ω) := emb.natural_l Z hw src.transitive iw (wx i iw)
  have mm := fix m mw
  have nn := fix n nw
  have ll := fix l lw
  have pos {i p} (iw : M.mem i ω) (h : Fn0_d i l p) : Rd_entry_d p p j := by
    have px := rd_finite_seq_mem_l Z hw src.closed dx iw
      (fn0_function_l k (h.mono_target_l (src.transitive _ (wx l lw))))
    exact emb.positions_l Z hw src.transitive wx iw lw px h
  have rr := pos mw fr
  have ss := pos nw fs
  have power {i P} (iw : M.mem i ω) (sp : Ep_space_d d i P) :
      ∃ P', Rd_entry_d P P' j ∧ Ep_space_d d' i P' := by
    obtain_dep ⟨B,B',_,sb,bb,sb'⟩ := src.spaces_l Z hw emb image iw
    obtain rfl := Z.1.eq_of_same_members P B (fun u => (sp u).trans (sb u).symm)
    exact ⟨B',bb,sb'⟩
  obtain_dep ⟨D',dd,sp'⟩ := power mw sp
  obtain_dep ⟨E',ee,sq'⟩ := power nw sq
  obtain_dep ⟨G',gg,sc'⟩ := power lw sc
  obtain_dep ⟨C',_,cc⟩ := emb.inject.1.2.2 C cx
  obtain_dep ⟨f',ff,ax'⟩ := ax
  obtain_dep ⟨g',hh,by''⟩ := by'
  have fn' : Fn0_d D' C' f' := by
    transferₛ from fn via emb.delta using [dd,cc,ff,fn0_delta_l] reading fn0_sat_l
  have gn' : Fn0_d E' C' g' := by
    transferₛ from gn via emb.delta using [ee,cc,hh,fn0_delta_l] reading fn0_sat_l
  have im : Eg_truth_d o d' C' m n l D' E' r s f' g' G' U := by
    transferₛ from truth via emb.delta using
      [image,cc,mm,nn,ll,dd,ee,rr,ss,ff,hh,gg,tu,eg_truth_delta_l o] reading eg_truth_sat_l
  exact im.read_l k sp' sq' sc' fn' gn' seed fr fs ca cb ax' by''

end YesMetaZFC.SetTheory.LargeCardinal
