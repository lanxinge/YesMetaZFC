import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFiniteSpace
import YesMetaZFC.SetTheory.Card.FiniteOrdinal
import YesMetaZFC.SetTheory.Combinatorics.SequenceTree

/-! # 实际序数单射下的有限折叠

从零开始逐项应用方块上的单射。若两个同长折叠的末值相同，最后一个
可能不同的前缀值也被下一行的单射性排除。 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

variable (k : M.Models KP) in
set_predicate Ra_ff_d / ra_ff_m (ρ X J e n l s H c) in M using k,k.1 :=
  ⟪KP.succ0_sat_l(l,n) ∧ Fn0_d(n,ρ,s) ∧ Fn0_d(l,ρ,H) ∧ rd_entry0_sat_l(e,e,H) ∧ rd_entry0_sat_l(n,c,H) ∧
    ∀ i ∈ n, ∃ j ∈ l, KP.succ0_sat_l(j,i) ∧ ∃ a ∈ ρ, ∃ b ∈ ρ, ∃ d ∈ ρ, ∃ p ∈ X,
      rd_entry0_sat_l(i,a,s) ∧ rd_entry0_sat_l(i,b,H) ∧ rd_entry0_sat_l(j,d,H) ∧ kpair0_sat_l(p,b,a) ∧ rd_entry0_sat_l(p,d,J)⟫

theorem ra_ff_delta_l {d} (ρ X J e n l s H c : Term d) : (ra_ff_m ρ X J e n l s H c).IsDelta0 :=
  .conj (KP.succ0_delta_l ..) <| .conj (fn0_delta_l ..) <| .conj (fn0_delta_l ..) <|
    .conj (rd_entry0_delta_l ..) <| .conj (rd_entry0_delta_l ..) <|
    .forallMem _ <| .existsMem _ <| .conj (KP.succ0_delta_l ..) <| .existsMem _ <| .existsMem _ <|
    .existsMem _ <| .existsMem _ <| .conj (rd_entry0_delta_l ..) <| .conj (rd_entry0_delta_l ..) <|
    .conj (rd_entry0_delta_l ..) (.conj (kpair0_delta_l ..) (rd_entry0_delta_l ..))

variable (k : M.Models KP) in
private set_predicate Ra_ff_total_d / ra_ff_total_m (ρ X J e n) in M using k :=
  ⟪∀ s, Fn0_d(n,ρ,s) → ∃ l H c, Ra_ff_d(ρ,X,J,e,n,l,s,H,c)⟫

theorem ra_ff_exists_l (Z : M.Models ZF) {ω ρ X J e n s : M.Domain} (hw : M.IsOmega ω)
    (zero : Num_d 0 e) (er : M.mem e ρ) (hX : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP Z)) X ρ ρ)
    (f : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) J X ρ) (nw : M.mem n ω) (hs : Fn0_d n ρ s) :
    ∃ l H c, Ra_ff_d ρ X J e n l s H c := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  let ow := hw.isOrdinal k
  let φ : UnarySchema 4 := {code := closedₛ ra_ff_total_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) .newest}
  let η : Env M 4 := ⟨fun j => [ρ,X,J,e].get j,fun _ => e⟩
  have read i : φ.denote η i ↔ Ra_ff_total_d ρ X J e i := readₛ ra_ff_total_sat_l k (hE := Z.1) ..
  have all : ∀ n, M.mem n ω → φ.denote η n := by
    apply hw.induction _ (ZF.separation_exists_d Z φ η ω)
    · intro a empty
      have eq := Z.1.eq_of_empty_l empty zero
      subst a
      apply (read e).mpr
      intro s fs
      obtain_dep ⟨l,el⟩ := KP.exists_successor k e
      obtain_dep ⟨H,fH,hH⟩ := ZF.exists_constantFunction Z I (source := l) er
      have ee := (hH e e).mpr ⟨el.predecessor_mem,rfl⟩
      exact ⟨l,H,e,el,fs,fn0_of_function_l k fH,ee,ee,fun i hi => (zero i hi).elim⟩
    · intro i iw ih j ij
      apply (read j).mpr
      intro s fs
      have sf := fn0_function_l k fs
      obtain_dep ⟨t,x,ft,xr,add⟩ := ra_fs_append_decomp_l Z ij sf
      obtain_dep ⟨m,H,c,im,_,fh,eh,ic,steps⟩ := (read i).mp ih t (fn0_of_function_l k ft)
      have eq := Structure.SuccessorOf.eq Z.1 im ij
      subst m
      have cr := (fh.bound_l ic).2
      obtain_dep ⟨p,kp⟩ := I.total c x
      obtain_dep ⟨d,dr,pd⟩ := f.2.2 p ((hX p).mpr ⟨c,cr,x,xr,kp⟩)
      obtain_dep ⟨j',ij',jw⟩ := hw.1.2 i iw
      have jw' := Structure.SuccessorOf.eq Z.1 ij' ij ▸ jw
      obtain_dep ⟨l,jl⟩ := KP.exists_successor k j
      obtain_dep ⟨G,fg,hg⟩ := Combinatorics.tr_append_l I k (ow.mem jw') jl (fn0_function_l k fh) dr
      have jd := (hg j d).mpr (.inr ⟨rfl,rfl⟩)
      refine ⟨l,G,d,jl,fs,fn0_of_function_l k fg,(hg e e).mpr (.inl eh),jd,fun u uj => ?_⟩
      rcases (ij u).mp uj with ui | eq
      · obtain_dep ⟨v,vj,uv,a,ar,b,br,c,cr,p,px,ua,ub,vc,kp,pc⟩ := steps u ui
        exact ⟨v,(jl v).mpr (.inl vj),uv,a,ar,b,br,c,cr,p,px,(add.entry_l Z.1).mpr (.inl ua),
          (hg u b).mpr (.inl ub),(hg v c).mpr (.inl vc),kp,pc⟩
      · have eq' := Z.1.eq_of_same_members u i eq
        subst u
        exact ⟨j,jl.predecessor_mem,ij,x,xr,c,cr,d,dr,p,(hX p).mpr ⟨c,cr,x,xr,kp⟩,
          (add.entry_l Z.1).mpr (.inr ⟨rfl,rfl⟩),(hg i c).mpr (.inl ic),jd,kp,pd⟩
  exact (read n).mp (all n nw) s hs

private theorem Ra_ff_d.step_l (k : M.Models KP) {ρ X J e n l s H c i j a b d : M.Domain}
    (h : Ra_ff_d ρ X J e n l s H c) (hi : M.mem i n) (ij : M.SuccessorOf j i)
    (ia : Rd_entry_d i a s) (ib : Rd_entry_d i b H) (jd : Rd_entry_d j d H) :
    ∃ p, KPair_d M p b a ∧ Rd_entry_d p d J := by
  obtain_dep ⟨_,fs,fh,_,_,step⟩ := h
  obtain_dep ⟨j',_,ij',a',_,b',_,d',_,p,_,ia',ib',jd',kp,pd⟩ := step i hi
  have eq := ij'.eq k.1 ij
  subst j'
  have ea := (fn0_function_l k fs).1.2 i a' a ia' ia
  have eb := (fn0_function_l k fh).1.2 i b' b ib' ib
  have ed := (fn0_function_l k fh).1.2 j d' d jd' jd
  exact ⟨p,eb ▸ ea ▸ kp,ed ▸ pd⟩

private set_predicate Ra_ff_diff_d / ra_ff_diff_m (H G i) in M :=
  ⟪∃ x y, rd_entry0_sat_l(i,x,H) ∧ rd_entry0_sat_l(i,y,G) ∧ ¬ Formula.satisfies_extensionalEq_iff_eq(x,y)⟫

private theorem ra_ff_next_mem_l (k : M.Models KP) {n l i j : M.Domain} (on : M.IsOrdinal n)
    (in' : M.mem i n) (ij : M.SuccessorOf j i) (nl : M.SuccessorOf l n) : M.mem j l := by
  rcases KP.ordinal_trichotomy_l k (KP.successor_isOrdinal k (on.mem in') ij) on with e | lt | gt
  · exact e.symm ▸ nl.predecessor_mem
  · exact (nl j).mpr (.inl lt)
  · rcases (ij n).mp gt with ni | e
    · exact (KP.mem_irrefl_d k n (on.transitive i in' n ni)).elim
    · exact (KP.mem_irrefl_d k n (k.1.eq_of_same_members n i e ▸ in')).elim

/-- 相同长度与末值确定整条输入列。 -/
theorem Ra_ff_d.injective_l (Z : M.Models ZF) {ω ρ X J e n l s t H G c : M.Domain} (hw : M.IsOmega ω)
    (nw : M.mem n ω) (inj : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) J X ρ)
    (a : Ra_ff_d ρ X J e n l s H c) (b : Ra_ff_d ρ X J e n l t G c) : s = t := by
  classical
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  let ow := hw.isOrdinal k
  have fs := fn0_function_l k a.2.1
  have ft := fn0_function_l k b.2.1
  have fh := fn0_function_l k a.2.2.1
  have fg := fn0_function_l k b.2.2.1
  obtain_dep ⟨m,nm,mw⟩ := hw.1.2 n nw
  have lw := Structure.SuccessorOf.eq Z.1 nm a.1 ▸ mw
  have ol := (hw.isOrdinal k).mem lw
  let φ : UnarySchema 2 := {code := closedₛ ra_ff_diff_m (.bound 1) (.bound 2) .newest}
  let η : Env M 2 := ⟨Fin.cases H (fun _ => G),fun _ => H⟩
  have sat i : φ.denote η i ↔ Ra_ff_diff_d H G i := readₛ ra_ff_diff_sat_l Z.1 ..
  obtain_dep ⟨D,hD⟩ := ZF.separation_exists_d Z φ η l
  have d i := (hD i).trans (and_congr_right fun _ => sat i)
  have no : ∀ i, ¬ M.mem i D := by
    intro i id
    have fin : Finite_d I ω l := ⟨l,lw,ZF.exists_inclusionInjection Z I (fun _ h => h)⟩
    have sub x (hx : M.mem x D) := ((d x).mp hx).1
    obtain_dep ⟨u,ud,max⟩ := ZF.finite_max_l I Z hw ol (ZF.finite_subset_l I Z fin sub) sub ⟨i,id⟩
    obtain_dep ⟨ul,x,y,ux,uy,ne⟩ := (d u).mp ud
    have un : M.mem u n := ((a.1 u).mp ul).resolve_right (fun eq => by
      have e := Z.1.eq_of_same_members u n eq
      subst u
      exact ne ((fh.1.2 n x c ux a.2.2.2.2.1).trans (fg.1.2 n y c uy b.2.2.2.2.1).symm))
    obtain_dep ⟨v,uv⟩ := KP.exists_successor k u
    have vl := ra_ff_next_mem_l k (ow.mem nw) un uv a.1
    obtain_dep ⟨A,_,uA⟩ := fs.2.2 u un
    obtain_dep ⟨B,_,uB⟩ := ft.2.2 u un
    obtain_dep ⟨w,_,vw⟩ := fh.2.2 v vl
    obtain_dep ⟨w',_,vw'⟩ := fg.2.2 v vl
    have eq : w = w' := Classical.byContradiction fun ne' =>
      (max v ((d v).mpr ⟨vl,w,w',vw,vw',ne'⟩)).elim
        (fun vu => KP.mem_irrefl_d k v ((ol.mem vl).transitive u uv.predecessor_mem v vu))
        (fun e => KP.mem_irrefl_d k u (e ▸ uv.predecessor_mem))
    subst w'
    obtain_dep ⟨p,kp,pw⟩ := a.step_l k un uv uA ux vw
    obtain_dep ⟨q,kq,qw⟩ := b.step_l k un uv uB uy vw'
    have eq := inj.2 p q w pw qw
    exact ne (kpair_injective_l M kp (eq.symm ▸ kq)).1
  have agree {i x y} (ix : Rd_entry_d i x H) (iy : Rd_entry_d i y G) : x = y :=
    Classical.byContradiction fun ne => no i ((d i).mpr ⟨fh.input_mem_of_pairMember ix,x,y,ix,iy,ne⟩)
  apply fs.1.1.eq_of_pairMember_iff Z.1 ft.1.1
  intro i x
  have same {x y} (ix : Rd_entry_d i x s) (iy : Rd_entry_d i y t) : x = y := by
    have hi := fs.input_mem_of_pairMember ix
    obtain_dep ⟨j,ij⟩ := KP.exists_successor k i
    have jl := ra_ff_next_mem_l k (ow.mem nw) hi ij a.1
    have il := (a.1 i).mpr (.inl hi)
    obtain_dep ⟨v,_,iv⟩ := fh.2.2 i il
    obtain_dep ⟨v',_,iv'⟩ := fg.2.2 i il
    obtain_dep ⟨w,_,jw⟩ := fh.2.2 j jl
    obtain_dep ⟨w',_,jw'⟩ := fg.2.2 j jl
    have eq := agree jw jw'
    subst w'
    obtain_dep ⟨p,kp,pw⟩ := a.step_l k hi ij ix iv jw
    obtain_dep ⟨q,kq,qw⟩ := b.step_l k hi ij iy iv' jw'
    have kt : KPair_d M q v x := inj.2 p q w pw qw ▸ kp
    exact (kpair_injective_l M kt kq).2
  exact ⟨fun ix => (ft.2.2 i (fs.input_mem_of_pairMember ix)).elim fun y ⟨_,iy⟩ => (same ix iy).symm ▸ iy,
    fun iy => (fs.2.2 i (ft.input_mem_of_pairMember iy)).elim fun y ⟨_,ix⟩ => same ix iy ▸ ix⟩

end YesMetaZFC.SetTheory.InnerModel
