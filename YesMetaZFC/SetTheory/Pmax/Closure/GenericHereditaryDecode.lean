import YesMetaZFC.SetTheory.Pmax.Closure.HereditaryCode
import YesMetaZFC.SetTheory.Pmax.Closure.NativeCommonModel

/-! # 同一套序数码在实际末模型内的解码 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z

variable (k : M.Models KP) in
/-- 载体、关系、指定根与坍塌共用一份原生公式。 -/
set_predicate Cl_hvalue_d / cl_hvalue_m (κ z B x) in M using k, k.1 :=
  ⟪∃ L η F D R r V f, oc_square_sat_l(κ,L,η,F) ∧ Cl_hread_d(κ,z,L,F,B,D,R,r) ∧
    wc_iso_sat_l(D,R,V,f) ∧ rd_entry0_sat_l(r,x,f)⟫

set_predicate Cl_hrel0_d / cl_hrel0_m (D L F B p) in M using (Extensional M) :=
  ⟪∃ i ∈ D, ∃ j ∈ D, ¬ Formula.satisfies_extensionalEq_iff_eq(i,j) ∧
    kpair0_sat_l(p,i,j) ∧ Cl_hmark0_d(L,F,B,i,j)⟫

theorem cl_hrel0_delta_l {m} (D L F B p : Term m) : (cl_hrel0_m D L F B p).IsDelta0 :=
  .existsMem _ (.existsMem _ (.conj (.neg (.atom ..)) (.conj (kpair0_delta_l ..) (cl_hmark0_delta_l ..))))

include Z in
private theorem cl_hgrid_eq_l {κ L L' : M.Domain} (a : Oc_grid_d κ L) (b : Oc_grid_d κ L') : L = L' := by
  have sub {A B} (a : Oc_grid_d κ A) (b : Oc_grid_d κ B) : M.MemberSubset A B := by
    intro p hp
    obtain_dep ⟨i,hi,j,hj,tag⟩ := a.1 p hp
    obtain_dep ⟨q,hq,tag'⟩ := b.2 i hi j hj
    exact (kpair_unique_l M Z.1 tag' tag) ▸ hq
  exact Z.1.eq_of_same_members L L' (fun p => ⟨sub a b p,sub b a p⟩)

include Z in
/-- 同一个序数子集只有一个实际坍塌值。 -/
theorem cl_hvalue_unique_l {κ z B x y : M.Domain}
    (hx : Cl_hvalue_d κ z B x) (hy : Cl_hvalue_d κ z B y) : x = y := by
  obtain_dep ⟨L,η,F,D,R,r,V,f,sq,h,iso,rx⟩ := hx
  obtain_dep ⟨L',η',F',D',R',r',V',f',sq',h',iso',ry⟩ := hy
  have eq := cl_hgrid_eq_l Z sq.2.1 sq'.2.1
  subst L'
  have bits {i j} : Cl_hmark0_d L F B i j ↔ Cl_hmark0_d L F' B i j := cl_hmark_square_l Z sq sq'
  have eq : D = D' := Z.1.eq_of_same_members _ _ fun i =>
    ⟨fun iD => (h'.2.1 i (h.1 i iD)).mpr (bits.mp ((h.2.1 i (h.1 i iD)).mp iD)),
     fun iD => (h.2.1 i (h'.1 i iD)).mpr (bits.mpr ((h'.2.1 i (h'.1 i iD)).mp iD))⟩
  subst D'
  have move {F F' R R' r r' : M.Domain} (h : Cl_hread_d κ z L F B D R r)
      (h' : Cl_hread_d κ z L F' B D R' r')
      (marks : ∀ i j, Cl_hmark0_d L F B i j → Cl_hmark0_d L F' B i j) : M.MemberSubset R R' := by
    intro p hp
    have pL := h.2.2.1 p hp
    obtain_dep ⟨i,iD,j,jD,ne,tag,hit⟩ := (h.2.2.2.1 p pL).mp hp
    exact (h'.2.2.2.1 p pL).mpr ⟨i,iD,j,jD,ne,tag,marks i j hit⟩
  have eq : R = R' := Z.1.eq_of_same_members _ _ fun p =>
    ⟨move h h' (fun _ _ => bits.mp) p,move h' h (fun _ _ => bits.mpr) p⟩
  subst R'
  have eq := h'.2.2.2.2.2.2 r h.2.2.2.2.1 (bits.mp h.2.2.2.2.2.1)
  subst r'
  have rY : Rd_entry_d r y f := (iso.graph_unique_l Z iso').symm ▸ ry
  exact iso.function.2.2 r (iso.function.bound_l rx).1 x (iso.function.bound_l rx).2 y
    (iso.function.bound_l rY).2 rx rY

section Image
variable {N : Structure.{v}} (k : N.Models KP)
  (e : N.Domain → M.Domain) (ei : Function.Injective e)
  (ef : ∀ a y, M.mem y (e a) ↔ ∃ b, N.mem b a ∧ e b = y)
include Z ei ef

include k in
/-- 把解码见证外化只使用有界证书。 -/
theorem cl_hvalue_image_l {κ z B x : N.Domain} (h : Cl_hvalue_d κ z B x) :
    Cl_hvalue_d (e κ) (e z) (e B) (e x) := by
  obtain_dep ⟨L,η,F,D,R,r,V,f,sq,h,iso,rx⟩ := h
  let ρ : Env N 8 := ⟨fun i => [κ,z,L,F,B,D,R,r].get i,fun _ => z⟩
  let σ : Env N 4 := ⟨fun i => [D,R,V,f].get i,fun _ => z⟩
  have hr := (cl_hread_sat_l (hE := Z.1) (image_env_l e ρ)
      (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7)).mp
    ((delta0_image_l e ei ef (cl_hread_delta_l ..) ρ).mp
      ((cl_hread_sat_l (hE := k.1) ρ
        (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7)).mpr h))
  have hi := (wc_iso_sat_l Z.1 (image_env_l e σ) (.bound 0) (.bound 1) (.bound 2) (.bound 3)).mp
    ((delta0_image_l e ei ef (wc_iso_delta_l ..) σ).mp
      ((wc_iso_sat_l k.1 σ (.bound 0) (.bound 1) (.bound 2) (.bound 3)).mpr iso))
  exact_pack ⟨e L,e η,e F,e D,e R,e r,e V,e f,(oc_square_image_l e ei ef k K).mp sq,hr,hi,
    (image_entry_iff_l e ei ef (KP.exists_pair k) Z.1 ..).mp rx⟩

/-- 弱传递模型用自身的典范方块解码。同一个背景坍塌反射为内部坍塌。 -/
theorem cl_hsmall_decode_l (sep : Sep_schema_d N) {κ z B : N.Domain} (ord : N.IsOrdinal κ)
    {L η F D R r V f x : M.Domain} (sq : Oc_square_d (e κ) L η F)
    (read : Cl_hread_d (e κ) (e z) L F (e B) D R r)
    (iso : Wc_iso_d D R V f) (rx : Rd_entry_d r x f) (tc : Tc_d x V) :
    ∃ a, e a = x ∧ Cl_hvalue_d κ z B a ∧ Cl_hsmall_d k κ a := by
  have mem {a b : N.Domain} := image_member_l e ei ef (a := a) (b := b)
  have entry := image_entry_iff_l e ei ef (KP.exists_pair k) Z.1
  obtain_dep ⟨U,ν,G,grid,_⟩ := oc_admissible_square_l Z k sep e ei ef ord
  have sq' := (oc_square_image_l e ei ef k K).mp grid
  have eq := cl_hgrid_eq_l Z sq'.2.1 sq.2.1
  subst L
  have mark (i j : N.Domain) : Cl_hmark0_d U G B i j ↔ Cl_hmark0_d (e U) F (e B) (e i) (e j) := by
    let ρ : Env N 5 := ⟨fun k => [U,G,B,i,j].get k,fun _ => z⟩
    exact (cl_hmark0_sat_l (hE := k.1) ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)).symm.trans
      ((delta0_image_l e ei ef (cl_hmark0_delta_l ..) ρ).trans
        ((cl_hmark0_sat_l (hE := Z.1) (image_env_l e ρ) (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)).trans
          (cl_hmark_square_l Z sq' sq)))
  let φ : Delta0UnarySchema 3 := {
    code := closedₛ cl_hmark0_m (.bound 1) (.bound 2) (.bound 3) .newest .newest
    delta0 := deltaₛ cl_hmark0_delta_l .. }
  let ρ : Env N 3 := ⟨fun i => [U,G,B].get i,fun _ => z⟩
  obtain ⟨D₀,d⟩ := KP.separation_exists_d k φ ρ κ
  have ds i : N.mem i D₀ ↔ N.mem i κ ∧ Cl_hmark0_d U G B i i :=
    (d i).trans (and_congr_right fun _ => readₛ cl_hmark0_sat_l (hE := k.1) ..)
  have dEq : e D₀ = D := Z.1.eq_of_same_members _ _ fun i => by
    constructor
    · intro hi
      obtain ⟨j,hj,rfl⟩ := (ef D₀ i).mp hi
      obtain_dep ⟨jk,test⟩ := (ds j).mp hj
      exact (read.2.1 (e j) (mem.mpr jk)).mpr ((mark j j).mp test)
    · intro hi
      obtain ⟨j,jk,rfl⟩ := (ef κ i).mp (read.1 i hi)
      exact mem.mpr ((ds j).mpr ⟨jk,(mark j j).mpr ((read.2.1 (e j) (mem.mpr jk)).mp hi)⟩)
  subst D
  let ψ : Delta0UnarySchema 4 := {
    code := closedₛ cl_hrel0_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) .newest
    delta0 := deltaₛ cl_hrel0_delta_l .. }
  let σ : Env N 4 := ⟨fun i => [D₀,U,G,B].get i,fun _ => z⟩
  obtain ⟨R₀,rel⟩ := KP.separation_exists_d k ψ σ U
  have rs p : N.mem p R₀ ↔ N.mem p U ∧ Cl_hrel0_d D₀ U G B p :=
    (rel p).trans (and_congr_right fun _ => readₛ cl_hrel0_sat_l k.1 ..)
  have row p : Cl_hrel0_d D₀ U G B p ↔ Cl_hrel0_d (e D₀) (e U) F (e B) (e p) := by
    have h := (cl_hrel0_sat_l k.1 (σ.push p) (.bound 1) (.bound 2) (.bound 3) (.bound 4) .newest).symm.trans
      ((delta0_image_l e ei ef (cl_hrel0_delta_l ..) (σ.push p)).trans
        (cl_hrel0_sat_l Z.1 (image_env_l e (σ.push p)) (.bound 1) (.bound 2) (.bound 3) (.bound 4) .newest))
    exact h.trans (exists_congr fun i => and_congr_right fun _ => exists_congr fun j =>
      and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => cl_hmark_square_l Z sq' sq)
  have rEq : e R₀ = R := Z.1.eq_of_same_members _ _ fun p => by
    constructor
    · intro hp
      obtain ⟨q,qR,rfl⟩ := (ef R₀ p).mp hp
      obtain_dep ⟨qU,test⟩ := (rs q).mp qR
      exact (read.2.2.2.1 (e q) (mem.mpr qU)).mpr ((row q).mp test)
    · intro hp
      obtain ⟨q,qU,rfl⟩ := (ef U p).mp (read.2.2.1 p hp)
      exact mem.mpr ((rs q).mpr ⟨qU,(row q).mpr ((read.2.2.2.1 (e q) (mem.mpr qU)).mp hp)⟩)
  subst R
  obtain_dep ⟨r₀,rD,rEq⟩ := (ef D₀ r).mp read.2.2.2.2.1
  subst r
  have rh : Cl_hread_d κ z U G B D₀ R₀ r₀ := by
    refine_pack ⟨fun i hi => ((ds i).mp hi).1,fun i hi => (ds i).trans (and_iff_right hi),
      fun p hp => ((rs p).mp hp).1,fun p hp => (rs p).trans (and_iff_right hp),rD,
      (mark z r₀).mpr read.2.2.2.2.2.1,fun i hi h => ?_⟩
    exact ei (read.2.2.2.2.2.2 (e i) (mem.mpr hi) ((mark z i).mp h))
  obtain_dep ⟨V₀,f₀,iso₀,eV,ef₀⟩ := cl_collapse_pull_l Z k sep e ei ef iso
  obtain_dep ⟨a,aV,ra⟩ := iso₀.function.2.1 r₀ rD
  have ex : e a = x := iso.function.2.2 (e r₀) (mem.mpr rD) (e a) (eV ▸ mem.mpr aV) x
    (iso.function.bound_l rx).2 (ef₀ ▸ (entry ..).mp ra) rx
  have exactTc : Tc_d a V₀ := ⟨iso₀.transitive,aV,fun H h aH =>
    (image_subset_iff_l e ei ef).mp (eV.symm ▸ tc.2.2 (e H) (image_transitive_l e ef h) (ex ▸ mem.mpr aH))⟩
  -- 反转内部坍塌图，以 Ω 作值域界，取得实际遗传大小见证。
  let θ : Delta0BinarySchema 1 := {
    code := closedₛ rd_entry0_m .newest (.bound 1) (.bound 2)
    delta0 := deltaₛ rd_entry0_delta_l .. }
  let τ : Env N 1 := ⟨fun _ => f₀,fun _ => z⟩
  have val b i : θ.toBinarySchema.denote τ b i ↔ Rd_entry_d i b f₀ := readₛ rd_entry0_sat_l k.1 ..
  obtain_dep ⟨p,fn,inv⟩ := co_bounded_graph_l k θ τ (A := V₀) (B := κ) (fun b hb => by
    obtain_dep ⟨i,hi,ib⟩ := iso₀.onto b hb
    exact ⟨i,rh.1 i hi,(val b i).mpr ib⟩) (fun b hb i j hi hj =>
      iso₀.injective i (iso₀.function.bound_l ((val b i).mp hi)).1 j
        (iso₀.function.bound_l ((val b j).mp hj)).1 b hb ((val b i).mp hi) ((val b j).mp hj))
  have inj : N.IsSetInjective (kp_pair_l k) p := fun b c i bi ci => by
    have ib := (val b i).mp ((inv b i).mp bi).2
    have ic := (val c i).mp ((inv c i).mp ci).2
    exact iso₀.function.2.2 i (iso₀.function.bound_l ib).1 b (iso₀.function.bound_l ib).2 c
      (iso₀.function.bound_l ic).2 ib ic
  exact_pack ⟨a,ex,⟨U,ν,G,D₀,R₀,r₀,V₀,f₀,grid,rh,iso₀,ra⟩,V₀,exactTc,p,fn0_function_l k fn,inj⟩

end Image
end YesMetaZFC.SetTheory.Pmax
