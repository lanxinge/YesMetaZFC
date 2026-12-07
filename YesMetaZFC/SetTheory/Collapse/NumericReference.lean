import YesMetaZFC.SetTheory.Collapse.RelationBounded

/-! # KP 中可数传递参数的实际数字副本 -/
namespace YesMetaZFC.SetTheory
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (kp : M.Models KP)
local_alias "I" => kp_pair_l kp

include kp in
/-- 双射的逆图仅由有界读值及 KP 的函数图构造得到。 -/
theorem fn0_inverse_l {A B F : M.Domain} (f : Fn0_d A B F)
    (inj : ∀ x y b, Rd_entry_d x b F → Rd_entry_d y b F → x = y)
    (onto : ∀ b, M.mem b B → ∃ x, Rd_entry_d x b F) :
    ∃ G, Fn0_d B A G ∧ ∀ b x, Rd_entry_d b x G ↔ Rd_entry_d x b F := by
  let ρ : Env M 1 := ⟨fun _ => F,fun _ => F⟩
  let φ : Delta0BinarySchema 1 := {
    code := closedₛ rd_entry0_m .newest (.bound 1) (.bound 2)
    delta0 := deltaₛ rd_entry0_delta_l .. }
  have read b x : (S1_binary.of_delta0 φ).schema.denote ρ b x ↔ Rd_entry_d x b F :=
    (S1_binary.of_delta0_sat_l ..).trans (readₛ rd_entry0_sat_l kp.1 ..)
  obtain_dep ⟨G,g,edge⟩ := s1_function_l kp (S1_binary.of_delta0 φ) ρ B A
    (fun b hb => (onto b hb).imp fun x bx => (read b x).mpr bx)
    (fun b _ x y hx hy => inj x y b ((read b x).mp hx) ((read b y).mp hy))
    (fun b _ x h => (f.bound_l ((read b x).mp h)).1)
  exact ⟨G,g,fun b x => (edge b x).trans ⟨fun h => (read b x).mp h.2,
    fun h => ⟨(f.bound_l h).2,(read b x).mpr h⟩⟩⟩

private theorem wc_numeric_matrix_l (ext : Extensional M)
    (pair : ∀ i j, ∃ p, KPair_d M p i j)
    (sep : ∀ {n} (φ : Delta0UnarySchema n) (ρ : Env M n) (A : M.Domain),
      ∃ B, ∀ x, M.mem x B ↔ M.mem x A ∧ φ.toUnarySchema.denote ρ x)
    {ω D T P g : M.Domain} (sub : M.MemberSubset D ω)
    (square : ∀ p, M.mem p P ↔ ∃ i, M.mem i ω ∧ ∃ j, M.mem j ω ∧ KPair_d M p i j)
    (tr : M.TransitiveSet T) (fn : Fn0_d D T g)
    (onto : ∀ x, M.mem x T → ∃ n, M.mem n D ∧ Rd_entry_d n x g)
    (inj : ∀ i j x, Rd_entry_d i x g → Rd_entry_d j x g → i = j) :
    ∃ R, (∀ i j, Rd_entry_d i j R → M.mem i D ∧ M.mem j D) ∧
      (∀ p, M.mem p R → ∃ i j, KPair_d M p i j) ∧ Wc_iso_d D R T g := by
  let ρ : Env M 3 := ⟨Fin.cases D (Fin.cases T (fun _ => g)),fun _ => g⟩
  let φ : Delta0UnarySchema 3 := {
    code := closedₛ Formula.existsMem (.bound 1) (Formula.existsMem (.bound 2)
      (Formula.existsMem (.bound 4) (Formula.existsMem (.bound 5)
        (.conj (kpair0_m (.bound 4) (.bound 3) (.bound 2))
          (.conj (rd_entry0_m (.bound 3) (.bound 1) (.bound 7))
            (.conj (rd_entry0_m (.bound 2) .newest (.bound 7)) (.mem (.bound 1) .newest)))))))
    delta0 := deltaₛ .existsMem _ (.existsMem _ (.existsMem _ (.existsMem _
      (.conj (kpair0_delta_l ..) (.conj (rd_entry0_delta_l ..) (.conj (rd_entry0_delta_l ..) (.mem ..))))))) }
  have sat p : φ.toUnarySchema.denote ρ p ↔ ∃ i, M.mem i D ∧ ∃ j, M.mem j D ∧
      ∃ x, M.mem x T ∧ ∃ y, M.mem y T ∧ KPair_d M p i j ∧ Rd_entry_d i x g ∧ Rd_entry_d j y g ∧ M.mem x y := by
    simp only [φ,schema_eval,Formula.satisfies_existsMem_iff,Formula.satisfies_conj_iff,
      kpair0_sat_l ext,rd_entry0_sat_l ext,Formula.satisfies_mem_iff]
    rfl
  obtain_dep ⟨R,hR⟩ := sep φ ρ P
  refine ⟨R,?_,?_,⟨tr,fn,onto,fun i _ j _ x _ => inj i j x,?_⟩⟩
  · rintro i j ⟨p,pair,hp⟩
    obtain_dep ⟨a,aD,b,bD,_,_,_,_,h,_,_,_⟩ := (sat p).mp ((hR p).mp hp).2
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M pair h
    exact ⟨aD,bD⟩
  · intro p hp
    obtain_dep ⟨i,_,j,_,_,_,_,_,pair,_,_,_⟩ := (sat p).mp ((hR p).mp hp).2
    exact ⟨i,j,pair⟩
  · intro i iD j jD x xT y yT ix jy
    constructor
    · rintro ⟨p,c,hp⟩
      obtain_dep ⟨a,_,b,_,u,_,v,_,h,au,bv,uv⟩ := (sat p).mp ((hR p).mp hp).2
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M c h
      have ex := fn.2.2 i iD u (fn.bound_l au).2 x xT au ix
      have ey := fn.2.2 j jD v (fn.bound_l bv).2 y yT bv jy
      exact ex ▸ ey ▸ uv
    · intro xy
      obtain_dep ⟨p,c⟩ := pair i j
      exact ⟨p,c,(hR p).mpr ⟨(square p).mpr ⟨i,sub i iD,j,sub j jD,c⟩,
        (sat p).mpr ⟨i,iD,j,jD,x,xT,y,yT,c,ix,jy,xy⟩⟩⟩

/-- 从已有的实际可数性，在 KP 内产生整份成员矩阵及其到原参数的精确双射。
    原载体可以是固定秩域，也可以是全部固定参数的传递容器。 -/
theorem wc_numeric_exists_l {T ω : M.Domain} (tr : M.TransitiveSet T)
    (count : ∃ f, M.IsSetInjectionFromTo I f T ω) :
    ∃ D R g, M.MemberSubset D ω ∧ M.IsSetRelationOn I R D ∧ Wc_iso_d D R T g := by
  obtain_dep ⟨f,inj⟩ := count
  have fω := fn0_of_function_l kp inj.1
  obtain_dep ⟨D,hD⟩ := rd_fun_exists_l kp .range f f f
  have fD := fω.retarget_l (fun x n h => (hD n).mpr ⟨x,h⟩)
  obtain_dep ⟨g,fn,inv⟩ := fn0_inverse_l kp fD inj.2 (fun n hn => (hD n).mp hn)
  obtain_dep ⟨P,hP⟩ := KP.kprod_exists_l kp ω ω
  have sub n (hn : M.mem n D) : M.mem n ω := by
    obtain_dep ⟨x,h⟩ := (hD n).mp hn
    exact (fω.bound_l h).2
  have onto x (hx : M.mem x T) : ∃ n, M.mem n D ∧ Rd_entry_d n x g := by
    obtain_dep ⟨n,nD,xn⟩ := fD.2.1 x hx
    exact ⟨n,nD,(inv n x).mpr xn⟩
  obtain_dep ⟨R,types,pairs,iso⟩ := wc_numeric_matrix_l kp.1 (kp_pair_l kp).total (KP.separation_exists_d kp) sub hP tr fn onto
    (fun i j x ix jx => (fn0_function_l kp fD).1.2 x i j ((inv i x).mp ix) ((inv j x).mp jx))
  exact_pack ⟨D,R,g,sub,⟨pairs,types⟩,iso⟩

/-- 把真实满射限制到每个固定值的最早坐标。全部集合在 ω、原函数图和旧 ω×ω 上分离。
    因而可用于尚未证明整个解释扩张满足 KP 的场景。 -/
theorem wc_numeric_from_surj_l (ext : Extensional M) (sep : Sep_schema_d M)
    (pair : ∀ i j, ∃ p, KPair_d M p i j) {ω X T f P : M.Domain}
    (o : M.IsOrdinal ω) (tr : M.TransitiveSet T) (sub : M.MemberSubset T X)
    (square : ∀ p, M.mem p P ↔ ∃ i, M.mem i ω ∧ ∃ j, M.mem j ω ∧ KPair_d M p i j)
    (ff : Fn0_d ω X f) (sur : ∀ x, M.mem x X → ∃ i, M.mem i ω ∧ Rd_entry_d i x f) :
    ∃ D R g, M.MemberSubset D ω ∧ Wc_iso_d D R T g ∧
      (∀ p, M.mem p R → ∃ i j, KPair_d M p i j) ∧
      ∀ i x, Rd_entry_d i x g ↔ M.mem x T ∧ Rd_entry_d i x f ∧ ∀ j, M.mem j i → ¬ Rd_entry_d j x f := by
  let ρ : Env M 2 := ⟨Fin.cases T (fun _ => f),fun _ => f⟩
  let φ : UnarySchema 2 := {
    code := closedₛ Formula.existsMem (.bound 1)
      (.conj (rd_entry0_m (.bound 1) .newest (.bound 3))
        (Formula.forallMem (.bound 1) (.neg (rd_entry0_m .newest (.bound 1) (.bound 4))))) }
  have read i : φ.denote ρ i ↔ ∃ x, M.mem x T ∧ Rd_entry_d i x f ∧ ∀ j, M.mem j i → ¬ Rd_entry_d j x f := by
    simp only [φ,schema_eval,Formula.satisfies_existsMem_iff,Formula.satisfies_forallMem_iff,
      Formula.satisfies_conj_iff,Formula.satisfies_neg_iff,rd_entry0_sat_l ext]
    rfl
  obtain_dep ⟨D,hD⟩ := sep φ ρ ω
  have d i : M.mem i D ↔ M.mem i ω ∧ ∃ x, M.mem x T ∧ Rd_entry_d i x f ∧ ∀ j, M.mem j i → ¬ Rd_entry_d j x f :=
    (hD i).trans (and_congr_right fun _ => read i)
  have low i (hi : M.mem i D) := ((d i).mp hi).1
  let η : Env M 2 := ⟨Fin.cases D (fun _ => T),fun _ => f⟩
  let ψ : UnarySchema 2 := {
    code := closedₛ Formula.existsMem (.bound 1) (Formula.existsMem (.bound 3)
      (kpair0_m (.bound 2) (.bound 1) .newest)) }
  have sat p : ψ.denote η p ↔ ∃ i, M.mem i D ∧ ∃ x, M.mem x T ∧ KPair_d M p i x := by
    simp only [ψ,schema_eval,Formula.satisfies_existsMem_iff,kpair0_sat_l ext]
    rfl
  obtain_dep ⟨g,hg⟩ := sep ψ η f
  have edge i x : Rd_entry_d i x g ↔ M.mem i D ∧ M.mem x T ∧ Rd_entry_d i x f := by
    constructor
    · rintro ⟨p,c,hp⟩
      obtain_dep ⟨j,jD,y,yT,c'⟩ := (sat p).mp ((hg p).mp hp).2
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M c c'
      exact ⟨jD,yT,p,c,((hg p).mp hp).1⟩
    · rintro ⟨iD,xT,p,c,hp⟩
      exact ⟨p,c,(hg p).mpr ⟨hp,(sat p).mpr ⟨i,iD,x,xT,c⟩⟩⟩
  have val i x : Rd_entry_d i x g ↔ M.mem x T ∧ Rd_entry_d i x f ∧ ∀ j, M.mem j i → ¬ Rd_entry_d j x f := by
    refine (edge i x).trans ⟨?_,?_⟩
    · rintro ⟨h,xT,ix⟩
      obtain_dep ⟨iw,y,_,iy,first⟩ := (d i).mp h
      have eq := ff.2.2 i iw y (ff.bound_l iy).2 x (ff.bound_l ix).2 iy ix
      exact ⟨xT,ix,eq ▸ first⟩
    · rintro ⟨xT,ix,first⟩
      exact ⟨(d i).mpr ⟨(ff.bound_l ix).1,x,xT,ix,first⟩,xT,ix⟩
  have fn : Fn0_d D T g := by
    refine ⟨fun p hp => (sat p).mp ((hg p).mp hp).2,fun i hi => ?_,fun i hi x _ y _ ix iy => ?_⟩
    · obtain_dep ⟨_,x,xT,ix,_⟩ := (d i).mp hi
      exact ⟨x,xT,(edge i x).mpr ⟨hi,xT,ix⟩⟩
    · have a := ((edge i x).mp ix).2.2
      have b := ((edge i y).mp iy).2.2
      exact ff.2.2 i (low i hi) x (ff.bound_l a).2 y (ff.bound_l b).2 a b
  have onto x (xT : M.mem x T) : ∃ i, M.mem i D ∧ Rd_entry_d i x g := by
    let σ : Env M 2 := ⟨Fin.cases x (fun _ => f),fun _ => f⟩
    let ψ : UnarySchema 2 := {code := closedₛ rd_entry0_m .newest (.bound 1) (.bound 2)}
    obtain_dep ⟨A,hA⟩ := sep ψ σ ω
    have a i : M.mem i A ↔ M.mem i ω ∧ Rd_entry_d i x f :=
      (hA i).trans (and_congr_right fun _ => readₛ rd_entry0_sat_l ext (σ.push i) ..)
    obtain_dep ⟨i,hi,min⟩ := o.wellOrder.least A (fun j hj => ((a j).mp hj).1)
      ((sur x (sub x xT)).imp fun j hj => (a j).mpr hj)
    have iw := ((a i).mp hi).1
    have ix := ((a i).mp hi).2
    have first j (ji : M.mem j i) (jx : Rd_entry_d j x f) : False := by
      have jw := o.transitive i iw j ji
      rcases min j ((a j).mpr ⟨jw,jx⟩) with same | ij
      · exact o.wellOrder.linear.irrefl i iw (ext.eq_of_same_members i j same ▸ ji)
      · exact o.wellOrder.linear.irrefl i iw (o.wellOrder.linear.trans i iw j jw i iw ij ji)
    exact ⟨i,(d i).mpr ⟨iw,x,xT,ix,first⟩,(val i x).mpr ⟨xT,ix,first⟩⟩
  have inj i j x (ix : Rd_entry_d i x g) (jx : Rd_entry_d j x g) : i = j := by
    have a := (val i x).mp ix
    have b := (val j x).mp jx
    rcases o.wellOrder.linear.compare i (ff.bound_l a.2.1).1 j (ff.bound_l b.2.1).1 with e | ij | ji
    · exact ext.eq_of_same_members i j e
    · exact (b.2.2 i ij a.2.1).elim
    · exact (a.2.2 j ji b.2.1).elim
  obtain_dep ⟨R,_,typed,iso⟩ := wc_numeric_matrix_l ext pair (fun φ ρ A => sep φ.toUnarySchema ρ A) low square tr fn onto inj
  exact_pack ⟨D,R,g,low,iso,typed,val⟩

end YesMetaZFC.SetTheory
