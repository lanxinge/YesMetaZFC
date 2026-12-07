import YesMetaZFC.SetTheory.Pmax.Closure.CanonicalQuotient
import YesMetaZFC.Model.Forcing.Ground.TreeShift
import YesMetaZFC.SetTheory.Ideal.Syntax

/-! # 原行理想的实际并 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Ideal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (K : M.Models KP)
local_alias "I" => kp_pair_l K

/-- 原理想在自己的传递工作行中满足的条件。 -/
noncomputable def Cl_ideal_row_d (κ D J : M.Domain) : Prop :=
  ∃ c R, M.TransitiveSet D ∧ ∃ src : Smem_d I c D R,
    (smdl_structure_l I (R := R) src.1.2.1).Models KP ∧
    let L := smdl_structure_l I (R := R) src.1.2.1
    ∃ k j : L.Domain, k.val = κ ∧ j.val = J ∧ Id_ideal_d k j ∧ Id_normal_d k j

/-- 并理想的向下封闭及正规性只针对并模型中真实存在的集合和函数。 -/
structure Cl_union_ideal_d (X κ J : M.Domain) : Prop where
  critical_mem : M.mem κ X
  closed : Rd_closed_d X
  inSource : M.MemberSubset J X
  bounds : ∀ A, M.mem A J → M.MemberSubset A κ
  empty : ∃ z, M.mem z J ∧ ∀ x, ¬ M.mem x z
  proper : ¬ M.mem κ J
  down : ∀ A B, M.mem A J → M.mem B X → M.MemberSubset B A → M.mem B J
  join : ∀ A B, M.mem A J → M.mem B J → ∃ C, M.mem C J ∧
    ∀ x, M.mem x C ↔ M.mem x A ∨ M.mem x B
  press : ∀ A f, M.mem A X → M.mem f X → Id_pos_d κ J A → Fn0_d A κ f →
    (∀ x y, M.mem x A → Rd_entry_d x y f → M.mem y x) →
    ∃ y B, M.mem y κ ∧ M.mem B X ∧ Id_pos_d κ J B ∧
      ∀ x, M.mem x B ↔ M.mem x A ∧ Rd_entry_d x y f

private theorem cl_union_ideal_cover_l {X κ J : M.Domain} (js : M.MemberSubset J X)
    (cover : ∀ v : List M.Domain, (∀ a, a ∈ v → M.mem a X) →
      ∃ D U, M.MemberSubset D X ∧ (∀ a, a ∈ v → M.mem a D) ∧
        Cl_ideal_row_d K κ D U ∧ ∀ a, M.mem a D → (M.mem a J ↔ M.mem a U)) :
    Cl_union_ideal_d X κ J := by
  obtain_dep ⟨D,U,sub,_,⟨c,R,tr,src,kp,κ₀,J₀,eq,jeq,ideal,_⟩,trace⟩ :=
    cover [] (fun _ h => (List.not_mem_nil h).elim)
  let L := smdl_structure_l I (R := R) src.1.2.1
  have mem (u v : L.Domain) := smem_member_l I src.1 src.2 u v
  have critical : M.mem κ D := Eq.mp (congrArg (fun x => M.mem x D) eq) κ₀.property
  refine_pack ⟨sub κ critical,?_,js,?_,?_,?_,?_,?_,?_⟩
  · intro k a b c aX bX cX y val
    obtain_dep ⟨E,W,s,own,⟨d,R,tr',src',kp',_,_,_,_,_,_⟩,_⟩ :=
      cover [a,b,c] (by simpa using ⟨aX,bX,cX⟩)
    exact s y (il_rudimentary_of_kp_l K src' tr' kp' k a b c (own a (by simp)) (own b (by simp)) (own c (by simp)) y val)
  · intro A aJ x xa
    obtain_dep ⟨E,W,_,own,⟨d,S,tr',src',_,k,j,ek,ej,id,_⟩,read⟩ := cover [A] (by simpa using js A aJ)
    let L' := smdl_structure_l I (R := S) src'.1.2.1
    let a : L'.Domain := ⟨A,own A (by simp)⟩
    let u : L'.Domain := ⟨x,tr' A a.property x xa⟩
    have mem' (v w : L'.Domain) := smem_member_l I src'.1 src'.2 v w
    have ah := (read A a.property).mp aJ
    have h : M.mem A j.val := ej.symm ▸ ah
    have uk := (mem' u k).mp (id.1.1 a ((mem' a j).mpr h) u ((mem' u a).mpr xa))
    exact Eq.mp (congrArg (M.mem x) ek) uk
  · obtain_dep ⟨z,hz,zj⟩ := ideal.1.2.1
    have zi : M.mem z.val U := Eq.mp (congrArg (M.mem z.val) jeq) ((mem z J₀).mp zj)
    refine ⟨z.val,(trace z.val z.property).mpr zi,fun x hx => ?_⟩
    let x₀ : L.Domain := ⟨x,tr z.val z.property x hx⟩
    exact hz x₀ ((mem x₀ z).mpr hx)
  · intro h
    have kj := (trace κ critical).mp h
    have kj' : M.mem κ₀.val J₀.val := by
      rw [eq,jeq]
      exact kj
    exact ideal.2 ((mem κ₀ J₀).mpr kj')
  · intro A B aJ bX ba
    obtain_dep ⟨E,W,_,own,⟨d,S,tr',src',_,k,j,_,ej,id,_⟩,read⟩ :=
      cover [A,B] (by simpa using ⟨js A aJ,bX⟩)
    let L' := smdl_structure_l I (R := S) src'.1.2.1
    let a : L'.Domain := ⟨A,own A (by simp)⟩
    let b : L'.Domain := ⟨B,own B (by simp)⟩
    have mem' (v w : L'.Domain) := smem_member_l I src'.1 src'.2 v w
    have aj : M.mem A j.val := ej.symm ▸ (read A a.property).mp aJ
    have bj := (mem' b j).mp (id.1.2.2.1 a b ((mem' a j).mpr aj)
      (fun x hx => (mem' x a).mpr (ba x.val ((mem' x b).mp hx))))
    exact (read B b.property).mpr (ej ▸ bj)
  · intro A B aJ bJ
    obtain_dep ⟨E,W,_,own,⟨d,S,tr',src',_,k,j,_,ej,id,_⟩,read⟩ :=
      cover [A,B] (by simpa using ⟨js A aJ,js B bJ⟩)
    let L' := smdl_structure_l I (R := S) src'.1.2.1
    let a : L'.Domain := ⟨A,own A (by simp)⟩
    let b : L'.Domain := ⟨B,own B (by simp)⟩
    have mem' (v w : L'.Domain) := smem_member_l I src'.1 src'.2 v w
    have aj : M.mem A j.val := ej.symm ▸ (read A a.property).mp aJ
    have bj : M.mem B j.val := ej.symm ▸ (read B b.property).mp bJ
    obtain_dep ⟨u,uj,un⟩ := id.1.2.2.2 a b ((mem' a j).mpr aj) ((mem' b j).mpr bj)
    refine ⟨u.val,(read u.val u.property).mpr (ej ▸ (mem' u j).mp uj),fun x => ⟨?_,?_⟩⟩
    · intro xu
      let v : L'.Domain := ⟨x,tr' u.val u.property x xu⟩
      exact ((un v).mp ((mem' v u).mpr xu)).imp ((mem' v a).mp) ((mem' v b).mp)
    · intro hx
      let v : L'.Domain := ⟨x,hx.elim (tr' A a.property x) (tr' B b.property x)⟩
      exact (mem' v u).mp ((un v).mpr (hx.imp ((mem' v a).mpr) ((mem' v b).mpr)))
  · intro A f aX fX pos fn reg
    obtain_dep ⟨E,W,s,own,⟨d,S,tr',src',kp',k,j,ek,ej,_,normal⟩,read⟩ :=
      cover [A,f] (by simpa using ⟨aX,fX⟩)
    let L' := smdl_structure_l I (R := S) src'.1.2.1
    let a : L'.Domain := ⟨A,own A (by simp)⟩
    let g : L'.Domain := ⟨f,own f (by simp)⟩
    let e : L'.Domain → M.Domain := Subtype.val
    have mem' (v w : L'.Domain) := smem_member_l I src'.1 src'.2 v w
    have ei : Function.Injective e := fun _ _ h => Subtype.ext h
    have full := smem_full_l I src' tr'
    have edge := image_entry_iff_l e ei full (KP.exists_pair kp') K.1
    have aps : M.MemberSubset A k.val := ek.symm ▸ pos.1
    have aP : Id_pos_d k j a := ⟨(image_subset_iff_l e ei full).mp aps,
      fun h => pos.2 ((read A a.property).mpr (ej ▸ (mem' a j).mp h))⟩
    let ρ : Env L' 3 := ⟨fun i => [a,k,g].get i,fun _ => a⟩
    have fo : Fn0_d A k.val f := ek.symm ▸ fn
    have fn' : Fn0_d a k g := (fn0_sat_l kp'.1 ρ (.bound 0) (.bound 1) (.bound 2)).mp
      ((smem_delta_image_l I src' tr' (fn0_delta_l ..) ρ).mpr
        ((fn0_sat_l K.1 (image_env_l e ρ) (.bound 0) (.bound 1) (.bound 2)).mpr fo))
    obtain_dep ⟨y,B,yk,bP,fiber⟩ := normal a g aP fn'
      (fun u v ua uv => (mem' v u).mpr (reg u.val v.val ((mem' u a).mp ua) ((edge u v g).mp uv)))
    refine_pack ⟨y.val, B.val, ek ▸ (mem' y k).mp yk,s B.val B.property, ⟨ek ▸ (image_subset_iff_l e ei full).mpr bP.1,
      fun h => bP.2 ((mem' B j).mpr (ej.symm ▸ (read B.val B.property).mp h))⟩,fun x => ⟨?_,?_⟩⟩
    · intro xb
      let u : L'.Domain := ⟨x,tr' B.val B.property x xb⟩
      obtain_dep ⟨ua,uy⟩ := (fiber u).mp ((mem' u B).mpr xb)
      exact ⟨(mem' u a).mp ua,(edge u y g).mp uy⟩
    · rintro ⟨xa,xy⟩
      let u : L'.Domain := ⟨x,tr' A a.property x xa⟩
      exact (mem' u B).mp ((fiber u).mpr ⟨(mem' u a).mpr xa,(edge u y g).mpr xy⟩)

/-- 从实际行表和理想表形成原理想诸值的并，并恢复它在每一行上的精确限制。 -/
theorem cl_chain_union_ideal_l {α T G X κ : M.Domain}
    (oa : M.IsOrdinal α) (ne : ∃ i, M.mem i α) (fn : M.IsSetFunction I T) (dom : M.IsDomainOf I α T)
    (ig : M.IsSetFunction I G) (gd : M.IsDomainOf I α G)
    (union : ∀ x, M.mem x X ↔ ∃ i, M.mem i α ∧ ∃ D, Rd_entry_d i D T ∧ M.mem x D)
    (nested : ∀ i j D E, M.mem i j → Rd_entry_d i D T → Rd_entry_d j E T → M.MemberSubset D E)
    (model : ∀ i D U, Rd_entry_d i D T → Rd_entry_d i U G → Cl_ideal_row_d K κ D U)
    (compatible : ∀ i j D U V, M.mem i j → Rd_entry_d i D T → Rd_entry_d i U G → Rd_entry_d j V G →
      ∀ A, M.mem A D → (M.mem A U ↔ M.mem A V)) :
    ∃ J, Cl_union_ideal_d X κ J ∧
      (∀ A, M.mem A J ↔ ∃ i U, Rd_entry_d i U G ∧ M.mem A U) ∧
      ∀ i D U A, Rd_entry_d i D T → Rd_entry_d i U G → M.mem A D → (M.mem A J ↔ M.mem A U) := by
  obtain_dep ⟨Y,range⟩ := rd_fun_exists_l K .range G G G
  obtain_dep ⟨J,un⟩ := KP.exists_union K Y
  have read A : M.mem A J ↔ ∃ i U, Rd_entry_d i U G ∧ M.mem A U := by
    constructor
    · intro h
      obtain_dep ⟨U,uY,au⟩ := (un A).mp h
      obtain_dep ⟨i,iu⟩ := (range U).mp uY
      exact ⟨i,U,iu,au⟩
    · rintro ⟨i,U,iu,au⟩
      exact (un A).mpr ⟨U,(range U).mpr ⟨i,iu⟩,au⟩
  have owned {i E V A} (iE : Rd_entry_d i E T) (iv : Rd_entry_d i V G) (av : M.mem A V) : M.mem A E := by
    obtain_dep ⟨c,R,tr,src,_,k,j,_,ej,_,_⟩ := model i E V iE iv
    exact tr V (ej ▸ j.property) A av
  have trace i D U A (id : Rd_entry_d i D T) (iu : Rd_entry_d i U G) (ad : M.mem A D) :
      M.mem A J ↔ M.mem A U := by
    refine ⟨fun h => ?_,fun au => (read A).mpr ⟨i,U,iu,au⟩⟩
    obtain_dep ⟨j,V,jv,av⟩ := (read A).mp h
    have iα := (gd i).mpr ⟨U,iu⟩
    have jα := (gd j).mpr ⟨V,jv⟩
    rcases oa.wellOrder.linear.compare i iα j jα with same | ij | ji
    · have eq := K.1.eq_of_same_members i j same
      exact ig.2 i V U (eq.symm ▸ jv) iu ▸ av
    · exact (compatible i j D U V ij id iu jv A ad).mpr av
    · obtain_dep ⟨E,je⟩ := (dom j).mp jα
      exact (compatible j i E V U ji je jv iu A (owned je jv av)).mp av
  have js : M.MemberSubset J X := by
    intro A aJ
    obtain_dep ⟨i,U,iu,au⟩ := (read A).mp aJ
    have iα := (gd i).mpr ⟨U,iu⟩
    obtain_dep ⟨D,id⟩ := (dom i).mp iα
    exact (union A).mpr ⟨i,iα,D,id,owned id iu au⟩
  refine ⟨J,cl_union_ideal_cover_l K js (fun v h => ?_),read,trace⟩
  obtain_dep ⟨i,D,iα,id,own⟩ := cl_chain_finite_row_l K oa ne fn dom union nested v h
  obtain_dep ⟨U,iu⟩ := (gd i).mp iα
  exact_pack ⟨D,U,fun x xd => (union x).mpr ⟨i,iα,D,id,xd⟩,own,model i D U id iu,fun A => trace i D U A id iu⟩

end YesMetaZFC.SetTheory.Pmax
