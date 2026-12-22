import YesMetaZFC.SetTheory.InnerModel.Separation.Definable

/-! # 传递集合上的二元定义关系

集合 X 属于更大的传递 rudimentary 闭集 U 时，X 上任意一阶公式的
二元真值图都在 U 中。只需 X 自身对有序对封闭。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}} (k : M.Models KP) {X U : M.Domain}
    (tr : M.TransitiveSet X) (ne : Nonempty {x // M.mem x X})
local_alias "N" => rt_model_l X ne
include k tr

theoremₛ rt_pair_abs_l (p x y : N.Domain) : KPair_d N p x y ↔ KPair_d M p.val x.val y.val := by
  transferₛ via tr

theoremₛ rt_binary_l (cl : Rd_closed_d U) (xu : M.mem X U)
    (sub : M.MemberSubset X U) (pack : ∀ x y, M.mem x X → M.mem y X → ∃ p, M.mem p X ∧ KPair_d M p x y)
    {n} (φ : BinarySchema n) (e : Env N n) :
    ∃ R, M.mem R U ∧ ∀ x y : N.Domain, Rd_entry_d x.val y.val R ↔ φ.denote e x y := by
  let ψ : UnarySchema n := ⟨closedₛ[by simp -implicitDefEqProofs [Definitional.Formula.FreeClosed]] .existsE (.existsE (.conj
    (kpair0_m (.bound 2) (.bound 1) .newest)
    (binary_pred_m φ (fun i => .bound i.succ.succ.succ) (.bound 1) .newest)))⟩
  have sat p : ψ.denote e p ↔ ∃ x y, KPair_d N p x y ∧ φ.denote e x y := by
    simp only [ψ,schema_read,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
      kpair0_sat_l (rt_model_ext_l k.1 tr ne),binary_pred_sat_l]
    rfl
  obtain_dep ⟨R,ru,read⟩ := rt_definable_l k cl xu sub tr ne ψ e
  refine ⟨R,ru,fun x y => ⟨?_,?_⟩⟩
  · rintro ⟨p,tag,pr⟩
    obtain_dep ⟨px,hp⟩ := (read p).mp pr
    obtain_dep ⟨a,b,t,ab⟩ := (sat _).mp hp
    obtain ⟨xa,yb⟩ := kpair_injective_l M tag ((rt_pair_abs_l k tr ne _ _ _).mp t)
    obtain rfl := Subtype.ext xa
    obtain rfl := Subtype.ext yb
    exact ab
  · intro xy
    obtain_dep ⟨p,px,tag⟩ := pack _ _ x.property y.property
    let z : N.Domain := ⟨p,px⟩
    exact ⟨p,tag,(read p).mpr ⟨px,(sat z).mpr ⟨x,y,(rt_pair_abs_l k tr ne z x y).mpr tag,xy⟩⟩⟩

end YesMetaZFC.SetTheory.InnerModel
