import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateCofinalImage

/-! # 共尾有界图的右消去

r 的像包含于 g 的像时，唯一的因子 τ 保留有界公式。
若 r 共尾，将目标点沿 g 送出再取 r 像界，得到 τ 的共尾性。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω N W H σ f X V F B G μ A P D c c' π j' t' R S T ν : M.Domain}
variable {Y Y' κ ξ θ χ ζ d x y a b α β U E h t u g p q r s i j X' N' D' W' H' T' R' E' L Q γ γ' τ ρ : M.Domain}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

theoremₛ Ra_delta_map_d.factor_l (left : Ra_delta_map_d k L V r)
    (right : Ra_delta_map_d k U V g)
    (sub : ∀ x y, Rd_entry_d x y r → ∃ u, Rd_entry_d u y g) :
    ∃ τ, Ra_delta_map_d k L U τ ∧
      (∀ x u, Rd_entry_d x u τ ↔ ∃ y, Rd_entry_d x y r ∧ Rd_entry_d u y g) ∧
      (Ra_cofinal_d V r → Ra_cofinal_d U τ) := by
  obtainₛ τ,fn,read := ⟪x ∈ L ↦ u ∈ U | ∃ y, rd_entry0_sat_l(x,y,r) ∧ rd_entry0_sat_l(u,y,g)⟫ using I
  case total =>
    intro x xl
    obtain_dep ⟨y,_,xy⟩ := left.inject.1.2.2 x xl
    obtain_dep ⟨u,uy⟩ := sub x y xy
    exact ⟨u,y,xy,uy⟩
  case unique =>
    rintro x _ u v ⟨y,xy,uy⟩ ⟨z,xz,vz⟩
    obtain rfl := left.inject.1.1.2 _ _ _ xy xz
    exact right.inject.2 _ _ _ uy vz
  case bound =>
    rintro _ _ _ ⟨_,_,uy⟩
    exact right.inject.1.input_mem_of_pairMember uy
  have law x u := (read x u).trans (and_iff_right_of_imp (fun ⟨_,xy,_⟩ =>
    left.inject.1.input_mem_of_pairMember xy))
  refine ⟨τ,⟨⟨fn,?_⟩,?_⟩,law,?_⟩
  · intro x y u xu yu
    obtain_dep ⟨v,xv,uv⟩ := (law x u).mp xu
    obtain_dep ⟨w,yw,uw⟩ := (law y u).mp yu
    obtain rfl := right.inject.1.1.2 _ _ _ uv uw
    exact left.inject.2 _ _ _ xv yw
  · intro n φ hd hc ρ η val
    obtain_dep ⟨t,mid⟩ := Classical.axiomOfChoice (fun i => (law _ _).mp (val i))
    let ξ : Env M n := ⟨t,ρ.free⟩
    exact (left.delta hd hc ρ ξ (fun i => (mid i).1)).trans
      (right.delta hd hc η ξ (fun i => (mid i).2)).symm
  · intro co u hu
    obtain_dep ⟨v,hy,uv⟩ := right.inject.1.2.2 u hu
    obtain_dep ⟨x,y,xy,vy⟩ := co v hy
    obtain_dep ⟨z,zy⟩ := sub x y xy
    refine ⟨x,z,(law x z).mpr ⟨y,xy,zy⟩,?_⟩
    transferₛ from vy via right.delta using [uv,zy] reading Formula.satisfies_mem_iff

/-- 同一作用源上的移位可以只移动支撑。 -/
theoremₛ ra_identity_l (X A : M.Domain) :
    ∃ j, Ra_delta_map_d k X X j ∧ Ra_fin_map_d k X A X A j ∧
      ∀ x y, Rd_entry_d x y j ↔ M.mem x X ∧ x = y := by
  obtain_dep ⟨j,fn,read⟩ := fn0_identity_l k X
  have eq {x y} (xy : Rd_entry_d x y j) := ((read _ _).mp xy).2
  have inj : M.IsSetInjectionFromTo I j X X :=
    ⟨fn0_function_l k fn,fun _ _ _ xz yz => (eq xz).trans (eq yz).symm⟩
  refine ⟨j,⟨inj,?_⟩,⟨inj,?_,?_,?_,?_⟩,read⟩
  · intro _ φ _ hc ρ η v
    exact Formula.closed_env_l _ hc (funext fun i => eq (v i))
  · intro _ _ _ _ xu yv
    rw [eq xu,eq yv]
  · intro x y xy h
    exact eq xy ▸ h
  · intro x y z w xz yw h
    exact eq xz ▸ eq yw ▸ h
  · intro r _ _ _ _ _ _ _ _ xu yv zw ts h
    exact eq xu ▸ eq yv ▸ eq zw ▸ eq ts ▸ h

end YesMetaZFC.SetTheory.InnerModel
