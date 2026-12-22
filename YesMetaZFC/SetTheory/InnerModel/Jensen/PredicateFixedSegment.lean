import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaRange
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateCofinalBound

/-! # 有界初等图固定可在层内编号的序数段

若图固定 κ 及以下各点，一个以 κ 编号的集合在各成员固定时本身也固定。
对像中的任一元素，把它的编号送回原集合，再用像中编号的单射性认出该点。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {A B c e X Y R S j D E a b f g i κ ν : M.Domain}
variable (k : M.Models KP) (sx : Spred_d (kp_pair_l k) c X A R) (sy : Spred_d (kp_pair_l k) e Y B S)
    (emb : Spred_s0map_d (kp_pair_l k) c R e S j sx.1 sy.1)
    (tx : M.TransitiveSet X) (ty : M.TransitiveSet Y)
include sx sy emb tx ty

theoremₛ Spred_s0map_d.injection_l (dd : Rd_entry_d D E j) (ab : Rd_entry_d a b j)
    (fg : Rd_entry_d f g j) (inj : Co_inj0_d D a f) : Co_inj0_d E b g := by transferₛ from inj via emb

private theoremₛ fixed_fiber_l (dd : Rd_entry_d D E j) (ii : Rd_entry_d i i j)
    (fg : Rd_entry_d f g j) :
    (∃ x, M.mem x D ∧ Rd_entry_d x i f) ↔ ∃ x, M.mem x E ∧ Rd_entry_d x i g := by
  let η (x z : M.Domain) : Env M 3 := ⟨fun t => [x,i,z].get t,fun _ => z⟩
  let φ := Formula.existsMem (.newest : Term 3) (rd_entry0_m .newest (.bound 2) (.bound 3))
  have sat x z : Formula.satisfies (η x z) φ ↔ ∃ y, M.mem y x ∧ Rd_entry_d y i z := by
    simp only [φ,Formula.satisfies_existsMem_iff,rd_entry0_sat_l k.1]
    rfl
  have pair : ∀ t, Rd_entry_d ((η D f).bound t) ((η E g).bound t) j :=
    Fin.cases dd (Fin.cases ii (Fin.cases fg (fun i => i.elim0)))
  have d : φ.IsDelta0 := .existsMem _ (rd_entry0_delta_l ..)
  have cf : φ.FreeClosed := ⟨⟨rfl,rfl⟩,rd_entry0_m_freeClosed _ _ _ rfl rfl rfl⟩
  exact (sat D f).symm.trans ((emb.base_l _ k sx sy tx ty d cf _ _ pair).trans (sat E g))

variable (kk : Rd_entry_d κ κ j) (fix : ∀ i, M.mem i κ → Rd_entry_d i i j)
include kk fix

theoremₛ Spred_s0map_d.fixed_small_l (dd : Rd_entry_d D E j) (fx : M.mem f X)
    (inj : Co_inj0_d D κ f) (old : ∀ x, M.mem x D → Rd_entry_d x x j) : D = E := by
  obtain_dep ⟨g,_,fg⟩ := emb.inject.1.2.2 f fx
  have h := (co_inj0_iff_l k).mp (emb.injection_l k sx sy tx ty dd kk fg inj)
  refine k.1.eq_of_same_members D E fun x => ⟨fun xd => (emb.mem_l k sx sy (old x xd) dd).mp xd,?_⟩
  intro xe
  obtain_dep ⟨i,ik,xi⟩ := h.1.2.2 x xe
  have ii := fix i ik
  obtain_dep ⟨y,yd,yi⟩ := (fixed_fiber_l k sx sy emb tx ty dd ii fg).mpr ⟨x,xe,xi⟩
  have eq := h.2 y x i ((emb.entry_l k sx sy tx ty (old y yd) ii fg).mp yi) xi
  exact eq ▸ yd

theoremₛ Spred_s0map_d.fixed_segment_l (on : M.IsOrdinal ν) (sub : M.MemberSubset ν X)
    (num : Ra_local_size_d κ ν X) : ∀ a, M.mem a ν → Rd_entry_d a a j := by
  obtainₛ T,read := ⟪x ∈ ν | ¬ rd_entry0_sat_l(x,x,j)⟫ via₀ k
  intro a an
  apply Classical.byContradiction
  intro no
  obtain_dep ⟨d,dt,min⟩ := KP.mem_minimal_exists_d k ⟨a,(read a).mpr ⟨an,no⟩⟩
  have ⟨dn,out⟩ := (read d).mp dt
  obtain_dep ⟨b,_,db⟩ := emb.inject.1.2.2 d (sub d dn)
  obtain_dep ⟨f,fx,inj⟩ := num d dn
  have old x (xd : M.mem x d) : Rd_entry_d x x j := Classical.byContradiction fun h =>
    min x ((read x).mpr ⟨on.transitive d dn x xd,h⟩) xd
  exact out ((emb.fixed_small_l k sx sy tx ty kk fix db fx inj old).symm ▸ db)

end YesMetaZFC.SetTheory.InnerModel
