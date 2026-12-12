import YesMetaZFC.Model.SetTheory.LevyReflection.SmallModel

/-! # 小模型逆坍塌的两种读法

反射表中的公式连接小模型的原生语义与背景真值。
有界公式还可以直接在背景中比较原像和像。
-/

namespace YesMetaZFC.SetTheory.Lr_map_d
open Definitional.Project Internal InnerModel
universe u
variable {M : Structure.{u}} {k : M.Models KP} {ω B j : M.Domain} {Φ : List Lr_formula}
variable (h : Lr_map_d k ω B j Φ)
include h
theorem ne_l : Nonempty {x // M.mem x B} := ⟨⟨ω, h.omega⟩⟩

theorem small_l {Ψ : List Lr_formula} (sub : ∀ p ∈ Ψ, p ∈ Φ) : Lr_map_d k ω B j Ψ := by
  obtain_dep ⟨c, R, d, V, S, tv, a, b, f, refl⟩ := h.graph
  exact ⟨h.trans, h.omega, h.native, c, R, d, V, S, tv, a, b, f, fun p hp => refl p (sub p hp)⟩

theorem value_l {x : M.Domain} (hx : M.mem x B) : ∃ y, Rd_entry_d x y j := by
  obtain_dep ⟨_, _, _, _, _, _, _, _, f, _⟩ := h.graph
  exact (f.1.1.2.2 x hx).imp fun _ a => a.2

theorem src_l {x y : M.Domain} (xy : Rd_entry_d x y j) : M.mem x B := by
  obtain_dep ⟨_, _, _, _, _, _, _, _, f, _⟩ := h.graph
  exact f.1.1.input_mem_of_pairMember xy

theorem unique_l {x y z : M.Domain} (xy : Rd_entry_d x y j) (xz : Rd_entry_d x z j) : y = z := by
  obtain_dep ⟨_, _, _, _, _, _, _, _, f, _⟩ := h.graph
  exact f.1.1.1.2 x y z xy xz

theorem inj_l {x y z : M.Domain} (xz : Rd_entry_d x z j) (yz : Rd_entry_d y z j) : x = y := by
  obtain_dep ⟨_, _, _, _, _, _, _, _, f, _⟩ := h.graph
  exact f.1.2 x y z xz yz

variable (Z : M.Models ZF) (hw : M.IsOmega ω)
include Z hw
local_alias "N" => rt_model_l B h.ne_l
local_alias "I" => kp_pair_l k

theorem omega_l : Rd_entry_d ω ω j := by
  obtain_dep ⟨_, _, _, _, _, tv, a, b, f, _⟩ := h.graph
  balance [f.omega_l, h.trans, h.omega]

theorem mem_l {x y u v : M.Domain} (xu : Rd_entry_d x u j) (yv : Rd_entry_d y v j) :
    M.mem x y ↔ M.mem u v := by
  obtain_dep ⟨_, _, _, _, _, _, a, b, f, _⟩ := h.graph
  balance [f.member_l]

theorem fixed_l {T : M.Domain} (tr : M.TransitiveSet T)
    (hit : ∀ x, M.mem x T → ∃ u, Rd_entry_d u x j) :
    M.MemberSubset T B ∧ ∀ x, M.mem x T → Rd_entry_d x x j := by
  obtain_dep ⟨_, _, _, _, _, _, a, b, f, _⟩ := h.graph
  exact mem_embedding_fixed_l Z h.trans f.1 (fun _ _ _ _ => h.mem_l Z hw) tr hit

theorem limit_l {a b : M.Domain} (ab : Rd_entry_d a b j) :
    M.IsLimitOrdinal a ↔ M.IsLimitOrdinal b := by
  obtain_dep ⟨_, _, _, _, _, tv, x, y, f, _⟩ := h.graph
  balance [f.limit_l, h.trans]

theorem entry_l {x y a b f g : M.Domain} (xy : Rd_entry_d x y j) (ab : Rd_entry_d a b j)
    (fg : Rd_entry_d f g j) : Rd_entry_d x a f ↔ Rd_entry_d y b g := by
  obtain_dep ⟨_, _, _, _, _, tv, s, t, q, _⟩ := h.graph
  balance [q.entry_l, h.trans]

theorem delta_l {n} (φ : Formula 1 n) (hc : φ.FreeClosed) (hd : φ.IsDelta0) (ρ η : Env M n)
    (p : ∀ i, Rd_entry_d (ρ.bound i) (η.bound i) j) :
    Formula.satisfies ρ φ ↔ Formula.satisfies η φ := by
  obtain_dep ⟨_, _, _, _, _, tv, a, b, f, _⟩ := h.graph
  balance [smap_delta_l, h.trans]

theorem sat_l {n} {φ : Formula 1 n} {hc : φ.FreeClosed} (mem : (⟨n, φ, hc⟩ : Lr_formula) ∈ Φ)
    (ρ : Env N n) (η : Env M n) (p : ∀ i, Rd_entry_d (ρ.bound i).val (η.bound i) j) :
    Formula.satisfies ρ φ ↔ Formula.satisfies η φ := by
  obtain_dep ⟨c, R, d, V, S, tv, a, b, f, refl⟩ := h.graph
  let L := smdl_structure_l I (R := S) b.1.2.1
  let τ : Env L n := ⟨fun i => ⟨η.bound i, f.1.1.output_mem_of_pairMember (p i)⟩,
    fun _ => ⟨ω, f.1.1.output_mem_of_pairMember (h.omega_l Z hw)⟩⟩
  exact (smem_formula_l I a h.ne_l φ ρ).trans
    ((smap_source_l I Z hw a.1 b.1 f φ hc ⟨ρ.bound, ρ.free⟩ τ p).trans
      (lr_model_l I b.1 b.2 tv φ hc (refl ⟨n, φ, hc⟩ mem) η τ (fun _ => rfl)).symm)

end YesMetaZFC.SetTheory.Lr_map_d
