import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureSuccessorCopy
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureTraceCopy

/-! # 单测度超幂的商复制

逐点有界真值的搬运保持代表的几乎处处等同，也保持商上的隶属。由相同原像的
所有代表给出的目标商类相同，因此复制在实际商载体上是一张集合图。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal FilterZF
universe u
variable {M : Structure.{u}}

private noncomputable def dj_copy_eq_m : Formula 1 2 := Formula.extensionalEq (.bound 0) (.bound 1)
private def dj_copy_mem_m : Formula 1 2 := .mem (.bound 0) (.bound 1)

private theorem dj_rep_eq_holds_l (Z : M.Models ZF) {D X U F H : M.Domain}
    (h : Base_d D U) (hf : Fn0_d D X F) :
    Rp_eq_d X U F H ↔ Dj_holds_d U (Fin.cases F (fun _ => H)) dj_copy_eq_m := by
  apply dj_large_congr_l h
  intro i _
  constructor
  · rintro ⟨x,_,fx,hx⟩
    exact ⟨Fin.cases x (fun _ => x),Fin.cases fx (fun _ => hx),
      (Formula.satisfies_extensionalEq_iff_eq Z.1 ..).mpr rfl⟩
  · rintro ⟨v,rep,read⟩
    have eq : v 0 = v 1 := (Formula.satisfies_extensionalEq_iff_eq Z.1 ..).mp read
    have fx : Rd_entry_d i (v 0) F := rep 0
    have hx : Rd_entry_d i (v 1) H := rep 1
    exact ⟨v 0,(hf.bound_l fx).2,fx,eq.symm ▸ hx⟩

private theorem dj_rep_mem_holds_l (Z : M.Models ZF) {D X U R c G p C T F H x y : M.Domain}
    (m : Rp_model_d (kp_pair_l (ZF.modelsKP Z)) D X U R c G p C T)
    (raw : ∀ x y, Rd_entry_d x y R ↔ M.mem x X ∧ M.mem y X ∧ M.mem x y)
    (h : Base_d D U) (fx : Rd_entry_d F x p) (hy : Rd_entry_d H y p) :
    Rd_entry_d x y T ↔ Dj_holds_d U (Fin.cases F (fun _ => H)) dj_copy_mem_m := by
  let v : {z // M.mem z C} := ⟨x,m.map.projection.output_mem_of_pairMember fx⟩
  let w : {z // M.mem z C} := ⟨y,m.map.projection.output_mem_of_pairMember hy⟩
  let η : Env (Dj_quotient_l Z m) 2 := ⟨Fin.cases v (fun _ => w),fun _ => v⟩
  exact (Formula.satisfies_mem_iff η (.bound 0) (.bound 1)).symm.trans
    (dj_transfer_mem_l Z m raw h (.bound 0) (.bound 1) rfl rfl _ η (Fin.cases fx (fun _ => hy)))

variable (e : Extensional M) in
private set_predicate Dj_copy_edge_d / dj_copy_edge_m (p₀ j p x y) in M using e :=
  ⟪∃ F H, rd_entry0_sat_l(F,x,p₀) ∧ rd_entry0_sat_l(F,H,j) ∧ rd_entry0_sat_l(H,y,p)⟫

/-- 原图在两个真实超幂商之间诱导单射，保持并反射商隶属。 -/
theorem Dj_raw_d.copy_l (Z : M.Models ZF)
    {d Y B r₀ c₀ G₀ p₀ C₀ T₀ D X U r c G p C T A P a e V e' S j : M.Domain}
    (raw₀ : Dj_raw_d d Y B r₀ c₀ G₀ p₀ C₀ T₀) (raw : Dj_raw_d D X U r c G p C T)
    (oa : M.IsOrdinal a) (hy : Ja_value_d B a Y) (tx : M.TransitiveSet X)
    (hB : Sf_ultra_d Y d B) (hU : Sf_ultra_d X D U)
    (sy : Dj_stage_model_d (kp_pair_l (ZF.modelsKP Z)) Y B e P V)
    (sx : Dj_stage_model_d (kp_pair_l (ZF.modelsKP Z)) X U e' A S)
    (g : Spred_s0map_d (kp_pair_l (ZF.modelsKP Z)) e V e' S j sy.2.1 sx.2.1)
    (dd : Rd_entry_d d D j) :
    ∃ q, M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) q C₀ C ∧
      (∀ x y, Rd_entry_d x y q ↔ ∃ F H, Rd_entry_d F x p₀ ∧ Rd_entry_d F H j ∧ Rd_entry_d H y p) ∧
      ∀ x y u v, Rd_entry_d x u q → Rd_entry_d y v q → (Rd_entry_d x y T₀ ↔ Rd_entry_d u v T) := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  have m₀ := (rp_model0_iff_l k).mp raw₀.2.2.2
  have m := (rp_model0_iff_l k).mp raw.2.2.2
  have compare {F H F' H' x y x' y'} (fx : Rd_entry_d F x p₀) (hy' : Rd_entry_d H y p₀)
      (ff : Rd_entry_d F F' j) (hh : Rd_entry_d H H' j) (fx' : Rd_entry_d F' x' p) (hy'' : Rd_entry_d H' y' p) :
      x = y ↔ x' = y' := by
    calc
      x = y ↔ Rp_eq_d Y B F H := rp_kernel_l I Z.1 hB.base m₀.map fx hy'
      _ ↔ Dj_holds_d B (Fin.cases F (fun _ => H)) dj_copy_eq_m :=
        dj_rep_eq_holds_l Z hB.base (m₀.map.functions F (m₀.map.projection.input_mem_of_pairMember fx))
      _ ↔ Dj_holds_d U (Fin.cases F' (fun _ => H')) dj_copy_eq_m :=
        dj_holds_copy_l Z oa hy tx hB hU sy sx g dd (Fin.cases ff (fun _ => hh)) _
          (.atom ..) ((Formula.extensionalEq_freeClosed_iff ..).mpr ⟨rfl,rfl⟩)
      _ ↔ Rp_eq_d X U F' H' :=
        (dj_rep_eq_holds_l Z hU.base (m.map.functions F' (m.map.projection.input_mem_of_pairMember fx'))).symm
      _ ↔ x' = y' := (rp_kernel_l I Z.1 hU.base m.map fx' hy'').symm
  let ψ : BinarySchema 3 := {code := closedₛ dj_copy_edge_m (.bound 2) (.bound 3) (.bound 4) (.bound 1) .newest}
  let ρ : Env M 3 := ⟨fun i => [p₀,j,p].get i,fun _ => p₀⟩
  have sat x y : ψ.denote ρ x y ↔ Dj_copy_edge_d p₀ j p x y := by
    simp only [ψ,schema_read,dj_copy_edge_sat_l k.1]
    rfl
  have total x (hx : M.mem x C₀) : ∃ y, ψ.denote ρ x y := by
    obtain_dep ⟨F,fx⟩ := (m₀.map.range x).mp hx
    have fG := m₀.map.projection.input_mem_of_pairMember fx
    obtain_dep ⟨F',_,ff⟩ := g.inject.1.2.2 F ((raw₀.2.2.1 F).mp fG).1
    obtain_dep ⟨y,_,fy⟩ := m.map.projection.2.2 F' (raw₀.copy_rep_l Z raw hy tx sy.2 sx.2 g dd fG ff)
    exact ⟨y,(sat x y).mpr ⟨F,F',fx,ff,fy⟩⟩
  obtain_dep ⟨q,hq,edges⟩ := ZF.exists_setFunctionFromTo_of_denote Z I ψ ρ (target := C) total
    (fun x _ y z yy zz => by
      obtain_dep ⟨F,F',fx,ff,fy⟩ := (sat x y).mp yy
      obtain_dep ⟨H,H',hx,hh,hz⟩ := (sat x z).mp zz
      exact (compare fx hx ff hh fy hz).mp rfl)
    (fun x y _ hy => ((sat x y).mp hy).elim fun _ ⟨_,_,_,hy'⟩ => m.map.projection.output_mem_of_pairMember hy')
  have edge x y : Rd_entry_d x y q ↔ Dj_copy_edge_d p₀ j p x y :=
    ((edges x y).trans (and_congr_right fun _ => sat x y)).trans
      ⟨And.right,fun h => ⟨h.elim fun _ ⟨_,fx,_,_⟩ => m₀.map.projection.output_mem_of_pairMember fx,h⟩⟩
  refine ⟨q,⟨hq,?_⟩,edge,?_⟩
  · intro x y z xz yz
    obtain_dep ⟨F,F',fx,ff,fz⟩ := (edge x z).mp xz
    obtain_dep ⟨H,H',hy',hh,hz⟩ := (edge y z).mp yz
    exact (compare fx hy' ff hh fz hz).mpr rfl
  · intro x y u v xu yv
    obtain_dep ⟨F,F',fx,ff,fu⟩ := (edge x u).mp xu
    obtain_dep ⟨H,H',hy',hh,hv⟩ := (edge y v).mp yv
    exact (dj_rep_mem_holds_l Z m₀ raw₀.2.1 hB.base fx hy').trans
      ((dj_holds_copy_l Z oa hy tx hB hU sy sx g dd (Fin.cases ff (fun _ => hh)) dj_copy_mem_m (.mem ..) ⟨rfl,rfl⟩).trans
        (dj_rep_mem_holds_l Z m raw.2.1 hU.base fu hv).symm)

end YesMetaZFC.SetTheory.InnerModel
