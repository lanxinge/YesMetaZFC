import YesMetaZFC.SetTheory.LargeCardinal.Extender.RawCopyMaps
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Step

/-! # 活动边共同层的同时坍塌 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 所属与父模型同时改用双射呈示，共同层的全前驱及有限幂两侧的
全部子集对应沿原共同图搬运。新的共同图逐点是原图的共轭。 -/
theoremₛ Er_agree_d.conjugate_l
    {ω c X R d Y S c' X' R' d' Y' S' σ π κ κ' z z' Γ k}
    (hw : M.IsOmega ω) (mx : Smdl_d I c X R) (my : Smdl_d I d Y S)
    (mx' : Smdl_d I c' X' R') (my' : Smdl_d I d' Y' S')
    (sx : Smap_d I ω c c' X X' σ) (sy : Smap_d I ω d d' Y Y' π)
    (bx : M.IsSetBijectionFromTo I σ X X') (by₀ : M.IsSetBijectionFromTo I π Y Y')
    (hκ : Rd_entry_d κ κ' σ)
    (digits : ∀ n m', Rd_entry_d n m' z' ↔ ∃ m, Rd_entry_d n m z ∧ Rd_entry_d m m' σ)
    (a : Er_agree_d I ω X R κ z Γ Y S k) :
    ∃ Γ' k', Er_agree_d I ω X' R' κ' z' Γ' Y' S' k' ∧
      ∀ x' y', Rd_entry_d x' y' k' ↔
        ∃ x y, Rd_entry_d x y k ∧ Rd_entry_d x x' σ ∧ Rd_entry_d y y' π := by
  obtainₛ r, hr := ⟪σ ↾ Γ⟫ using I
  have fr : M.IsSetFunctionFromTo I r Γ X' := hr.isSetFunctionFromTo bx.1.1 a.domain
  obtainₛ Γ', range := ⟪ranₛ(r)⟫
  have carrier x' : M.mem x' Γ' ↔ ∃ x, M.mem x Γ ∧ Rd_entry_d x x' σ := by
    exact (range x').trans (exists_congr fun x => hr.2 x x')
  have br : M.IsSetBijectionFromTo I r Γ Γ' :=
    ⟨⟨⟨fr.1,fr.2.1,fun x hx => by
        chaseₛ⟩,
      fun x y v hx hy => bx.1.2 x y v ((hr.2 x v).mp hx).2 ((hr.2 y v).mp hy).2⟩,
      fun y hy => ((range y).mp hy).imp fun x hx => ⟨(fr.input_mem_of_pairMember hx),hx⟩⟩
  obtainₛ s, bs, inv := ⟪invₛ(r)⟫ via br
  obtainₛ t, ft, ts := ⟪k ∘ s⟫ via bs.1.1, a.injection.1
  obtain_dep ⟨k',fk,ks⟩ := ZF.exists_compositionFunction Z I ft by₀.1.1
  have graph x' y' : Rd_entry_d x' y' k' ↔
      ∃ x y, Rd_entry_d x y k ∧ Rd_entry_d x x' σ ∧ Rd_entry_d y y' π := by
    constructor
    · chaseₛ
    · chaseₛ [a.injection, hr]
  have rx {x y x' y'} (hx : Rd_entry_d x x' σ) (hy : Rd_entry_d y y' σ) :=
    sx.relation_l I Z hw mx mx' hx hy
  have ry {x y x' y'} (hx : Rd_entry_d x x' π) (hy : Rd_entry_d y y' π) :=
    sy.relation_l I Z hw my my' hx hy
  refine ⟨Γ',k',⟨?_,?_,⟨fk,?_⟩,?_,(carrier κ').mpr ⟨κ,a.critical,hκ⟩,?_⟩,graph⟩
  · chaseₛ
  · intro x' y' hx' hy' hyx'
    obtain_dep ⟨x,hx,xx⟩ := (carrier x').mp hx'
    obtain_dep ⟨y,hy,yy⟩ := bx.2 y' hy'
    exact (carrier y').mpr ⟨y,a.downward x y hx hy ((rx yy xx).mpr hyx'),yy⟩
  · chaseₛ [by₀.1, a.injection, bx.1.1.1]
  · intro x' y' hxy v'
    obtain_dep ⟨x,y,xy,xx,yy⟩ := (graph x' y').mp hxy
    constructor
    · intro hv'
      obtain_dep ⟨v,_,vv⟩ := by₀.2 v' (my'.2.2.2 v' y' hv').1
      obtain_dep ⟨s,sx₀,sv⟩ := (a.predecessors x y xy v).mp ((ry vv yy).mpr hv')
      chaseₛ [bx.1.1.2, mx.2.2]
    · chaseₛ [graph, ry, a.predecessors, rx]
  · intro n m' d' hn nm' p'
    obtain_dep ⟨m,nm,mm⟩ := (digits n m').mp nm'
    obtain_dep ⟨d,_,dd⟩ := bx.2 d' (p'.elim fun h _ => h 0)
    have p : Er_space_d I X R κ m d := Rr_truth_d.pull_l I Z hw mx mx' sx
      (by simp -implicitDefEqProofs) p' (Fin.cases dd (Fin.cases mm (fun _ => hκ)))
    obtain_dep ⟨e,de,left,right⟩ := a.powers n m d hn nm p
    obtain_dep ⟨e',_,ee⟩ := by₀.1.1.2.2 e (a.injection.1.output_mem_of_pairMember de)
    refine ⟨e',(graph d' e').mpr ⟨d,e,de,dd,ee⟩,?_,?_⟩
    · intro A' hA' sub
      obtain_dep ⟨A,hA,AA⟩ := bx.2 A' hA'
      apply (carrier A').mpr
      refine ⟨A,left A hA ?_,AA⟩
      chaseₛ
    · intro B' hB' sub
      obtain_dep ⟨B,hB,BB⟩ := by₀.2 B' hB'
      obtain ⟨A,AB⟩ := right B hB (fun x hx xB => by
        obtain_dep ⟨x',hx',xx⟩ := by₀.1.1.2.2 x hx
        exact (ry xx ee).mpr (sub x' hx' ((ry xx BB).mp xB)))
      chaseₛ [bx.1.1.2, a.injection]

end YesMetaZFC.SetTheory.LargeCardinal
