import YesMetaZFC.SetTheory.Pmax.Hull.RegularCover
import YesMetaZFC.Model.Forcing.Proper.Hereditary.Correspondence

/-! # 大遗传片段在实际小泛型下的全部名称值 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l CM
local notation "I" => kp_pair_l (ZF.modelsKP Z)

/-- 固定小偏序保持大遗传片段的指标与共尾度。逆向名称通过真实正则截面取得，
    因而大指标可为奇异基数。 -/
theorem co_large_slice_generic_l {ω μ σ θ H c S Q R z b : M.Domain}
    (hw : M.IsOmega ω) (wσ : M.mem ω σ) (μσ : M.mem μ σ)
    (strong : M.IsStrongLimitCardinal I θ) (cf : M.IsCofinality I σ θ)
    (layer : H_d I θ H) (src : Smem_d I c H S) (qH : M.mem Q H)
    (size : M.CardinalLessOrEqual I Q μ)
    {G : M.Domain → Prop} (O : Cond_order_d M Q R z) (g : Generic_d M Q R z G) (bg : G b)
    (e : M.Domain → (extension_l M Z Q R z G).Domain) (ei : Function.Injective e)
    (ef : ∀ a x, (extension_l M Z Q R z G).mem x (e a) ↔ ∃ y, M.mem y a ∧ e y = x)
    (ev : ∀ a s, Check_d M b a s → Qval_d M Q R z G s (e a))
    {Y : (extension_l M Z Q R z G).Domain}
    (get : ∀ x, (extension_l M Z Q R z G).mem x Y ↔ Ng_mem_d M Q R z G H x) :
    let E := extension_l M Z Q R z G
    let J := kp_pair_l (ZF.modelsKP (preserves_zf_l O Z g))
    E.IsStrongLimitCardinal J (e θ) ∧ E.IsCofinality J (e σ) (e θ) ∧ H_d J (e θ) Y := by
  obtain ⟨f,hf⟩ := cf.hasCofinalSequence
  have lim := hf.isLimitOrdinal
  have below {a} (aσ : M.mem a σ) : M.mem a θ :=
    (cf.minimal (lim.hasCofinalOrdinalSequence_self Z I)).elim (fun eq => eq ▸ aσ)
      (fun lt => lim.1.transitive σ lt a aσ)
  refine ⟨small_strong_limit_l O CM g hw (below wσ) (below μσ) size bg e ei ef ev strong,
    small_cofinality_l O CM g hw wσ μσ size bg e ei ef ev cf,fun x => (get x).trans ⟨?_,?_⟩⟩
  · rintro ⟨t,tH,tx⟩
    exact hmem_value_l O Z g bg lim.1 ((layer t).mp tH) tx e ei ef ev
  · rintro ⟨A,τ,tA,τθ,F,hF⟩
    obtain ⟨a,aθ,rfl⟩ := (ef θ τ).mp τθ
    have aH := ZF.h_ordinal_l I Z lim layer aθ
    let v : Fin 2 → M.Domain := Fin.cases Q (fun _ => a)
    obtain ⟨χ,C,χθ,reg,wχ,_,cut,entry,ord⟩ := mh_regular_cover_l CM hw lim (below wσ) strong layer src
      v (Fin.cases qH (fun _ => aH))
    have ax : M.mem a χ := ord 1 (lim.1.mem aθ)
    obtain ⟨t,tc,tx⟩ := hmem_name_l O CM g hw reg wχ cut (entry 0) bg e ef ev
      ⟨A,e a,tA,(image_member_l e ei ef).mpr ax,F,hF⟩
    obtain ⟨B,ν,tB,νχ,J,hJ⟩ := (cut t).mp tc
    exact ⟨t,(layer t).mpr ⟨B,ν,tB,lim.1.transitive χ χθ ν νχ,J,hJ⟩,tx⟩

end YesMetaZFC.SetTheory.Pmax
