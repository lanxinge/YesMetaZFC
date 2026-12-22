import YesMetaZFC.SetTheory.LargeCardinal.Extender.ShiftMeasures

/-! # 用供体图逐点移动支撑

低层导出图构成交换方块时，以右侧地图在支撑界上的限制移动坐标。
完整有限支撑在供体中确有其像，该像就是逐项复合所得的支撑。
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable {ω X Y c e R S j d d' γ γ' f f' g g' P P' i x y a b r δ : M.Domain}
variable {A V n z t h H D D' F F' q p u v w : M.Domain}
variable {α β η χ μ m u' v' w' E E' B B' C J L Q s T c' r : M.Domain}
variable {U W G N ξ ζ Q' Y' T' X' V' W' H' U' A' a' b' x' y' i' m' n' k' : M.Domain}
variable {ρ σ τ γ₀ Y₀ S₀ W₀ D₀ U₀ A₀ X₀ V₀ H₀ d₀ b₀ j₀ : M.Domain}
variable {J' r' ζ' π κ ν θ τ' h' L' N' ι G' T₀ α' δ' C' R' p' q' : M.Domain}
variable {E₀ q₀ r₀ t₀ t₁ y₀ y₁ z₀ z₁ x₀ x₁ p₀ p₁ q₁ C₀ C₁ r₁ e₀ e₁ G₀ G₁ J₀ J₁ : M.Domain}

variable (tw : M.TransitiveSet W) (donor : Ra_delta_map_d k W W' h) (zz : Rd_entry_d ζ ζ' h)
include tw donor zz

theoremₛ ew_coordinates_l : ∃ s, Co_inj0_d ζ ζ' s ∧ M.IsRestrictionOf I s h ζ := by
  have zw := donor.inject.1.input_mem_of_pairMember zz
  obtainₛ s,res := ⟪h ↾ ζ⟫ using I
  have fn := res.isSetFunctionFromTo donor.inject.1 (tw _ zw)
  refine ⟨s,(co_inj0_iff_l k).mpr ⟨fn0_function_l k ((fn0_of_function_l k fn).retarget_l ?_),
    fun x y z xz yz => donor.inject.2 x y z ((res.2 x z).mp xz).2 ((res.2 y z).mp yz).2⟩,res⟩
  intro x y xy
  obtain ⟨xz,e⟩ := (res.2 x y).mp xy
  transferₛ from xz via donor.delta using [e,zz] reading Formula.satisfies_mem_iff

variable (hw : M.IsOmega ω) (cl : Rd_closed_d W)
include hw cl

theoremₛ ew_moved_sequence_l (res : M.IsRestrictionOf I s h ζ)
    (nw : M.mem n ω) (ha : Fn0_d n ζ a) (ab : Cp0_d n ζ ζ' a s b) : Rd_entry_d a b h := by
  have zw := donor.inject.1.input_mem_of_pairMember zz
  have aw := rd_finite_seq_mem_l Z hw cl zw nw (fn0_function_l k (ha.mono_target_l (tw _ zw)))
  have fixed i (iw : M.mem i ω) := donor.natural_l Z hw tw iw (cl.naturals_l Z hw zw i iw)
  obtain_dep ⟨c,_,ac⟩ := donor.inject.1.2.2 a aw
  have fc : Fn0_d n ζ' c := by
    transferₛ from ha via donor.delta using [fixed _ nw,zz,ac,fn0_delta_l] reading fn0_sat_l
  have eq : c = b := by
    refine fc.ext_l Z.1 ab.1 fun i ni => ?_
    obtain_dep ⟨x,_,y,_,ix,xy,iy⟩ := ab.2 i ni
    refine ⟨y,?_,iy⟩
    have ii := fixed _ (hw.transitive k n nw i ni)
    have image := ((res.2 x y).mp xy).2
    transferₛ from ix via donor.delta using [ii,image,ac,rd_entry0_delta_l] reading rd_entry0_sat_l
  exact eq ▸ ac

theoremₛ Es_family_d.coordinates_l (tv : M.TransitiveSet V) (wv : M.MemberSubset ω V)
    (map : Ra_delta_map_d k V Y π) (step : Rd_entry_d d δ π)
    (right : Ra_delta_map_d k Y X j₀)
    (comm : ∀ x y u v, Rd_entry_d x y π → Rd_entry_d x u j → Rd_entry_d y v j₀ → Rd_entry_d u v h)
    (seq : Fseq_space_d I ω ζ S) (fam : Es_family_d I j d ζ S F)
    (seq' : Fseq_space_d I ω ζ' S₀) (fam' : Es_family_d I j₀ δ ζ' S₀ F') :
    ∃ s, Co_inj0_d ζ ζ' s ∧ M.IsRestrictionOf I s h ζ ∧ Ew_push_d ω ζ ζ' F F' π s := by
  obtain_dep ⟨s,inj,res⟩ := ew_coordinates_l Z tw donor zz
  refine ⟨s,inj,res,?_⟩
  intro n a b T U nw ha ab tu hit
  have hb := ew_move_inj_l k ha inj ab
  have moved := ew_moved_sequence_l Z tw donor zz hw cl res nw ha.1 ab
  obtain_dep ⟨ar,P,tp,ap⟩ := (fam.trace_l Z seq V n nw a ha T
    (map.inject.1.input_mem_of_pairMember tu)).mp hit
  obtain_dep ⟨Q,_,uq⟩ := right.inject.1.2.2 U (map.inject.1.output_mem_of_pairMember tu)
  have pq := comm T U P Q tu tp uq
  have nn := map.natural_l Z hw tv nw (wv _ nw)
  refine ⟨U,(fam'.trace_l Z seq' Y n nw b hb U (map.inject.1.output_mem_of_pairMember tu)).mpr
    ⟨?_,Q,uq,?_⟩,fun _ h => h⟩
  · transferₛ from ar via map.delta using [step,nn,tu,eg_arity_delta_l] reading eg_arity_sat_l
  · transferₛ from ap via donor.delta using [moved,pq] reading Formula.satisfies_mem_iff

end YesMetaZFC.SetTheory.LargeCardinal
