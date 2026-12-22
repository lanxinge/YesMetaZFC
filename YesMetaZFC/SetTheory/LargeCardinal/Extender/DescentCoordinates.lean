import YesMetaZFC.SetTheory.LargeCardinal.Extender.DescentSample
import YesMetaZFC.SetTheory.LargeCardinal.Extender.ShiftCoordinates

/-! # 在同一个可数坍塌上重标支撑

τ 是小壳低图 r 通过早站图 g 的因子。把 τ 的支撑经 g 逐项送出，
代表函数所在的坍塌保持不变。这样移动的低名字恰好表示 g 的像。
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
variable {F₀ σ₀ L₀ D₁ j₁ σ₁ J' r' ζ' π κ ν θ τ' h' L' N' ι G' T₀ α' δ' C' R' p' q' : M.Domain}
variable {E₀ q₀ r₀ t₀ t₁ y₀ y₁ z₀ z₁ x₀ x₁ p₀ p₁ q₁ C₀ C₁ r₁ e₀ e₁ G₀ G₁ J₀ J₁ : M.Domain}

variable (hw : M.IsOmega ω) (sample : Ew_sample_d k ω A X V d U P L Q δ j r)
    (tw : M.TransitiveSet V₀) (cw : Rd_closed_d V₀)
    (donor : Ra_delta_map_d k V₀ V g) (dd : Rd_entry_d d₀ d g)
    (small : Ra_delta_map_d k L V₀ τ) (step : Rd_entry_d δ d₀ τ)
    (triangle : ∀ x y, Rd_entry_d x y τ ↔ ∃ z, Rd_entry_d x z r ∧ Rd_entry_d y z g)
    (id : ∀ x y, Rd_entry_d x y t ↔ M.mem x U ∧ x = y)
include hw sample tw cw donor dd small step triangle id

omit step in
theoremₛ Ew_sample_d.coordinates_l (seq : Fseq_space_d I ω d₀ S₀)
    (fam : Es_family_d I τ δ d₀ S₀ F₀) (seq' : Fseq_space_d I ω d S)
    (fam' : Es_family_d I j δ d S F) :
    ∃ s, Co_inj0_d d₀ d s ∧ M.IsRestrictionOf I s g d₀ ∧ Ew_push_d ω d₀ d F₀ F t s := by
  obtain_dep ⟨b,ob,lv⟩ := sample.low_level
  have tl := ja_value_trans_l K lv
  have wl := ja_nat_subset_l Z hw lv sample.agree.index
  obtainₛ h,res := ⟪t ↾ L⟫ using I
  have read x y : Rd_entry_d x y h ↔ M.mem x L ∧ x = y := (res.2 x y).trans
    ⟨fun p => ⟨p.1,((id _ _).mp p.2).2⟩,fun p => ⟨p.1,(id _ _).mpr ⟨sample.agree.sub _ p.1,p.2⟩⟩⟩
  have inc : Ra_delta_map_d k L U h := by
    obtain_dep ⟨u,fn,ru⟩ := fn0_identity_l k L
    obtain rfl := (fn0_function_l k fn).1.1.eq_of_pairMember_iff Z.1 res.1
      (fun x y => (ru x y).trans (read x y).symm)
    refine ⟨⟨fn0_function_l k (fn.mono_target_l sample.agree.sub),fun _ _ _ x y =>
      ((read _ _).mp x).2.trans ((read _ _).mp y).2.symm⟩,?_⟩
    exact fun _ hc _ _ v => Formula.closed_env_l _ hc (funext fun i => ((read _ _).mp (v i)).2)
  have comm x y u v (xy : Rd_entry_d x y h) (xu : Rd_entry_d x u τ) (yv : Rd_entry_d y v j) :
      Rd_entry_d u v g := by
    obtain ⟨xl,rfl⟩ := (read x y).mp xy
    obtain_dep ⟨z,xz,uz⟩ := (triangle _ _).mp xu
    exact sample.low_map.inject.1.1.2 x z v xz ((sample.restriction.2 x v).mpr ⟨xl,yv⟩) ▸ uz
  obtain_dep ⟨s,inj,sg,push⟩ := fam.coordinates_l Z tw donor dd hw cw tl wl inc
    ((read _ _).mpr ⟨sample.agree.index,rfl⟩) sample.map comm seq seq' fam'
  refine ⟨s,inj,sg,push.extend_l k ?_ res⟩
  intro a D Z₀ ad zd
  obtain_dep ⟨_,_,_,_,_,cell⟩ := (fam.2.2 _ _).mp ad
  obtain_dep ⟨_,_,edge,_⟩ := (cell Z₀).mp zd
  exact small.inject.1.input_mem_of_pairMember edge

omit small step in
theoremₛ Ew_sample_d.move_low_l (res : M.IsRestrictionOf I s g d₀) (inj : Co_inj0_d d₀ d s)
    (name : Eg_denote_d ω L τ δ d₀ L p x) (xy : Rd_entry_d x y g)
    (next : Ew_node_d ω δ d U q) (move : Ew_move_d d₀ d δ t s p q) :
    Eg_denote_d ω U j δ d U q y := by
  obtain_dep ⟨n,a,f,tag,⟨nw,ha,fl,D,sp,fn⟩,u,fu,ax⟩ := name
  obtain_dep ⟨_,_,_,b,v,w,pt,qt,ab,fv,read⟩ := move
  obtain ⟨rfl,rfl,rfl⟩ := tag.unique_l pt
  obtain rfl := ((id f v).mp fv).2
  obtain_dep ⟨_,_,_,code,_,_,_,fun'⟩ := next
  obtain ⟨rfl,rfl,rfl⟩ := qt.unique_l code
  have eq : f = w := by
    refine fn.ext_l Z.1 (fun'.at_l Z.1 sp) fun z zd => ?_
    obtain_dep ⟨x,_,zx⟩ := fn.2.1 z zd
    exact ⟨x,zx,(read z x).mpr ⟨(sp z).mp zd,zx⟩⟩
  subst w
  obtain_dep ⟨z,fz,uz⟩ := (triangle f u).mp fu
  have out : Rd_entry_d b y z := by
    have moved := ew_moved_sequence_l Z tw donor dd hw cw res nw ha.1 ab
    transferₛ from ax via donor.delta using [moved,xy,uz,rd_entry0_delta_l] reading rd_entry0_sat_l
  exact ⟨n,b,f,qt,⟨nw,ew_move_inj_l k ha inj ab,sample.agree.sub _ fl,D,sp,
    fn.mono_target_l sample.agree.sub⟩,z,((sample.restriction.2 f z).mp fz).2,out⟩

end YesMetaZFC.SetTheory.LargeCardinal
