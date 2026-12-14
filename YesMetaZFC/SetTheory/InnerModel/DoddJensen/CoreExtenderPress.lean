import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreExtenderOrdinals
import YesMetaZFC.SetTheory.Ideal.StationaryFilter

/-! # 把固定对象的表示压到同一个早期支撑

在支撑的累积点，每个项只用一枚更早的坐标。Fodor 引理把这个界固定。
对序数取所有这类原像中的最小值，以便比较任意后续两段。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω κ θ δ X Y j A H μ α β γ x y z : M.Domain} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
local_alias "D" => dj_core_model_l Z ω
variable (hw : M.IsOmega ω)
local_alias "W" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP W
local_alias "J" => kp_pair_l l
local_alias "e" => (Subtype.val : D.Domain → M.Domain)
open Ideal
variable (wt : M.mem ω θ) (reg : M.IsRegularCardinal I θ)
include hw wt reg
variable (club : Oc_club_d θ H)
  (row : ∀ α, M.mem α H → Dj_closed_support_d k ω κ X θ Y j α)
include club row

theoremₛ dj_press_support_l (cx : Dj_core_d k ω x) :
    ∃ γ S, M.mem γ H ∧ Oc_stationary_d θ S ∧ ∀ b, M.mem b S →
      M.mem b H ∧ M.mem γ b ∧ ∃ y, Dj_link_d k ω κ j γ b y x := by
  obtainₛ L, read := ⟪b ∈ θ | Oc_acc_d(H,b)⟫
  have st : Oc_stationary_d θ L := by
    refine ⟨fun b bl => ((read b).mp bl).1,fun A ca => ?_⟩
    obtain_dep ⟨b,bt,_,bh,ba⟩ := oc_common_acc_l I Z hw wt reg club.1.1 ca.1.1 club.2 ca.2 wt
    exact ⟨b,(read b).mpr ⟨bt,bh⟩,ca.1.2 b bt ba⟩
  obtain_dep ⟨U,u⟩ := oc_slice_exists_l Z θ L
  have lu := (u L).mpr ⟨st.1,θ,oc_self_club_l reg.isLimitOrdinal,fun _ h _ => h⟩
  obtainₛ f, _rel, graph := ⟪b,a ∈ θ | a ∈ H ∧ a ∈ b ∧ ∃ y, Dj_link_d(ω,κ,j,a,b,y,x)⟫ using I
  obtain_dep ⟨γ,S,_,ss,sl,eq⟩ := u.press_l C hw wt reg st lu (f := f) (by
    intro b bl
    obtain ⟨bt,acc⟩ := (read b).mp bl
    have bh := club.1.2 b bt acc
    obtain_dep ⟨g,ξ,v⟩ := (row b bh).represent_l C hw cx
    obtain_dep ⟨a,ab,xa,ah⟩ := acc.2 ξ v.index_l
    obtain_dep ⟨y,w⟩ := (row a ah).switch_l C hw v xa
    exact ⟨a,ab,(graph b a).mpr ⟨bt,club.1.1 a ah,ah,ab,y,g,ξ,w,v⟩⟩)
  obtain_dep ⟨a,as',_⟩ := ss.2 θ (oc_self_club_l reg.isLimitOrdinal)
  refine ⟨γ,S,((graph a γ).mp (eq a as')).2.2.1,ss,fun b bs => ?_⟩
  obtain ⟨bt,acc⟩ := (read b).mp (sl b bs)
  exact ⟨club.1.2 b bt acc,((graph b γ).mp (eq b bs)).2.2.2⟩

variable (p : M.Models KP) in
private set_predicate Dj_inverse_d / dj_inverse_m (ω κ j γ x S y) in M using p, p.1, (kp_pair_l p) :=
  ⟪∃ b ∈ S, Dj_link_d(ω,κ,j,γ,b,y,x)⟫

theoremₛ dj_min_inverse_l (ox : M.IsOrdinal x) :
    ∃ γ S a r, M.mem γ H ∧ Oc_stationary_d θ S ∧ M.mem a S ∧
      Dj_link_d k ω κ j γ a r x ∧
      ∀ b, M.mem b S → M.mem b H ∧ M.mem γ b ∧
        ∃ y, Dj_link_d k ω κ j γ b y x ∧ (r = y ∨ M.mem r y) := by
  obtain_dep ⟨γ,S,gh,stat,hit⟩ := dj_press_support_l C hw wt reg club row (dj_core_ordinal_l Z x ox)
  let φ : UnarySchema 6 := ⟨closedₛ dj_inverse_m (.bound 1) (.bound 2) (.bound 3)
    (.bound 4) (.bound 5) (.bound 6) .newest⟩
  let ρ : Env M 6 := ⟨fun i => [ω,κ,j,γ,x,S].get i,fun _ => γ⟩
  have read y : φ.denote ρ y ↔ Dj_inverse_d k ω κ j γ x S y := readₛ dj_inverse_sat_l k ..
  have ord {y} (hy : φ.denote ρ y) : M.IsOrdinal y := by
    obtain_dep ⟨b,bs,yx⟩ := (read y).mp hy
    obtain_dep ⟨bh,gb,_⟩ := hit b bs
    exact ((row γ gh).link_ord_l C hw (row b bh).toDj_long_d ((row b bh).ordinal.transitive γ gb) yx).mpr ox
  obtain_dep ⟨b,bs,_⟩ := stat.2 θ (oc_self_club_l reg.isLimitOrdinal)
  obtain_dep ⟨_,_,y,yx⟩ := hit b bs
  have hy := (read y).mpr ⟨b,bs,yx⟩
  obtain_dep ⟨r,orr,hr,least⟩ := ZF.ordinal_min_l Z φ ρ (ord hy) hy
  obtain_dep ⟨a,ha,rx⟩ := (read r).mp hr
  refine ⟨γ,S,a,r,gh,stat,ha,rx,fun c cs => ?_⟩
  obtain_dep ⟨ch,gc,w,wx⟩ := hit c cs
  have hw' := (read w).mpr ⟨c,cs,wx⟩
  exact ⟨ch,gc,w,wx,(KP.ordinal_trichotomy_l k orr (ord hw')).imp_right
    (fun p => p.resolve_right (fun wr => least w wr hw'))⟩

end YesMetaZFC.SetTheory.InnerModel
