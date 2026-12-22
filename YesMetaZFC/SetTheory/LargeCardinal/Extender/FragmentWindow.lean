import YesMetaZFC.SetTheory.LargeCardinal.Extender.FragmentRestriction
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateRowApproximation

/-! # 在有界矩形内读取片段的出现情况

第 r 行记录尚未出现第 r 个测试片段的宏层号。
取到第 i 份片段后，i 以前所有询问都能用限制图和两份层级历史核验。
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
variable {α β η χ μ l m u' v' w' E E' B B' C J L Q s T c' r : M.Domain}

open Ideal
variable {U W G N : M.Domain}

set_predicate Eg_absent_d / eg_absent_m (ω χ F A r z) in M using (Extensional M) :=
  ⟪∃ T H, InnerModel.ja_value_sat_l(A,r,T) ∧ InnerModel.ja_value_sat_l(A,z,H) ∧ ¬ ∃ P ∈ H, Eg_piece_d(ω,χ,F,T,P)⟫

private set_predicate Eg_missing_d / eg_missing_m (W U B G N r z) in M :=
  ⟪∃ T ∈ W, ∃ H ∈ U, rd_entry0_sat_l(r,T,G) ∧ rd_entry0_sat_l(z,H,N) ∧ ¬ ∃ P ∈ H, Eg_clip_d(T,B,P)⟫

private theoremₛ eg_missing_delta_l {l₀} (W U B G N r z : Term l₀) :
    (eg_missing_m W U B G N r z).IsDelta0 :=
  .existsMem _ (.existsMem _ (.conj (rd_entry0_delta_l ..) (.conj (rd_entry0_delta_l ..)
    (.neg (.existsMem _ (eg_clip_delta_l ..))))))

private set_predicate Eg_cell_d / eg_cell_m (i a W U B G N p) in M :=
  ⟪∃ r ∈ i, ∃ z ∈ a, kpair0_sat_l(p,r,z) ∧ Eg_missing_d(W,U,B,G,N,r,z)⟫

include Z in
theoremₛ eg_absent_iff_l (lt : InnerModel.Ja_value_d A r T) (lh : InnerModel.Ja_value_d A z H) :
    Eg_absent_d ω χ F A r z ↔ ¬ ∃ P, M.mem P H ∧ Eg_piece_d ω χ F T P := by
  refine ⟨?_,fun h => ⟨T,H,lt,lh,h⟩⟩
  rintro ⟨T',H',lt',lh',out⟩
  obtain rfl := ja_value_unique_l K lt lt'
  obtain rfl := ja_value_unique_l K lh lh'
  exact out

include Z in
private theoremₛ eg_missing_iff_l (g : Ra_history_d A i W G) (h : Ra_history_d A a U N)
    (piece : Eg_piece_d ω χ F W B) (ri : M.mem r i) (za : M.mem z a) :
    Eg_missing_d W U B G N r z ↔ Eg_absent_d ω χ F A r z := by
  obtain ⟨lw,first⟩ := ra_history_sound_l Z g
  have second := (ra_history_sound_l Z h).2
  have read {T H} (rt : Rd_entry_d r T G) (zh : Rd_entry_d z H N) :
      Eg_absent_d ω χ F A r z ↔ ¬ ∃ P, M.mem P H ∧ Eg_clip_d T B P := by
    have lt := first r T rt
    have sub := ja_value_mono_l K (g.1.transitive r ri) lt lw
    exact (eg_absent_iff_l Z lt (second z H zh)).trans
      (not_congr (exists_congr fun _ => and_congr_right fun _ => piece.clip_l sub))
  constructor
  · rintro ⟨_,_,_,_,rt,zh,no⟩
    exact (read rt zh).mpr no
  · intro no
    obtain_dep ⟨T,tw,rt⟩ := g.2.1.2.1 r ri
    obtain_dep ⟨H,hu,zh⟩ := h.2.1.2.1 z za
    exact ⟨T,tw,H,hu,rt,zh,(read rt zh).mp no⟩

include Z in
theoremₛ Eg_piece_d.window_l (ob : M.IsOrdinal β) (lx : InnerModel.Ja_value_d A β X)
    (ib : M.mem i β) (ab : M.mem a β) (lw : InnerModel.Ja_value_d A i W)
    (bx : M.mem B X) (piece : Eg_piece_d ω χ F W B) :
    ∃ R, M.mem R X ∧ ∀ r z, M.mem r i → M.mem z a → (Rd_entry_d r z R ↔ Eg_absent_d ω χ F A r z) := by
  have cl := ja_value_closed_l K ob lx
  have tr := ja_value_trans_l K lx
  obtain_dep ⟨U,lu⟩ := ja_value_exists_l K A a
  have wx := ja_value_mem_l K ib lw lx
  have ux := ja_value_mem_l K ab lu lx
  obtain_dep ⟨G,gx,g⟩ := ra_history_local_l Z (ob.mem ib) lw wx tr cl
  obtain_dep ⟨N,nx,h⟩ := ra_history_local_l Z (ob.mem ab) lu ux tr cl
  have ix := ja_value_ordinals_l K ob lx i ib
  have ax := ja_value_ordinals_l K ob lx a ab
  obtain_dep ⟨P,px,prod⟩ := ja_prod_l k cl.1 ix ax
  let φ : Delta0UnarySchema 7 := {
    code := closedₛ eg_cell_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7) .newest
    delta0 := deltaₛ .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..) (eg_missing_delta_l ..))) }
  let ρ : Env M 7 := ⟨fun t => [i,a,W,U,B,G,N].get t,fun _ => X⟩
  have sat p : φ.toUnarySchema.denote ρ p ↔ Eg_cell_d i a W U B G N p := readₛ eg_cell_sat_l Z.1 ..
  obtain_dep ⟨R,rx,read⟩ := ja_separation_l Z ob lx px φ ρ
    (Fin.cases ix (Fin.cases ax (Fin.cases wx (Fin.cases ux (Fin.cases bx (Fin.cases gx
      (Fin.cases nx (fun j => j.elim0))))))))
  refine ⟨R,rx,fun r z ri za => Iff.trans ?_ (eg_missing_iff_l Z g h piece ri za)⟩
  constructor
  · rintro ⟨p,rz,pr⟩
    obtain_dep ⟨u,_,v,_,uv,miss⟩ := (sat p).mp ((read p).mp pr).2
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M rz uv
    exact miss
  · intro miss
    obtain_dep ⟨p,rz⟩ := I.total r z
    exact ⟨p,rz,(read p).mpr ⟨(prod p).mpr ⟨r,ri,z,za,rz⟩,(sat p).mpr ⟨r,ri,z,za,rz,miss⟩⟩⟩

end YesMetaZFC.SetTheory.LargeCardinal
