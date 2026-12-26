import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.ShiftRefinement

/-! # 有限列代表代入后的精确截面
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S d d' g P P' i x y a b δ A n t h H : M.Domain}
variable {D D' F u v w B L Q s G Q' H' π L' K l : M.Domain}

variable {l : Nat} {ps qs : Fin l → M.Domain} {Φ Ψ : (Fin l → M.Domain) → Prop}

/-- 对指定支撑上任意一份完整赋值，集合 Q 恰好给出代入名字后的真值。 -/
def Ej_section_d (d L n a Q : M.Domain) (ps : Fin l → M.Domain)
    (Φ : (Fin l → M.Domain) → Prop) : Prop :=
  ∀ w, Fn0_d L d w → ∀ t, Cp0_d n L d a w t → ∀ v : Fin l → M.Domain,
    (∀ i, Ew_value_d d L (ps i) w (v i)) → (M.mem t Q ↔ Φ v)

private theoremₛ ej_values_l (k : M.Models KP) (nodes : ∀ i, Eg_word_d ω P d L X (ps i))
    (fw : Fn0_d L d w) {F : Fin l → M.Domain → M.Domain → Prop}
    (read : ∀ i y, M.mem y X → (F i t y ↔ Ew_value_d d L (ps i) w y))
    {v : Fin l → M.Domain} (vals : ∀ i, Ew_value_d d L (ps i) w (v i)) :
    Rj_values_d X F Φ t ↔ Φ v := by
  constructor
  · rintro ⟨u,inside,all,ok⟩
    have eq : u = v := funext fun i => (nodes i).unique_l k fw ((read i _ (inside i)).mp (all i)) (vals i)
    exact eq ▸ ok
  intro ok
  have inside i : M.mem (v i) X := by
    haveₛ⟨x,xx,_,same⟩ := (nodes i).value_l k fw
    exact same _ (vals i) ▸ xx
  exact ⟨v,inside,fun i => (read _ _ (inside i)).mpr (vals i),ok⟩

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable {g h : Ru_kind M}
variable (shift : Ej_map_d k ω c X A R d H P e Y B S δ H' P' d' π g h)
include Z shift
variable (nodes : ∀ i, Eg_word_d ω P d L X (ps i)) (next : ∀ i, Eg_word_d ω P' δ L' Y (qs i))
    (move : ∀ i, Ej_move_d shift L L' s (ps i) (qs i))
include nodes next move

/-- 在任意共同支撑上实现精确截面取像。此处尚未使用两边的测度。 -/
theoremₛ Ej_map_d.section_l (ne : ∃ x, M.mem x d) (fs : Fn0_d L L' s)
    (nw : M.mem n ω) (ha : Co_inj0_d n L a) (ab : Cp0_d n L L' a s b)
    (dh : M.mem D H) (sp : Ep_space_d d n D)
    (cov : ∀ i, Ew_covers_d (ps i) a) {u : Fin l → M.Domain}
    (rep : ∀ i, Ew_rep_d d L P X (ps i) n a (u i))
    (test : Rj_def_d shift.src.model shift.dst.model π g h Φ Ψ) :
    ∃ Q Q', M.mem Q H ∧ M.MemberSubset Q D ∧ Rd_entry_d Q Q' π ∧
      Ej_section_d d L n a Q ps Φ ∧ Ej_section_d δ L' n b Q' qs Ψ := by
  haveₛ⟨G,each⟩ := ew_tuple_l fun i =>
    (move i).refine_l Z shift ne fs (nodes i) nw ha (cov i) (rep i) ab
  let F := fun (i : Fin l) (t y : M.Domain) => Rd_entry_d t y (u i)
  have full := test.values_l Z shift.lang (F := F) (G := G) (fun i => (each i).1)
  have lang := shift.lang
  have fn := lang.map.inject.1
  haveₛ⟨Q,qh,read⟩ := shift.src.cut_l Z dh (full.def_l fn).1 (Ψ := Rj_values_d X F Φ)
  haveₛ⟨src,sub⟩ := shift.src.source_l Z
  haveₛ⟨D',_,dd⟩ := fn.2.2 D (sub _ dh)
  haveₛ⟨Q',_,qq⟩ := fn.2.2 Q (sub _ qh)
  have sq := src.space_l Z shift.src.omega lang.map shift.bound nw sp dd
  have source t (td : M.mem t D) := (read t).trans (and_iff_right td)
  have target := shift.trace D D' dh dd _ _ _ _ qq full source
  refine ⟨Q,Q',qh,fun _ h => ((read _).mp h).1,qq,?_,?_⟩
  · intro w fw t ct v vals
    exact (source _ ((sp t).mpr ct.1)).trans (ej_values_l k nodes fw (F := F)
      (fun i _ _ => ((rep i).read_l Z (nodes i) fw ct).symm) vals)
  intro w fw t ct v vals
  exact (target _ ((sq t).mpr (ct.1.mono_target_l shift.sub))).trans (ej_values_l k next fw (F := G)
    (fun i => (each i).2 w fw t ct) vals)

end YesMetaZFC.SetTheory.LargeCardinal
