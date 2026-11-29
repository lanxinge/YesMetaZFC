import YesMetaZFC.SetTheory.Pmax.Condition.PreparationPartitionRows
import YesMetaZFC.SetTheory.Pmax.Prep.WoodinSemiproperArray

/-! # 将实际坍缩扩张的分割反例写成地面 nice 阵列 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Ideal Prep Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l CM
local notation "K" => ZF.modelsKP Z
local notation "I" => kp_pair_l K

/-- 从实际首段扩张中的分割列同时取起始正集的低秩名称与整列预稠密数组。
    数组的每个规范值都精确落回原分割行，或与起始正集不交。 -/
theorem co_lcoll_partition_names_l {ω κ η V B R b : M.Domain} (hw : M.IsOmega ω)
    (wη : M.mem ω η) (hκ : M.IsHartogsNumber I κ ω) (κη : M.mem κ η)
    (reg : M.IsRegularCardinal I η) (strong : M.IsStrongLimitCardinal I η)
    (rank : V_d I η V) (col : Lcoll_d I ω κ η B R)
    (O : Cond_order_d M B R B) (bB : M.mem b B) (empty : ∀ x, ¬ M.mem x b)
    (top : ∀ p, M.mem p B → Entry_d M p b R)
    {G : M.Domain → Prop} (g : Generic_d M B R B G) (bg : G b)
    (e : M.Domain → (extension_l M Z B R B G).Domain) (ei : Function.Injective e)
    (ef : ∀ a x, (extension_l M Z B R B G).mem x (e a) ↔ ∃ y, M.mem y a ∧ e y = x)
    (ev : ∀ a s, Check_d M b a s → Qval_d M B R B G s (e a))
    {J S F : (extension_l M Z B R B G).Domain}
    (ns : Ns_ideal_d (e κ) J) (seq : Id_part_seq_d (e ω) (e κ) J S F) :
    let E := extension_l M Z B R B G
    ∃ s A, Lcoll_nice_sub_d M b κ B s ∧ M.mem s V ∧ Qval_d M B R B G s S ∧
      Ns_nice_array_d I ω κ η V b B R A ∧
      ∀ n N ξ t x, M.mem n ω → Rd_entry_d n N A → M.mem ξ η → Entry_d M ξ t N → Qval_d M B R B G t x →
        (∃ W, Rd_entry_d (e n) W F ∧ E.mem x W) ∨ (∀ a, E.mem a x → ¬ E.mem a S) := by
  let E := extension_l M Z B R B G
  obtain ⟨CE,wE,kE,_,_,power,_⟩ := lcoll_cardinals_l CM hw wη hκ κη reg strong rank col O
    (lcoll_on_closed_l CM hw col).1 g bg e ei ef ev
  let ZE := ZFC.models_zf_l CE
  let IE := kp_pair_l (ZF.modelsKP ZE)
  obtain ⟨d,dd⟩ := ZF.exists_identityBijection Z I ω
  have wκ := (hκ.2 ω (hw.isOrdinal K)).mpr ⟨d,dd.1⟩
  have wκE : E.mem (e ω) (e κ) := (image_member_l e ei ef).mpr wκ
  obtain ⟨j,jj⟩ := ZF.exists_identityBijection ZE IE (e ω)
  have kr := ZFC.hartogs_regular_l IE CE wE ⟨ZF.omega_cardinal_l IE ZE wE,j,jj.1⟩ kE
  have id := ns_is_ideal_l IE ZE wE wκE kr ns
  obtain ⟨P,pow⟩ := ZF.exists_powerSet ZE (e κ)
  obtain ⟨i,ii⟩ := power P pow
  obtain ⟨T,U,sat,exactRow⟩ := co_partition_predense_rows_l CE id ns seq pow ⟨i,ii.1⟩
  obtain ⟨t,nt,vt⟩ := value_name_l T
  obtain ⟨u,nu,vu⟩ := value_name_l U
  obtain ⟨w,cw,_,_⟩ := zf_check_l M Z bB ω
  obtain ⟨k,ck,_,_⟩ := zf_check_l M Z bB κ
  obtain ⟨a,ca,_,_⟩ := zf_check_l M Z bB η
  obtain ⟨s,nS,sV,sS⟩ := lcoll_nice_sub_from_ext_l CM hw wη hκ κη reg strong rank col O
    empty bB g bg bg e ei ef ev seq.1.1
  obtain ⟨z,ez,zω⟩ := hw.1.1
  have bz := Z.1.eq_of_same_members b z (fun x => iff_of_false (empty x) (ez x))
  have bη : M.mem b η := bz.symm ▸ reg.isCardinal.1.transitive ω wη z zω
  let φ : Formula 1 5 := arr_ext_spec_m (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)
  have closed : φ.FreeClosed := arr_ext_spec_m_freeClosed _ _ _ _ _ rfl rfl rfl rfl rfl
  let ρ := arr_env5_d w k a t u (fun _ => B)
  let σ := arr_env5_d (e ω) (e κ) (e η) T U (fun _ => T)
  have sat' : Formula.satisfies σ φ :=
    (Formula.closed_env_l φ closed (funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
      (Fin.cases rfl (Fin.cases rfl (fun i => Fin.elim0 i)))))))).mp sat
  have read : ∀ i, Qval_d M B R B G (ρ.bound i) (σ.bound i) := Fin.cases (ev ω w cw)
    (Fin.cases (ev κ k ck) (Fin.cases (ev η a ca) (Fin.cases vt (fun _ => vu))))
  obtain ⟨p,pg,force⟩ := (forcing_closed_truth_l Z O g φ closed ρ σ read).mpr sat'
  have pp := g.proper p pg
  obtain ⟨A,array,actual⟩ := ns_nice_array_from_ext_l CM hw wκ wη hκ κη reg strong rank col O
    empty bB (fun h => KP.mem_irrefl_d K B (h ▸ bB)) top bη pp.1 pp.2 cw ck ca nt nu force
  refine ⟨s,A,nS,sV,sS,array,?_⟩
  intro n N ξ v x hn nN hξ ξv vx
  obtain ⟨_,_,nice,_,Vn,_,vn,_⟩ := array.2.2.2.2 n N nN
  obtain ⟨Y,vy⟩ := name_value_l (R := R) (z := B) (U := G) (ns_nice_fam_name_name_l Z bB
    (fun j t _ h => (nice j t h).1) vn)
  exact exactRow (e n) Y x (actual g bg pg ei ef ev vt vu hn nN vn vy)
    ((ns_nice_fam_name_val_l O Z g bg vn vy x).mpr ⟨ξ,v,hξ,ξv,vx⟩)

end YesMetaZFC.SetTheory.Pmax
