import YesMetaZFC.SetTheory.Descriptive.Coding.RootedCollapse
import YesMetaZFC.SetTheory.Stationary.CountableRankTaskCodes
import YesMetaZFC.SetTheory.Stationary.CountableSharpAbsoluteness
import YesMetaZFC.SetTheory.Stationary.CountableSharpGoodClubPoints

section _merged_0_CountableSharpWire
/-! # 初始 sharp 树的实际实数查询 -/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal Descriptive
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}}

section
variable (Z : M.Models ZF)

set_predicate Cr_real_query_d / cr_real_query_m (ω α b) in M using Z, Z.1, (kp_pair_l (ZF.modelsKP Z)) :=
  ⟪∃ A x, baire_sat_l(ω,A) ∧ Rc_read_d(ω,b,x) ∧ Cr_sharp_d(ω,A,α,x)⟫

end

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 所有实参数任务均有实际二值码。任一可解码实数按该唯一任务读取地面集合，
    未解码实数由正判定的存在量词归入补集。 -/
theorem cr_real_sharp_exists_l {ω A α D : M.Domain} (ba : Baire_d I ω A)
    (reg : M.IsRegularCardinal I α) (sharp : Cr_sharp_club_d Z ω A α D) :
    ∃ J C, Cr_task_domain_d I ω A J ∧ M.MemberSubset C A ∧
      (∀ x, M.mem x J → ∃ b, M.mem b A ∧ Rc_read_d I ω b x) ∧
      ∀ b, M.mem b C ↔ Cr_real_query_d Z ω α b := by
  obtain_dep ⟨H,g,S,X,c,R,J,hw,above,tc,_,_,lev,src,task,club,_,_,bp,ind⟩ := sharp
  let ρ : Env M 2 := ⟨Fin.cases ω (fun _ => α),fun _ => ω⟩
  let φ : UnarySchema 2 := {code := closedₛ cr_real_query_m (.bound 1) (.bound 2) .newest}
  obtain_dep ⟨C,sep⟩ := ZF.separation_exists_d Z φ ρ A
  have actual b : Cr_real_query_d Z ω α b ↔ ∃ x, Rc_read_d I ω b x ∧ M.mem x D := by
    have read := cr_sharp_read_l Z hw above reg tc lev src club ind task bp
    exact ⟨fun ⟨B,x,ba',code,h⟩ => by
      have eq := baire_unique_l I Z.1 ba' ba
      exact ⟨x,code,(read x).mp (eq ▸ h)⟩,
      fun ⟨x,code,h⟩ => ⟨A,x,ba,code,(read x).mpr h⟩⟩
  have bA b x (h : Rc_read_d I ω b x) : M.mem b A :=
    (ba.2 b).mpr (fn0_function_l (ZF.modelsKP Z) (rc_read_binary_l Z h))
  refine_pack ⟨J,C,task,fun b hb => ((sep b).mp hb).1,?_,?_⟩
  · intro x hx
    obtain_dep ⟨T,tc,small⟩ := cr_task_tc_countable_l CM hw ba task hx
    obtain_dep ⟨b,read⟩ := rc_read_exists_l Z hw tc.1 tc.2.1 small
    exact ⟨b,bA b x read,read⟩
  · intro b
    have read : φ.denote ρ b ↔ Cr_real_query_d Z ω α b := readₛ cr_real_query_sat_l Z (ρ.push b) ..
    exact (sep b).trans ((and_congr_right fun _ => read).trans
      ⟨And.right,fun h => ⟨((actual b).mp h).elim (fun x hx => bA b x hx.1),h⟩⟩)

end YesMetaZFC.SetTheory.Stationary
end _merged_0_CountableSharpWire

section _merged_1_CountableSharpGoodClubWire
/-! # 好壳的实际名字商读取同一个地面实数 sharp -/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal Descriptive
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))

/-- 在真实塌缩壳的名字商中比较任意有效查询，再把结论送到实码。
    若背景中的实码可解，则壳商已拥有同一个解及其任务资格。 -/
theorem cr_good_shell_extension_l {ω χ α₀ X D Y B F κ V c R A α : M.Domain}
    (hw : M.IsOmega ω) (ba : Baire_d I ω A) (sharp : Cr_sharp_club_d Z ω A α D)
    (good : ¬ Cr_bad_shell_d I ω χ α₀ X D Y)
    (elem : Bh_elem_d I ω X Y) (count : M.CardinalLessOrEqual I Y ω)
    (wy : M.mem ω Y) (χy : M.mem χ Y) (ay : M.mem α₀ Y)
    (tr : M.TransitiveSet B) (iso : Mc_iso_d Y B F) (acc : Acc M.mem B)
    (src : Smem_d I c B R) (rank : V_d I κ V) (kk : Rd_entry_d χ κ F) :
    let N := smdl_structure_l I (R := R) src.1.2.1
    ∀ (ZN : N.Models ZF) (w a q t : N.Domain) {H : M.Domain},
      w.val = ω → Rd_entry_d ω w.val F → Rd_entry_d α₀ a.val F →
      M.mem q.val V → M.mem t.val V →
      ∀ (_O : Cond_order_d N q t q), Gset_d q.val t.val q.val B H →
    let G : N.Domain → Prop := fun p => M.mem p.val H
    let L := extension_l N ZN q t q G
    ∃ (ZL : L.Models ZF) (j : L.Domain → M.Domain) (w' a' : L.Domain),
      Function.Injective j ∧ (∀ x y, M.mem y (j x) ↔ ∃ u, L.mem u x ∧ j u = y) ∧
      (∀ x y, Gval_d N q t q G x y → j y = x.val) ∧
      Gval_d N q t q G w w' ∧ Gval_d N q t q G a a' ∧
      ∀ b, Cr_real_query_d ZL w' a' b ↔ ∃ r, Rc_read_d I ω (j b) r ∧ M.mem r D := by
  dsimp only
  intro ZN w a q t H wω ww aa qV tV O coded
  let N := smdl_structure_l I (R := R) src.1.2.1
  let G : N.Domain → Prop := fun p => M.mem p.val H
  let L := extension_l N ZN q t q G
  have g := ((src.generic_code_l I Z.1 tr (ZF.modelsKP ZN) q t q H).mp coded).2
  let ZL := preserves_zf_l O ZN g
  let J := kp_pair_l (ZF.modelsKP ZL)
  obtain_dep ⟨_,j,_,_,ji,jf,jg,_⟩ := bg_extension_l Z src tr ZN O coded
  obtain_dep ⟨b,hb⟩ := g.inhabited
  obtain_dep ⟨k,check,kf,ki⟩ := check_map_l O ZN g hb
  have kg x := (gval_check_map_l O ZN g hb k check x (k x)).mpr rfl
  have jw : j (k w) = ω := (jg w _ (kg w)).trans wω
  have wN : N.IsOmega w := by
    let nB : Nonempty {x // M.mem x B} := ⟨w⟩
    let ρ : Env (rt_model_l B nB) 1 := ⟨fun _ => w,fun _ => w⟩
    exact (Formula.satisfies_isOmega_iff (⟨ρ.bound,ρ.free⟩ : Env N 1) .newest).mp
      ((smem_formula_l I src nB (Formula.isOmega .newest) ρ).mp
        ((Formula.satisfies_isOmega_iff ρ .newest).mpr (rt_omega_l tr nB Z.1 w (wω.symm ▸ hw))))
  have wL := image_omega_l (hEN := ZL.1) k ki kf ZN (internal_foundation_l O ZN g) wN
    (fun y => KP.difference_exists_d (ZF.modelsKP ZL) y (k w))
  obtain ⟨A₀,b₀⟩ := baire_exists_l J ZL wL
  obtain_dep ⟨C,code⟩ := scode_exists_l J ZL wL
  obtain_dep ⟨Q,seq⟩ := ZF.fseq_space_exists_l J ZL wL A₀
  obtain_dep ⟨T,labels⟩ := ZF.exists_cartesianProduct ZL J C (k w)
  obtain ⟨J₀,prod⟩ := ZF.exists_cartesianProduct ZL J T Q
  have task : Cr_task_domain_d J (k w) A₀ J₀ := ⟨C,Q,T,code,seq,labels,prod⟩
  obtain_dep ⟨_,_,_,_,_,_,J₁,_,_,_,_,_,_,_,task',_,_,_,bp,_⟩ := sharp
  have dom {r : M.Domain} (h : M.mem r D) : M.mem r J₁ := ((bp r).mp h).1
  have ni : Function.Injective (Subtype.val : N.Domain → M.Domain) := fun _ _ eq => Subtype.ext eq
  have nf := smem_full_l I src tr
  have OM := image_cond_order_l (ZF.modelsKP ZN) Z.1 Subtype.val ni nf O
  have ba' : Baire_d I (j (k w)) A := jw.symm ▸ ba
  have task'' : Cr_task_domain_d I (j (k w)) A J₁ := jw.symm ▸ task'
  have valid r := task.image_mem_iff_l ZL Z j ji jf b₀ ba' task'' r
  have sign (r : L.Domain) (hr : L.mem r J₀) (s : Bool)
      (sq : if s then Cr_sharp_d ZL (k w) A₀ (k a) r else ¬ Cr_sharp_d ZL (k w) A₀ (k a) r) :
      if s then M.mem (j r) D else ¬ M.mem (j r) D := by
    obtain_dep ⟨τ,nτ,τr⟩ := value_name_l r
    obtain_dep ⟨S,τS,supp⟩ := nτ
    obtain_dep ⟨u,cu,_⟩ := zf_check_l N ZN (g.proper b hb).1 w
    obtain_dep ⟨v,cv,_⟩ := zf_check_l N ZN (g.proper b hb).1 a
    let ρ : Env N 3 := ⟨Fin.cases u (Fin.cases v (fun _ => τ)),fun _ => u⟩
    let η : Env L 3 := ⟨Fin.cases (k w) (Fin.cases (k a) (fun _ => r)),fun _ => k w⟩
    have env : Env_val_d ZN ρ η := by
      intro t
      cases t with
      | bound i => exact Fin.cases (check _ _ cu) (Fin.cases (check _ _ cv) (fun _ => τr)) i
      | free _ => exact check _ _ cu
    have sat : Formula.satisfies η (cr_query_m s) :=
      (cr_query_sat_l ZL s η).mpr ⟨A₀,J₀,b₀,task,hr,sq⟩
    obtain_dep ⟨p,hp,force⟩ := (forcing_truth_l O ZN g _ (cr_query_closed_l s) ρ η env).mpr sat
    let ξ : Env N 7 := ⟨fun i => [q,t,w,a,b,τ,p].get i,fun _ => b⟩
    have read : Formula.satisfies ξ (cr_query_force_m s) :=
      (cr_query_force_read_l ZN.1 s ξ).mpr ⟨u,v,cu,cv,
        (forces_env_l ZN.1 _ (cr_query_closed_l s) ρ _ (fun i =>
          Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => Fin.elim0 i))) i) p).mp force⟩
    let ξ' : Env M 8 := ⟨Fin.cases B (Subtype.val ∘ ξ.bound),fun _ => B⟩
    let arg : Fin 7 → Term 8 := fun i => .bound i.succ
    have rel := (lr_rel_anchor_sat_l ⟨_,cr_query_force_closed_l s⟩ ξ' (.bound 0) arg).mp
      ((lr_rel_decode_l I src.1 src.2 tr _ (cr_query_force_closed_l s) ξ ξ' (.bound 0) arg rfl
        (fun _ => rfl)).mpr read)
    let row : Fin 7 → M.Domain := Fin.cases q.val (Fin.cases t.val (Fin.cases w.val (Fin.cases a.val
      (Fin.cases b.val (Fin.cases τ.val (fun _ => p.val))))))
    have root : Lr_env_d B (fun _ => B) (cr_query_force_m s) row := by
      have eq : (fun i => (arg i).eval ξ') = row := funext (fun i => Fin.cases rfl
        (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
          (Fin.cases rfl (Fin.cases rfl (fun i => Fin.elim0 i))))))) i)
      exact eq ▸ rel
    have subH : M.MemberSubset H q.val := fun x hx => (coded.proper x hx).1
    have value := (nv_value_image_l ZN Z O g Subtype.val ni nf j jf supp τS
      (fun _ => Iff.rfl) subH ((image_acc_iff_l Subtype.val nf).mp (acc.inv τ.property)) τr (j r)).mpr rfl
    exact cr_good_shell_sign_l CM good elem count wy χy ay tr iso ww kk aa rank qV tV q.property t.property b.property
      τ.property p.property w.property a.property S.property OM coded hb hp
      ((image_supp_l (ZF.modelsKP ZN) Z.1 Subtype.val ni nf).mp supp) value s root
  refine_pack ⟨ZL,j,k w,k a,ji,jf,jg,kg w,kg a,fun x => ⟨?_,?_⟩⟩
  · rintro ⟨A',r,reals,read,h⟩
    have eq := baire_unique_l J ZL.1 reals b₀
    subst A'
    have hcopy := h
    obtain_dep ⟨_,_,_,_,_,Q,tc,lev,source,cl,ind,tasks,member,truth⟩ := hcopy
    have eJ := tasks.unique_l ZL.1 task
    exact ⟨j r,jw ▸ read.image_l ZL Z j ji jf (wL.isOrdinal (ZF.modelsKP ZL)),
      sign r (eJ ▸ member) true h⟩
  · rintro ⟨r,read,mem⟩
    have new : Rc_read_d I (j (k w)) (j x) r := jw.symm ▸ read
    obtain_dep ⟨y,dec,eq⟩ := rc_read_pull_l ZL Z j ji jf wL new
    have yJ := (valid y).mp (eq.symm ▸ dom mem)
    refine ⟨A₀,y,b₀,dec,?_⟩
    apply Classical.byContradiction
    intro no
    exact (sign y yJ false no) (eq.symm ▸ mem)

end YesMetaZFC.SetTheory.Stationary
end _merged_1_CountableSharpGoodClubWire
