import YesMetaZFC.SetTheory.Pmax.Condition.PreparationBadHullRankGeneric
import YesMetaZFC.SetTheory.Pmax.Condition.PreparationBadCatalogueRecipe

/-! # 坏壳目录的原力迫证书进入不可达源秩层 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Prep Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

private theoremₛ co_catalog_truth_l {V : Structure.{u}} (ZV : V.Models ZF)
    {B R z : V.Domain} (O : Cond_order_d V B R z) {G : V.Domain → Prop}
    (g : Generic_d V B R z G) (ρ : Env V 5) (ξ : Env (extension_l V ZV B R z G) 5)
    (vals : ∀ i, Qval_d V B R z G (ρ.bound i) (ξ.bound i)) :
    (∃ p, G p ∧ Forces_d V B R z co_bad_catalog_s.code.erase ρ p) ↔
      Co_bad_catalog_d (kp_pair_l (ZF.modelsKP (preserves_zf_l O ZV g)))
        (ξ.bound 1) (ξ.bound 2) (ξ.bound 3) (ξ.bound 4) (ξ.bound 0) :=
  (forcing_closed_truth_l ZV O g _ co_bad_catalog_s.code.closed ρ ξ vals).trans (by
    unfold co_bad_catalog_s
    exact readₛ co_bad_catalog_sat_l _ (preserves_zf_l O ZV g).1 ξ ..)

/-- 源内若有否定加强，就在一个可数背景反射中取接受该加强的泛型。
    该泛型同时读取外层证书和源秩层的否定证书。 -/
theoremₛ co_bad_rank_force_l {ω χ W} (hw : M.IsOmega ω)
    (wχ : M.mem ω χ) (rχ : M.IsRegularCardinal I χ) (sχ : M.IsStrongLimitCardinal I χ)
    (rank : V_d I χ W) (nn : Nonempty {x // M.mem x W})
    (ZW : (rt_model_l W nn).Models ZF)
    {B R z b} (O : Cond_order_d M B.val R.val z.val)
    (bB : M.mem b.val B.val) (bn : b.val ≠ z.val)
    (ρ : Env (rt_model_l W nn) 5)
    (names : ∀ i, Name_d M B.val (ρ.bound i).val)
    (cw : Check_d M b.val ω (ρ.bound 1).val)
    (force : Forces_d M B.val R.val z.val co_bad_catalog_s.code.erase
      ⟨fun i => (ρ.bound i).val,fun _ => b.val⟩ b.val) :
    Forces_d (rt_model_l W nn) B R z co_bad_catalog_s.code.erase ρ b := by
  let L := rt_model_l W nn
  let φ := co_bad_catalog_s.code.erase
  have fc := co_bad_catalog_s.code.closed
  have nc : (Definitional.Formula.neg φ).FreeClosed := fc
  have trW := v_transitive_l I rank
  let OL := rt_cond_order_l trW nn (B := B) (R := R) (z := z) O
  have srcNames i : Name_d L B (ρ.bound i) :=
    (rt_name_iff_l Z trW nn ZW).mp (names i)
  let σ : Env L 5 := ⟨ρ.bound,fun _ => ρ.bound 0⟩
  have σn (t : Term 5) : Name_d L B (t.eval σ) := by
    cases t with
    | bound i => exact srcNames i
    | free _ => exact srcNames 0
  apply Classical.byContradiction
  intro fail
  have fail' : ¬ Forces_d L B R z φ σ b :=
    fun h => fail ((forces_env_l ZW.1 φ fc σ ρ (fun _ => rfl) b).mp h)
  obtain_dep ⟨r,rb,no⟩ := regular_neg_witness_l (forces_regular_l OL ZW φ σ σn) bB
    (fun e => bn (congrArg Subtype.val e)) fail'
  have no' := (forces_neg_l ZW.1 φ σ r).mpr no
  have below : Below_d M B.val R.val z.val r.val b.val :=
    ⟨rb.1, fun e => rb.2.1 (Subtype.ext e), (rt_entry_l trW nn Z.1 r b R).mp rb.2.2⟩
  -- 前五个坐标存放名称，后八个坐标记录偏序、秩层和反例条件。
  let row (i : Fin 5) := (ρ.bound i).val
  let tail (i : Fin 8) := [B.val, R.val, z.val, b.val, χ, W, ω, r.val].get i
  let τ : Env M 13 := ⟨Fin.addCases (motive := fun _ => M.Domain) row tail, fun _ => b.val⟩
  let t (i : Fin 5) : Term 13 := .bound (i.castAdd 8)
  have head i : (t i).eval τ = (ρ.bound i).val :=
    Fin.addCases_left (motive := fun _ => M.Domain) (left := row) (right := tail) i
  obtain_dep ⟨N,ne,theory,η,move,enum,onto⟩ := FirstOrderSemantics.countable_env_l M Z.1 τ
  have CN := (theory ZFC).mpr CM
  let ZN := ZFC.models_zf_l CN
  let J := kp_pair_l (ZF.modelsKP ZN)
  -- 对同一闭公式，分别用两个模型的语义读法传递事实。
  have lift {P Q : Prop} {θ : Formula 1 13}
      (a : Formula.satisfies τ θ ↔ P) (b : Formula.satisfies η θ ↔ Q) (c : θ.FreeClosed) : P → Q :=
    fun p => b.mp ((move θ c).mp (a.mpr p))
  have mem (i j : Fin 13) : M.mem (τ.bound i) (τ.bound j) → N.mem (η.bound i) (η.bound j) :=
    (move (.mem (.bound i) (.bound j)) ⟨rfl, rfl⟩).mp
  let Q := η.bound 5
  let T := η.bound 6
  let v := η.bound 7
  let d := η.bound 8
  let C := η.bound 9
  let X := η.bound 10
  let w := η.bound 11
  let q := η.bound 12
  have hw' : N.IsOmega w :=
    lift (Formula.satisfies_isOmega_iff τ (.bound 11)) (Formula.satisfies_isOmega_iff η _)
      (Formula.isOmega_freeClosed _ rfl) hw
  have wC : N.mem w C := mem 11 9 wχ
  have reg : N.IsRegularCardinal J C :=
    lift (Formula.satisfies_isRegularCardinal_iff I Z.1 τ (.bound 9))
      (Formula.satisfies_isRegularCardinal_iff J ne η _) (Formula.isRegularCardinal_freeClosed _ _ rfl) rχ
  have sl : N.IsStrongLimitCardinal J C :=
    lift (Formula.satisfies_isStrongLimitCardinal_iff I Z.1 τ (.bound 9))
      (Formula.satisfies_isStrongLimitCardinal_iff J ne η _) (Formula.isStrongLimitCardinal_freeClosed _ _ rfl) sχ
  have rk : V_d J C X := lift (v_sat_l I Z.1 τ (.bound 9) (.bound 10))
    (v_sat_l J ne η ..) (v_m_freeClosed _ _ _ rfl rfl) rank
  have QX : N.mem Q X := mem 5 10 B.property
  have TX : N.mem T X := mem 6 10 R.property
  have vX : N.mem v X := mem 7 10 z.property
  have qX : N.mem q X := mem 12 10 r.property
  have dQ : N.mem d Q := mem 8 5 bB
  have qd : Below_d N Q T v q d :=
    lift (below_sat_l M Z.1 τ (.bound 5) (.bound 6) (.bound 7) (.bound 12) (.bound 8))
      (below_sat_l N ne η ..) (below_m_freeClosed _ _ _ _ _ rfl rfl rfl rfl rfl) below
  have ON : Cond_order_d N Q T v :=
    lift (cond_order_sat_l Z.1 τ (.bound 5) (.bound 6) (.bound 7))
      (cond_order_sat_l ne η ..) (cond_order_m_freeClosed _ _ _ rfl rfl rfl) O
  have checkN : Check_d N d w ((t 1).eval η) :=
    lift (check_sat_l M Z.1 τ (.bound 8) (.bound 11) (t 1))
      (check_sat_l N ne η ..) (check_m_freeClosed _ _ _ rfl rfl rfl) ((head 1).symm ▸ cw)
  have nN i : Name_d N Q ((t i).eval η) :=
    lift (name_sat_l M Z.1 τ (.bound 5) (t i)) (name_sat_l N ne η ..)
      (name_m_freeClosed _ _ rfl rfl) ((head i).symm ▸ names i)
  have extForce := lift (force_at_sat_l φ τ t (.bound 5) (.bound 6) (.bound 7) (.bound 8))
    (force_at_sat_l φ η t ..) (force_at_closed_l _ _ _ _ _ _ fc (fun _ => rfl) rfl rfl rfl rfl)
    ((forces_env_l Z.1 φ fc _ _ (fun i => (head i).symm) b.val).mp force)
  let nx : Nonempty {x // N.mem x X} := ⟨⟨Q,QX⟩⟩
  let L₀ := rt_model_l X nx
  let Q₀ : L₀.Domain := ⟨Q,QX⟩
  let T₀ : L₀.Domain := ⟨T,TX⟩
  let v₀ : L₀.Domain := ⟨v,vX⟩
  let q₀ : L₀.Domain := ⟨q,qX⟩
  let column (i : Fin 5) : L₀.Domain :=
    ⟨(t i).eval η, mem (i.castAdd 8) 10
      (show M.mem ((t i).eval τ) W from (head i).symm ▸ (ρ.bound i).property)⟩
  let ρ₀ : Env L₀ 5 := ⟨column,fun _ => column 0⟩
  let τW := fenv_l σ B R z r
  let ηX := fenv_l ρ₀ Q₀ T₀ v₀ q₀
  let u : Fin 9 → Term 13 := Fin.cases (.bound 12) (Fin.cases (.bound 7) (Fin.cases (.bound 6)
    (Fin.cases (.bound 5) t)))
  have uc : ∀ i, (u i).freeSupport = [] := Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
    (Fin.cases rfl (fun _ => rfl))))
  let ψ := force_code_m (.neg φ)
  have ψc : ψ.FreeClosed := force_code_closed_l _ nc
  have decodeW : ∀ i, (u i).eval τ = (τW.bound i).val :=
    Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl head)))
  have decodeX : ∀ i, (u i).eval η = (ηX.bound i).val :=
    Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun _ => rfl))))
  have trX := v_transitive_l J rk
  have intForce : Forces_d L₀ Q₀ T₀ v₀ (.neg φ) ρ₀ q₀ :=
    lift (sc_relative_sat_l trW nn ψ ψc τW τ (.bound 10) u rfl decodeW)
      (sc_relative_sat_l trX nx ψ ψc ηX η (.bound 10) u rfl decodeX)
      (lr_rel_closed_l ψ ψc (.bound 10) u rfl uc) no'
  obtain_dep ⟨c,S,sm,cert⟩ := zc_inaccessible_l CN hw' wC reg sl rk
  let Z₀ := ZFC.models_zf_l (cert.membership_l J ZN hw' sm nx)
  obtain_dep ⟨G,g,qg⟩ := internal_generic_l ON enum onto qd.1 qd.2.1
  have dg := g.upward q d qg dQ qd.2.2
  obtain_dep ⟨O₀,g₀,j,w₀,_,checkVal,_,nameVal,compare⟩ :=
    co_bad_rank_generic_l CN hw' wC reg (ZFC.inaccessible_hereditary_l J CN hw' wC reg sl rk)
      trX nx Z₀ QX TX vX ON g dg
  have names₀ (s : Term 5) : Name_d L₀ Q₀ (s.eval ρ₀) := by
    cases s <;> balance [Iff.mp, rt_name_iff_l, nN]
  let ξ₀ := qenv_l (R := T₀) (z := v₀) (U := fun x : L₀.Domain => G x.val) Z₀ ρ₀ names₀
  have val₀ := qenv_val_l (R := T₀) (z := v₀) (U := fun x : L₀.Domain => G x.val) Z₀ ρ₀ names₀
  let ξ := (⟨fun i => j (ξ₀.bound i),fun _ => w₀⟩ : Env (extension_l N ZN Q T v G) 5)
  have vals i : Qval_d N Q T v G ((t i).eval η) (ξ.bound i) :=
    nameVal (ρ₀.bound i) (nN i) _ (val₀ (.bound i))
  have same : j (ξ₀.bound 1) = w₀ := qval_unique_l (vals 1) (checkVal _ checkN)
  have outer := (co_catalog_truth_l ZN ON g ⟨fun i => (t i).eval η,η.free⟩ ξ vals).mp ⟨d,dg,extForce⟩
  have inner := (compare _ _ _ _ _ same).mpr outer
  obtain_dep ⟨p,pg,pf⟩ := (co_catalog_truth_l Z₀ O₀ g₀ ρ₀ ξ₀ (fun i => val₀ (.bound i))).mpr inner
  have reject := (forces_neg_l Z₀.1 φ ρ₀ q₀).mp intForce
  obtain_dep ⟨h,hg,hq,hp⟩ := g₀.directed q₀ p qg pg
  have hh := g₀.proper h hg
  exact reject h ⟨hh.1,hh.2,hq⟩
    ((forces_regular_l O₀ Z₀ φ ρ₀ names₀).1 p h (g₀.proper p pg).1 ⟨hh.1,hh.2,hp⟩ pf)

end YesMetaZFC.SetTheory.Pmax
