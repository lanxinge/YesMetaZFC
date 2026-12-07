import YesMetaZFC.Model.Forcing.Order.NameLetters
import YesMetaZFC.Model.Forcing.Order.JointParameters
import YesMetaZFC.Model.Forcing.Order.GenericTreeGround
import YesMetaZFC.Model.Forcing.Order.NameContext
import YesMetaZFC.Model.Forcing.Order.QueryTree
import YesMetaZFC.Model.SetTheory.Reflection.SkolemWitnessTree
import YesMetaZFC.SetTheory.Notation.Predicate

/-! # 实际树字母、投影图和登记列的有限公式

逐项编码已有证书的全部字段；满足公式当且仅当原证书成立。
这些公式用于同时反射原树的坐标空间，不能以节点谓词代替投影和登记证书。
-/
namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project SetTheory.InnerModel SetTheory.Internal
universe u
variable {M : Structure.{u}}

set_predicate Cl_pair_read_d / cl_pair_read_m (Y d h) in M :=
  ⟪∀ v x y, v ∈ Y → kpair_sat_l(v, x, y) → rd_entry0_sat_l(v, x, d) ∧ rd_entry0_sat_l(v, y, h)⟫


variable (hZF : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)

set_predicate Jt_letters_check_d / jt_letters_m (ω A B Z W Y a b c d l r) in M using I, hZF, hZF.1 satisfies jt_letters_read_l :=
  ⟪Formula.satisfies_isCartesianProduct_iff(Z, A, B) ∧ Formula.satisfies_isCartesianProduct_iff(W, ω, ω) ∧
    Formula.satisfies_isCartesianProduct_iff(Y, Z, W) ∧ Formula.satisfies_isFunctionFromTo_iff(a, Y, Z) ∧
    Formula.satisfies_isFunctionFromTo_iff(b, Y, W) ∧ Formula.satisfies_isFunctionFromTo_iff(c, Z, A) ∧
    Formula.satisfies_isFunctionFromTo_iff(d, Z, B) ∧ Formula.satisfies_isFunctionFromTo_iff(l, W, ω) ∧
    Formula.satisfies_isFunctionFromTo_iff(r, W, ω) ∧ cl_pair_read_sat_l(Z, c, d) ∧
    cl_pair_read_sat_l(W, l, r) ∧ cl_pair_read_sat_l(Y, a, b)⟫

theorem jt_letters_sat_l {n} (ρ : Env M n) (ω A B Z W Y a b c d l r : Term n) :
    Formula.satisfies ρ (jt_letters_m ω A B Z W Y a b c d l r) ↔
      Jt_letters_d hZF (ω.eval ρ) (A.eval ρ) (B.eval ρ) (Z.eval ρ) (W.eval ρ) (Y.eval ρ) (a.eval ρ) (b.eval ρ) (c.eval ρ) (d.eval ρ) (l.eval ρ) (r.eval ρ) := by
  rw [jt_letters_read_l hZF]
  constructor <;> rintro ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11⟩ <;> exact_pack ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11⟩

set_predicate Nr_letters_check_d / nr_letters_m (ω A Z W H a b c d l r Y dx dh) in M using I, hZF, hZF.1 satisfies nr_letters_read_l :=
  ⟪jt_letters_sat_l(ω, A, ω, Z, W, H, a, b, c, d, l, r) ∧ Formula.satisfies_isCartesianProduct_iff(Y, ω, H) ∧
    Formula.satisfies_isFunctionFromTo_iff(dx, Y, ω) ∧ Formula.satisfies_isFunctionFromTo_iff(dh, Y, H) ∧
    cl_pair_read_sat_l(Y, dx, dh)⟫

theorem nr_letters_sat_l {n} (ρ : Env M n) (ω A Z W H a b c d l r Y dx dh : Term n) :
    Formula.satisfies ρ (nr_letters_m ω A Z W H a b c d l r Y dx dh) ↔
      Nr_letters_d hZF (ω.eval ρ) (A.eval ρ) (Z.eval ρ) (W.eval ρ) (H.eval ρ) (a.eval ρ) (b.eval ρ) (c.eval ρ) (d.eval ρ) (l.eval ρ) (r.eval ρ) (Y.eval ρ) (dx.eval ρ) (dh.eval ρ) := by
  rw [nr_letters_read_l hZF]
  constructor <;> rintro ⟨h0,h1,h2,h3,h4⟩ <;> exact ⟨h0,h1,h2,h3,h4⟩

set_predicate Jt_projection_check_d / jt_projection_m (a c d ds hg lg de df) in M using I satisfies jt_projection_read_l :=
  ⟪∃ s p g, fseq_recode_sat_l(c, a, s) ∧ fseq_recode_sat_l(ds, s, de) ∧ fseq_recode_sat_l(d, a, p) ∧
    fseq_recode_sat_l(hg, p, g) ∧ fseq_recode_sat_l(lg, g, df)⟫

theorem jt_projection_sat_l {n} (ρ : Env M n) (a c d ds hg lg de df : Term n) :
    Formula.satisfies ρ (jt_projection_m a c d ds hg lg de df) ↔
      Jt_projection_d hZF (a.eval ρ) (c.eval ρ) (d.eval ρ) (ds.eval ρ) (hg.eval ρ) (lg.eval ρ) (de.eval ρ) (df.eval ρ) := by
  simp only [jt_projection_read_l hZF, Jt_projection_check_d, Jt_projection_d]

set_predicate Jt_params_check_d / jt_params_m (ω X Q T C) in M satisfies jt_params_read_l :=
  ⟪fn0_sat_l(ω, X, C) ∧ (∃ i, rd_entry0_sat_l(i, Q, C)) ∧ (∃ i, rd_entry0_sat_l(i, T, C))⟫

theorem jt_params_sat_l (hE : Extensional M) {n} (ρ : Env M n) (ω X Q T C : Term n) :
    Formula.satisfies ρ (jt_params_m ω X Q T C) ↔ Jt_params_d (ω.eval ρ) (X.eval ρ) (Q.eval ρ) (T.eval ρ) (C.eval ρ) := by
  rw [jt_params_read_l hE]
  constructor <;> rintro ⟨f,q,t⟩ <;> exact ⟨f,q,t⟩

end YesMetaZFC.Model.Forcing.Internal

/-! ## 构枝所用整套有限树证书的原公式

每个公式保存全部字母空间、实际投影、有限列空间、树闭性和精确节点方程。
语义等价直接恢复已有证书，所以反射后的构枝使用原树的全部数据。
-/
namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project SetTheory.InnerModel SetTheory.Internal SetTheory.Descriptive
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)

set_predicate Sh_tree_check_d / sh_tree_m (ω c X R u C L T E K Q D J Y d h F A) in M using I, hZF, hZF.1 satisfies sh_tree_read_l :=
  ⟪smdl_sat_l(c, X, R) ∧ ssk_sat_l(ω, c, X, u, C, L, T, E, K) ∧ fseq_space_sat_l(ω, ω, Q) ∧
    Formula.satisfies_isCartesianProduct_iff(D, T, Q) ∧ Formula.satisfies_isInjectionFromTo_iff(J, D, ω) ∧
    Formula.satisfies_isCartesianProduct_iff(Y, X, ω) ∧ Formula.satisfies_isFunctionFromTo_iff(d, Y, X) ∧
    Formula.satisfies_isFunctionFromTo_iff(h, Y, ω) ∧ cl_pair_read_sat_l(Y, d, h) ∧
    fseq_space_sat_l(ω, Y, F) ∧ tree_sat_l(F, A) ∧ (∀ p, p ∈ A ↔ cl_word_sat_l(ω, X, T, J, K, Y, d, h, p))⟫

theorem sh_tree_sat_l {n} (ρ : Env M n) (ω c X R u C L T E K Q D J Y d h F A : Term n) :
    Formula.satisfies ρ (sh_tree_m ω c X R u C L T E K Q D J Y d h F A) ↔
      Sh_tree_d hZF (ω.eval ρ) (c.eval ρ) (X.eval ρ) (R.eval ρ) (u.eval ρ) (C.eval ρ) (L.eval ρ) (T.eval ρ) (E.eval ρ) (K.eval ρ) (Q.eval ρ) (D.eval ρ) (J.eval ρ) (Y.eval ρ) (d.eval ρ) (h.eval ρ) (F.eval ρ) (A.eval ρ) := by
  rw [sh_tree_read_l hZF]
  constructor <;> rintro ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11⟩ <;> exact_pack ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11⟩

set_predicate Gn_tree_check_d / gn_tree_m (ω X Q T Z Y d h l r F A) in M using I, hZF, hZF.1 satisfies gn_tree_read_l :=
  ⟪Formula.satisfies_isCartesianProduct_iff(Z, Q, ω) ∧ Formula.satisfies_isCartesianProduct_iff(Y, X, Z) ∧
    Formula.satisfies_isFunctionFromTo_iff(d, Y, X) ∧ Formula.satisfies_isFunctionFromTo_iff(h, Y, Z) ∧
    Formula.satisfies_isFunctionFromTo_iff(l, Z, Q) ∧ Formula.satisfies_isFunctionFromTo_iff(r, Z, ω) ∧
    cl_pair_read_sat_l(Z, l, r) ∧ cl_pair_read_sat_l(Y, d, h) ∧ fseq_space_sat_l(ω, Y, F) ∧
    tree_sat_l(F, A) ∧ (∀ p, p ∈ A ↔ gn_word_sat_l(ω, X, Q, T, Y, d, h, l, r, p))⟫

theorem gn_tree_sat_l {n} (ρ : Env M n) (ω X Q T Z Y d h l r F A : Term n) :
    Formula.satisfies ρ (gn_tree_m ω X Q T Z Y d h l r F A) ↔
      Gn_tree_d hZF (ω.eval ρ) (X.eval ρ) (Q.eval ρ) (T.eval ρ) (Z.eval ρ) (Y.eval ρ) (d.eval ρ) (h.eval ρ) (l.eval ρ) (r.eval ρ) (F.eval ρ) (A.eval ρ) := by
  rw [gn_tree_read_l hZF]
  constructor <;> rintro ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩ <;> exact_pack ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩

set_predicate Jt_tree_check_d / jt_tree_m (ω X Q C Ys Yg Zg Fs As Fg Ag ds dg hg lg Z W Y a b c d l r F A) in M using I, hZF, hZF.1 satisfies jt_tree_read_l :=
  ⟪jt_letters_sat_l(ω, Ys, Yg, Z, W, Y, a, b, c, d, l, r) ∧ Formula.satisfies_isFunctionFromTo_iff(ds, Ys, X) ∧
    Formula.satisfies_isFunctionFromTo_iff(dg, Yg, X) ∧ Formula.satisfies_isFunctionFromTo_iff(hg, Yg, Zg) ∧
    Formula.satisfies_isFunctionFromTo_iff(lg, Zg, Q) ∧ fseq_space_sat_l(ω, Ys, Fs) ∧
    fseq_space_sat_l(ω, Yg, Fg) ∧ tree_sat_l(Fs, As) ∧ tree_sat_l(Fg, Ag) ∧ fseq_space_sat_l(ω, Y, F) ∧
    tree_sat_l(F, A) ∧ (∀ p, p ∈ A ↔ jt_word_sat_l(ω, Y, As, Ag, ds, dg, hg, lg, a, b, c, d, l, r, C, p))⟫

theorem jt_tree_sat_l {n} (ρ : Env M n) (ω X Q C Ys Yg Zg Fs As Fg Ag ds dg hg lg Z W Y a b c d l r F A : Term n) :
    Formula.satisfies ρ (jt_tree_m ω X Q C Ys Yg Zg Fs As Fg Ag ds dg hg lg Z W Y a b c d l r F A) ↔
      Jt_tree_d hZF (ω.eval ρ) (X.eval ρ) (Q.eval ρ) (C.eval ρ) (Ys.eval ρ) (Yg.eval ρ) (Zg.eval ρ) (Fs.eval ρ) (As.eval ρ) (Fg.eval ρ) (Ag.eval ρ) (ds.eval ρ) (dg.eval ρ) (hg.eval ρ) (lg.eval ρ) (Z.eval ρ) (W.eval ρ) (Y.eval ρ) (a.eval ρ) (b.eval ρ) (c.eval ρ) (d.eval ρ) (l.eval ρ) (r.eval ρ) (F.eval ρ) (A.eval ρ) := by
  rw [jt_tree_read_l hZF]
  constructor <;> rintro ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11⟩ <;> exact_pack ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11⟩

set_predicate Nr_tree_check_d / nr_tree_m (ω X Q T A F₀ A₀ de df Z W H a b c d l r Y dx dh F S) in M using I, hZF, hZF.1 satisfies nr_tree_read_l :=
  ⟪nr_letters_sat_l(ω, A, Z, W, H, a, b, c, d, l, r, Y, dx, dh) ∧
    Formula.satisfies_isFunctionFromTo_iff(de, A, X) ∧ Formula.satisfies_isFunctionFromTo_iff(df, A, Q) ∧
    fseq_space_sat_l(ω, A, F₀) ∧ tree_sat_l(F₀, A₀) ∧ fseq_space_sat_l(ω, Y, F) ∧ tree_sat_l(F, S) ∧
    (∀ p, p ∈ S ↔ nr_word_sat_l(ω, X, Q, T, Y, A₀, de, df, a, b, c, d, l, r, dx, dh, p))⟫

theorem nr_tree_sat_l {n} (ρ : Env M n) (ω X Q T A F₀ A₀ de df Z W H a b c d l r Y dx dh F S : Term n) :
    Formula.satisfies ρ (nr_tree_m ω X Q T A F₀ A₀ de df Z W H a b c d l r Y dx dh F S) ↔
      Nr_tree_d hZF (ω.eval ρ) (X.eval ρ) (Q.eval ρ) (T.eval ρ) (A.eval ρ) (F₀.eval ρ) (A₀.eval ρ) (de.eval ρ) (df.eval ρ) (Z.eval ρ) (W.eval ρ) (H.eval ρ) (a.eval ρ) (b.eval ρ) (c.eval ρ) (d.eval ρ) (l.eval ρ) (r.eval ρ) (Y.eval ρ) (dx.eval ρ) (dh.eval ρ) (F.eval ρ) (S.eval ρ) := by
  rw [nr_tree_read_l hZF]
  constructor <;> rintro ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ <;> exact_pack ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩

section
variable {M : YesMetaZFC.SetTheory.Structure} (φ : Formula 1 4) (hc : φ.FreeClosed) (hZF : M.Models ZF)

set_predicate qs_tree_native_d[φ] / qs_tree_m[φ] (X Q T σ ω a₀ Y de df a b c d l r dx dh F S S') in M using φ, hc, hZF satisfies qs_tree_shape_l :=
  ⟪tree_sat_l(F, S') ∧ (∀ q, q ∈ S' ↔ q ∈ S ∧
    qs_word_sat_l(X, Q, T, σ, ω, a₀, Y, de, df, a, b, c, d, l, r, dx, dh, q))⟫

end

@[simp] theorem qs_tree_closed_l {n} {φ : Formula 1 4} (hc : φ.FreeClosed) 
    (X Q T σ ω a₀ Y de df a b c d l r dx dh F S S' : Term n)
    (h0 : X.freeSupport = []) (h1 : Q.freeSupport = []) (h2 : T.freeSupport = []) (h3 : σ.freeSupport = []) (h4 : ω.freeSupport = []) (h5 : a₀.freeSupport = []) (h6 : Y.freeSupport = []) (h7 : de.freeSupport = []) (h8 : df.freeSupport = []) (h9 : a.freeSupport = []) (h10 : b.freeSupport = []) (h11 : c.freeSupport = []) (h12 : d.freeSupport = []) (h13 : l.freeSupport = []) (h14 : r.freeSupport = []) (h15 : dx.freeSupport = []) (h16 : dh.freeSupport = []) (h17 : F.freeSupport = []) (h18 : S.freeSupport = []) (h19 : S'.freeSupport = []) :
    (qs_tree_m φ X Q T σ ω a₀ Y de df a b c d l r dx dh F S S').FreeClosed := by
  simp -implicitDefEqProofs [qs_tree_m,Definitional.Formula.FreeClosed,hc,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19]

theorem qs_tree_sat_l {n} {φ : Formula 1 4} (hc : φ.FreeClosed) 
    (ρ : Env M n) (X Q T σ ω a₀ Y de df a b c d l r dx dh F S S' : Term n)
    {A F₀ A₀ Z W H : M.Domain}
    (base : Nr_tree_d hZF (ω.eval ρ) (X.eval ρ) (Q.eval ρ) (T.eval ρ) A F₀ A₀
      (de.eval ρ) (df.eval ρ) Z W H (a.eval ρ) (b.eval ρ) (c.eval ρ) (d.eval ρ) (l.eval ρ) (r.eval ρ) (Y.eval ρ) (dx.eval ρ) (dh.eval ρ) (F.eval ρ) (S.eval ρ)) :
    Formula.satisfies ρ (qs_tree_m φ X Q T σ ω a₀ Y de df a b c d l r dx dh F S S') ↔ Qs_tree_d hZF φ base (σ.eval ρ) (a₀.eval ρ) (S'.eval ρ) := by
  simp only [qs_tree_m,Formula.satisfies_conj_iff,Formula.satisfies_forall_iff,Formula.satisfies_iff_iff,
    Formula.satisfies_mem_iff,tree_sat_l,qs_word_sat_l hZF hc,Definitional.Term.eval_weaken]
  constructor <;> rintro ⟨tree,nodes⟩ <;> exact ⟨tree,nodes⟩

end YesMetaZFC.Model.Forcing.Internal
