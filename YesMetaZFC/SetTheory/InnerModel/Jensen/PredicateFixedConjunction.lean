import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFixedFormula

/-! # 有限自然数支持在公式合取下封闭
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X c R S j P P' i x a b A h p u v α χ m B Q U : M.Domain}
variable {Q' e₂ e₁ K l : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (hs : Spred_d I c X B R)
include Z hw oa lx hs
variable {m : Nat} {Φ Ψ : (Fin m → M.Domain) → Prop}

/-- 合取只合并两份自然数支持，指定参数的位置不变。 -/
theoremₛ Rz_form_d.and_l (a : Rz_form_d hs ω p Φ) (b : Rz_form_d hs ω p Ψ) :
    Rz_form_d hs ω p (fun v => Φ v ∧ Ψ v) := by
  have tr := ja_value_trans_l K lx
  haveₛ⟨x,xx⟩ := hs.1.2.1
  have nat := ja_nat_subset_l Z hw lx xx
  haveₛ⟨P,Px,fp,wp,χ,left,read⟩ := a
  haveₛ⟨Q,qx,fq,wq,ψ,right,test⟩ := b
  haveₛ⟨U,S,ux,sx,fin,sub,tag⟩ := ja_np_exists_l Z hw oa lx (hw.isLimitOrdinal k) nat nat Px qx fp fq wp wq
  have rules := rp_closed_l hs
  have pack : Rp_form_d hs (l := 4) (fun v => Ra_np_d (v 2) (v 1) (v 0) (v 3)) :=
    rp_delta_l Z hs tr (set! (Q P U S) ⟪⌜ra_np_m⌝ₚ(U,P,Q,S)⟫) (ra_np_delta_l ..)
      (by closedₛ) (fun _ => ra_np_sat_l k ..)
  let args (j : Fin (m+5)) : Fin (m+2) → Fin (m+5) :=
    Fin.cases j (Fin.cases 4 fun i => i.succ.succ.succ.succ.succ)
  let cols : Fin 4 → Fin (m+5) := fun i => ⟨i.val,by omega⟩
  have both := rules.conj (rules.rename left (args 1)) (rules.rename right (args 0))
  have form := rules.ex (rules.ex (rules.ex (rules.conj (rules.rename pack cols) both)))
  refine ⟨S,sx,fin,sub,_,form,fun v inside => (and_congr (read _ inside) (test _ inside)).trans ?_⟩
  let extend (U P Q : M.Domain) : Fin (m+5) → M.Domain :=
    Fin.cases Q (Fin.cases P (Fin.cases U (Fin.cases S (Fin.cases p v))))
  have e₁ u : (fun i => extend u P Q (args 1 i)) = Fin.cases P (Fin.cases p v) :=
    funext (Fin.cases rfl (Fin.cases rfl fun _ => rfl))
  have e₂ u : (fun i => extend u P Q (args 0 i)) = Fin.cases Q (Fin.cases p v) :=
    funext (Fin.cases rfl (Fin.cases rfl fun _ => rfl))
  have eq u : χ (fun i => extend u P Q (args 1 i)) ∧ ψ (fun i => extend u P Q (args 0 i)) ↔
      χ (Fin.cases P (Fin.cases p v)) ∧ ψ (Fin.cases Q (Fin.cases p v)) := by rw [e₁,e₂]
  constructor
  · intro ok
    exact ⟨U,ux,P,Px,Q,qx,tag,(eq U).mpr ok⟩
  rintro ⟨u,_,P',_,Q',_,key,ok⟩
  change Ra_np_d u P' Q' S at key
  obtain ⟨rfl,rfl⟩ := tag.unique_l Z hw key
  exact (eq u).mp ok

theoremₛ rz_closed_l (p : M.Domain) : Rdf_closed_d X (fun {_} => Rz_form_d hs ω p) :=
  ⟨fun h => h.congr_l,fun h => h.reindex_l,fun h => h.and_l Z hw oa lx hs,fun h => h.exists_l⟩

end YesMetaZFC.SetTheory.InnerModel
