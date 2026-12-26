import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateParallelTables
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.Values

/-! # 共同支撑上的变参数理论代表
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X d γ f f' P i x y a r n t q p u w E L : M.Domain}

/-- 在一切完整赋值上，只要第一项低于 γ，第三个名字便是前两项的真理论。 -/
def Ej_table_d (d L E γ p q r : M.Domain) : Prop :=
  ∀ w, Fn0_d L d w → ∀ i y t, Ew_value_d d L p w i → Ew_value_d d L q w y →
    Ew_value_d d L r w t → M.mem i γ → Rth_at_d E i y t

/-- 一张共同支撑上的图按任意赋值正确解释名字 p。 -/
def Ej_read_d (d L X n a p : M.Domain) (Φ : M.Domain → M.Domain → Prop) : Prop :=
  ∀ w, Fn0_d L d w → ∀ u, Cp0_d n L d a w u → ∀ y, M.mem y X → (Φ u y ↔ Ew_value_d d L p w y)

variable {Φ Ψ : M.Domain → M.Domain → Prop}

theoremₛ Ej_read_d.value_l (k : M.Models KP) (np : Eg_word_d ω P d L X p)
    (read : Ej_read_d d L X n a p Φ) (fw : Fn0_d L d w) (cu : Cp0_d n L d a w u)
    (pi : Ew_value_d d L p w i) :
    M.mem i X ∧ ∀ x, M.mem x X → (Φ u x ↔ x = i) := by
  haveₛ⟨_,xx,_,same⟩ := np.value_l k fw
  exact ⟨same _ pi ▸ xx,fun x hx => (read w fw u cu x hx).trans
    ⟨fun px => np.unique_l k fw px pi,fun eq => eq.symm ▸ pi⟩⟩

theoremₛ ej_table_l (k : M.Models KP)
    (np : Eg_word_d ω P d L X p) (nq : Eg_word_d ω P d L X q)
    (first : Ej_read_d d L X n a p Φ) (second : Ej_read_d d L X n a q Ψ)
    (tab : Rj_tables_d X E γ f Φ Ψ) (tag : Rd_triple_d r n a f')
    (copy : ∀ u t, Rd_entry_d u t f' → Rd_entry_d u t f) : Ej_table_d d L E γ p q r := by
  intro w fw i y t pi qy rt ig
  haveₛ⟨u,cu,ut⟩ := (Ew_value_d.read_l tag).mp rt
  haveₛ⟨ix,one⟩ := first.value_l k np fw cu pi
  haveₛ⟨yx,two⟩ := second.value_l k nq fw cu qy
  exact tab _ _ _ _ (copy _ _ ut) ig ix yx one two

end YesMetaZFC.SetTheory.LargeCardinal
