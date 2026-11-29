import YesMetaZFC.Model.Forcing.Truth.OrderCongruence

namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project

/-- 一次组合多个闭正文时，让每个正文携带自己的闭性证明。 -/
theorem force_closed_read_l {M : SetTheory.Structure} (hE : Extensional M) {n d}
    (φ : {body : Formula 1 n // body.FreeClosed}) (ρ : Env M d) (v : Fin n → Term d)
    (B R z p a : Term d) :
    Formula.satisfies ρ (force_at_m φ.val v B R z p) ↔
      Forces_d M (B.eval ρ) (R.eval ρ) (z.eval ρ) φ.val
        ⟨fun i => (v i).eval ρ, fun _ => a.eval ρ⟩ (p.eval ρ) :=
  force_at_anchor_sat_l hE φ.val φ.property ρ v B R z p a

end YesMetaZFC.Model.Forcing.Internal
