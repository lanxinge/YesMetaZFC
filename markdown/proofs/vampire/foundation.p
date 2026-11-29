% One membership-induction instance for the formula B not in C.
fof(induction_not_in_c, axiom,
    ! [C] :
      ( ( ! [B] :
            ( ( ! [Y] : (mem(Y,B) => ~ mem(Y,C)) )
              => ~ mem(B,C) ) )
        => ( ! [B] : ~ mem(B,C) ) ) ).

% The foundation sentence in SetTheory/Axioms/Common.lean.
fof(foundation, conjecture,
    ! [C] :
      ( ( ? [Z] : mem(Z,C) )
        => ( ? [M] :
               ( mem(M,C)
                 & ( ! [Y] : (mem(Y,C) => ~ mem(Y,M)) ) ) ) ) ).
