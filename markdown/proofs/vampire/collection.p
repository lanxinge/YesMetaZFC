% a is the source set, b the transitive reflection level L_v.
% theta_b is theta relativized to b. Other parameters are held fixed.
fof(source_in_level, axiom,
    ! [X] : (mem(X,a) => mem(X,b)) ).

fof(reflect_existence, axiom,
    ! [X] :
      ( ( mem(X,b) & ( ? [Y] : theta(X,Y) ) )
        => ( ? [Y] : (mem(Y,b) & theta_b(X,Y)) ) ) ).

fof(reflect_matrix_back, axiom,
    ! [X,Y] :
      ( (mem(X,b) & mem(Y,b) & theta_b(X,Y)) => theta(X,Y) ) ).

fof(collection_with_level_b, conjecture,
    ( ( ! [X] : (mem(X,a) => ( ? [Y] : theta(X,Y) )) )
      => ( ! [X] :
             ( mem(X,a) => ( ? [Y] : (mem(Y,b) & theta(X,Y)) ) ) ) ) ).
