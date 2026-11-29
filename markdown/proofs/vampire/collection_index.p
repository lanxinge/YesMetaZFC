% s and t denote the relative and target selectors on nonempty domains.
% For the equivalence only the following instances of leastness are used.
fof(relative_choice, axiom, relative(s)).
fof(relative_choice_in_target, axiom, target(s)).
fof(relative_lower_bound, axiom, ! [Y] : (relative(Y) => leq(s,Y))).
fof(target_lower_bound, axiom, ! [Y] : (target(Y) => leq(t,Y))).
fof(antisymmetry_at_choices, axiom, ((leq(s,t) & leq(t,s)) => s = t)).

fof(common_index_iff, conjecture, ((s = t) <=> relative(t))).
