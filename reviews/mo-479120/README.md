# Rowland bounds for MathOverflow 479120

[Question](https://mathoverflow.net/questions/479120) and [crosspost](https://math.stackexchange.com/questions/4973119). Starting at positive index h with integer x>h, a h x t is a_(h+t). Compare OMA mo-479120 (#34009). We ask even about eventual bounds, avoiding reliance on any convention for whether the initial index counts.

Row.main classifies eventual validity of 3(n+1) ≤ 2a_n. Row.exceptional proves that for x=h+2 or (h,x)=(1,2) we have a_n=n+2 throughout n>h. In all other cases Row.effective proves validity for n≥6(h+2). Row.both includes a_n≤3n if x≤3h. Row.upperStays formalizes the comparison behind [Rowland 2008](https://cs.uwaterloo.ca/~erowland/papers/A_natural_prime-generating_recurrence.pdf), Proposition 1. An arbitrary large start need not satisfy the upper bound immediately. Eventual entry into that upper bound for arbitrary starts is outside this result.

Write d=a_n−n−1. After two steps in a nonexceptional orbit, d is odd and ≥3. At its next increase, j steps later, g=gcd(d,n+j) satisfies j≤g since otherwise n+j−g would already trigger an increase. Thus 6d grows by 6(g−1)≥4j, preserving 4n≤4(h+2)+6d at these times. While below the desired bound, 2d≤n forces n≤4(h+2), hence n+j≤6(h+2). Once reached the bound persists because at 2d=n+1 the next gcd is d.

Lean modules Deviation, Jump, Bounds, Solution. Run lake update, lake exe cache get, then lake env bash verify.sh in a clean directory containing the files. No additional axioms beyond propext, Classical.choice and Quot.sound.
