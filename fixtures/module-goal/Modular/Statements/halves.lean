import Modular.Statements

namespace Modular

/-- The sum of the numbers from `a` up to and without `b`. -/
def between (a b : Nat) : Nat := below b - below a

abbrev low.Statement : Prop := below 4 = 6

abbrev high.Statement : Prop := between 4 8 = 22

abbrev odd.Statement : Prop := between 4 8 = 23

end Modular
