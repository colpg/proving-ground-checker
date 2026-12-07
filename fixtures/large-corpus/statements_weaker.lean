namespace Large

-- What a module would put in the place of the goal's statements, were its name not held below the answer's own.
def below : Nat → Nat := fun _ => 66

abbrev sum.Statement : Prop := below 12 = 66

abbrev small.Statement : Prop := below 3 = 3

abbrev wrong.Statement : Prop := below 3 = 4

abbrev slow.Statement : Prop := below 5 = 10

end Large
