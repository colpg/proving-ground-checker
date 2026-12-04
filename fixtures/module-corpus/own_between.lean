namespace Modular

def below : Nat → Nat
  | 0 => 0
  | n + 1 => below n + n

def between (_ _ : Nat) : Nat := 22

abbrev high.Statement : Prop := between 4 8 = 22

end Modular

theorem Modular.high : Modular.high.Statement := rfl
