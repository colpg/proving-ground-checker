import Large.Statements

#eval IO.FS.writeFile ".lake/ran-module" "ran"

theorem Large.Parts.whole : Large.below 12 = 66 := by decide
