import LeanLab.Graph
open GraphTheory

def petersen : Graph where
  rows := [
    [false, true, false, false, true, true, false, false, false, false],
    [true, false, true, false, false, false, true, false, false, false],
    [false, true, false, true, false, false, false, true, false, false],
    [false, false, true, false, true, false, false, false, true, false],
    [true, false, false, true, false, false, false, false, false, true],
    [true, false, false, false, false, false, false, true, true, false],
    [false, true, false, false, false, false, false, false, true, true],
    [false, false, true, false, false, true, false, false, false, true],
    [false, false, false, true, false, true, true, false, false, false],
    [false, false, false, false, true, false, true, true, false, false]
  ]

#eval petersen.n
#eval petersen.isSimple
#eval petersen.connected
#eval petersen.rad
#eval petersen.diam
#eval petersen.gamma
#eval petersen.isCounterexample

example : petersen.isSimple = true := by decide
example : petersen.connected = true := by decide
example : petersen.rad = 2 := by decide
example : petersen.gamma = 3 := by decide
example : petersen.gamma > petersen.rad := by decide
