import LeanLab.Graph
open GraphTheory

def G : Graph where
  rows := [
      [false, false, true, false, true, false, false, true, true, false],
      [false, false, false, false, false, false, false, false, true, false],
      [true, false, false, false, false, false, true, false, false, true],
      [false, false, false, false, true, false, false, false, false, false],
      [true, false, false, true, false, false, false, false, false, false],
      [false, false, false, false, false, false, false, false, true, false],
      [false, false, true, false, false, false, false, false, false, false],
      [true, false, false, false, false, false, false, false, false, false],
      [true, true, false, false, false, true, false, false, false, false],
      [false, false, true, false, false, false, false, false, false, false]]

#eval G.n
#eval G.nbrsOf [0]
#eval G.step [] [0]
#eval G.reachableFrom 0
#eval G.reachableFrom 1
#eval G.coversAll 0
#eval G.coversAll 1
#eval List.map (fun v => (v, G.coversAll v)) G.vertices
#eval List.map (fun v => G.ecc v) G.vertices
#eval G.rad
#eval G.diam
#eval G.gamma
#eval G.connected
#eval G.isCounterexample
