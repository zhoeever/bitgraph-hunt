import LeanLab.Graph
open GraphTheory
-- путь 0-1-2-...-9: rad=5, diam=9, gamma=3
def path10 : Graph where
  rows := (List.range 10).map (fun i => (List.range 10).map (fun j => (i+1 == j) || (j+1 == i)))
-- звезда K1,9: rad=1, diam=2, gamma=1
def star10 : Graph where
  rows := (List.range 10).map (fun i => (List.range 10).map (fun j => (i == 0 && j != 0) || (j == 0 && i != 0)))
#eval (path10.connected, path10.rad, path10.diam, path10.gamma)   -- (true,5,9,3)
#eval (star10.connected, star10.rad, star10.diam, star10.gamma)   -- (true,1,2,1)
#eval (path10.isCounterexample, star10.isCounterexample)          -- (false,false)
