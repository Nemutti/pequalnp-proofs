import SmallFastPlanes
-- ec4e28a85d38e6fab1e5a73d11a168a8371457e353b64492740a4a9e6a615027
namespace PEqualNP.Outside.Astra178.Missing.MinorPlanes

def fitsLeaf (r : BitVec 64) : Bool :=
  (r &&& ~~~(leafTable 0) == 0) || (r &&& ~~~(leafTable 1) == 0) ||
  (r &&& ~~~(leafTable 2) == 0) || (r &&& ~~~(leafTable 3) == 0)

def treeCells : List (BitVec 64) := (List.ofFn fun h : Fin 3 => List.ofFn (cellTable h)).flatten
def unsignedTable : List (BitVec 64) :=
  (List.ofFn fun x : Fin 8 => (List.ofFn fun y : Fin 8 => List.ofFn fun z : Fin 8 =>
    tablePlane false (x,y,z)).flatten).flatten

def lastOn (qs : List (BitVec 64)) (r : BitVec 64) : Bool :=
  qs.any fun q => fitsLeaf (r &&& q) && fitsLeaf (r &&& ~~~q)

def sideTwo (r : BitVec 64) : Bool :=
  unsignedTable.any fun q => lastOn treeCells (r &&& q) && lastOn treeCells (r &&& ~~~q)

def sideOne (r : BitVec 64) : Bool :=
  unsignedTable.any fun q =>
    (lastOn treeCells (r &&& q) && lastOn unsignedTable (r &&& ~~~q)) ||
    (lastOn treeCells (r &&& ~~~q) && lastOn unsignedTable (r &&& q))

def blocksThreeCells (m : Mask) : Bool :=
  let r := tablePlane false m
  !(sideTwo r && sideOne (~~~r)) && !(sideTwo (~~~r) && sideOne r)

end PEqualNP.Outside.Astra178.Missing.MinorPlanes
