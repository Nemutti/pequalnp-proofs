import SmallWordMasks
-- 06690916d7f2277247e06435e0f277d5b8e232f5bafa88eb5fce4c59aa91973b
namespace PEqualNP.Outside.Astra178.Missing.MinorPlanes
open PEqualNP.Outside.RectangleSearch (LittlePoint)

def cellTable : Fin 3 → Fin 4 → BitVec 64 :=
  ![![1229782938247303441,2459565876494606882,4919131752989213764,9838263505978427528],
    ![4222189076152335,67555025218437360,1080880403494997760,17294086455919964160],
    ![65535,4294901760,281470681743360,18446462598732840960]]

set_option maxRecDepth 4000 in
theorem cell_table_spec : ∀ h b (p : LittlePoint),
    (cellTable h b).getLsbD (encodePoint p).val=decide (p h=b) := by decide

def tableColumn (h : Fin 3) (k : Fin 8) : BitVec 64 :=
  (if k.val.testBit 0 then cellTable h 0 else 0) ^^^
    ((if k.val.testBit 1 then cellTable h 1 else 0) ^^^
    (if k.val.testBit 2 then cellTable h 2 else 0))

def columnAnswer (k : Fin 8) (b : Fin 4) := if b.val<3 then k.val.testBit b.val else false

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
theorem table_column_spec : ∀ h k (p : LittlePoint),
    (tableColumn h k).getLsbD (encodePoint p).val=columnAnswer k (p h) := by decide

def tablePlane (s : Bool) (m : Mask) : BitVec 64 :=
  (if s then ~~~0 else 0) ^^^ (tableColumn 0 m.1 ^^^
    (tableColumn 1 m.2.1 ^^^ tableColumn 2 m.2.2))

theorem table_plane_read (s : Bool) (m : Mask) (p : LittlePoint) :
    (tablePlane s m).getLsbD (encodePoint p).val=packedValue s m p := by
  have initial : (if s then ~~~(0 : BitVec 64) else 0).getLsbD (encodePoint p).val=s := by
    have zero := (all_zero_iff (0 : BitVec 64)).mp rfl (encodePoint p)
    cases s <;> simp only [Bool.false_eq_true,if_false,if_true,BitVec.getLsbD_not,BitVec.getLsbD_zero,
      (encodePoint p).isLt,decide_true,Bool.true_and,zero,Bool.not_false]
  simp only [tablePlane,BitVec.getLsbD_xor,initial,table_column_spec]
  simp [packedValue,value,tableValue,entry,readMask,columnAnswer]

theorem table_plane_eq (s : Bool) (m : Mask) : tablePlane s m=planeWord s m := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  let j : Fin 64 := ⟨i,hi⟩
  change (tablePlane s m).getLsbD j.val=(wordOf (packedValue s m)).getLsbD j.val
  rw [wordOf_read]
  simpa [encode_decode] using table_plane_read s m (decodePoint j)

def leafTable : Fin 4 → BitVec 64 :=
  ![17213020425657778176,15928630504983682317,12734772374285299899,8207807743863]

set_option maxRecDepth 4000 in
theorem leaf_table_spec : ∀ b (p : LittlePoint),
    (leafTable b).getLsbD (encodePoint p).val=decide (∀ h,p h≠b) := by decide

#print axioms table_plane_eq
#print axioms leaf_table_spec
end PEqualNP.Outside.Astra178.Missing.MinorPlanes
