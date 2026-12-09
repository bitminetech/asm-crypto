import Proofs.P256PublicKey.RISCVAffineRun
import Proofs.P256PublicKey.RISCVCoordinateEncoding

namespace Crypto.P256.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.X25519.Invert.RISCV64 (Op execute scalar)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.P256.PointLoad (read_limbs_on)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid regionSlices_disjoint)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell read8_write8 cells_write8_outside)
open EthLib.Base.ByteOrder (toBE)

set_option maxRecDepth 20000
set_option maxHeartbeats 1800000

def tagged (s : CPU) := execute outputTag s
def loadedX (s : CPU) := execute (loadCoordinate 224) (tagged s)
def emittedX (s : CPU) := execute (storeCoordinate 1) (loadedX s)
def loadedY (s : CPU) := execute (loadCoordinate 256) (emittedX s)
def emittedY (s : CPU) := execute (storeCoordinate 33) (loadedY s)
def successStatus : List Op := [scalar (.addi 10 0 0) 2]
def serialized (s : CPU) := execute successStatus (emittedY s)

theorem serialize_native_shape (s : CPU) : execute successCode s = serialized s := by
  simp only [successCode, serialized, successStatus, emittedY, loadedY, emittedX, loadedX, tagged, execute, List.foldl_append]

private theorem limbs_are_safe : ∀ r, r ∈ ([17, 16, 15, 14] : List Crypto.RISCV64.Reg) → r ≠ 31#5 := by
  decide +kernel

private theorem tag_pointer (s : CPU) : (tagged s).reg 18#5 = s.reg 18#5 := (output_tagged s).output
private theorem x_pointer (s : CPU) : (loadedX s).reg 18#5 = s.reg 18#5 :=
  (coordinate_loaded (tagged s) 224).output.trans (tag_pointer s)
private theorem x_emitted_pointer (s : CPU) : (emittedX s).reg 18#5 = s.reg 18#5 := by
  unfold emittedX
  rw [coordinate_as_words, emit_keeps_register _ _ _ _ (by decide : (18#5 : Crypto.RISCV64.Reg) ≠ 31#5)]
  exact x_pointer s
private theorem y_pointer (s : CPU) : (loadedY s).reg 18#5 = s.reg 18#5 :=
  (coordinate_loaded (emittedX s) 256).output.trans (x_emitted_pointer s)

private theorem x_area {base : Addr} {s t : CPU} {xy : Nat × Nat} (ready : AffineReady base s t xy) :
    writeArea (loadedX t) 1 [17, 16, 15, 14] = regionSlice (output s) 1 32 := by
  unfold writeArea regionSlice output
  rw [x_pointer, ready.pointer]
  rfl

private theorem y_area {base : Addr} {s t : CPU} {xy : Nat × Nat} (ready : AffineReady base s t xy) :
    writeArea (loadedY t) 33 [17, 16, 15, 14] = regionSlice (output s) 33 32 := by
  unfold writeArea regionSlice output
  rw [y_pointer, ready.pointer]
  rfl

private theorem tag_outside {base : Addr} {s t : CPU} {xy : Nat × Nat}
    (c : Invocation base s) (ready : AffineReady base s t xy) (p : Addr)
    (away : ¬(output s).Contains p) : (tagged t).mem.cells p = t.mem.cells p := by
  have mem : (tagged t).mem = t.mem.write8 (t.reg 18#5) 4#8 := (output_tagged t).memory
  have has := caller_region_contains_offset (output s) c.outputWrite.valid 0 (by change 0 < 65; decide)
  change (output s).Contains (s.reg 11#5 + 0#64) at has
  rw [BitVec.add_zero] at has
  rw [mem, ready.pointer]
  exact cells_write8_outside _ _ _ _ (fun eq => away (eq.symm ▸ has))

private theorem x_frame {base : Addr} {s t : CPU} {xy : Nat × Nat}
    (c : Invocation base s) (ready : AffineReady base s t xy) (p : Addr)
    (away : ¬(regionSlice (output s) 1 32).Contains p) :
    (emittedX t).mem.cells p = (tagged t).mem.cells p := by
  have within : 1 + 32 ≤ (output s).bytes := by change 33 ≤ 65; decide
  have area := x_area ready
  have valid : (writeArea (loadedX t) 1 [17, 16, 15, 14]).Valid := by
    rw [area]
    exact regionSlice_valid _ _ _ c.outputWrite.valid within
  have preserved := emitWords_outside (loadedX t) 1 [17, 16, 15, 14] valid limbs_are_safe p
    (fun hit => away (area ▸ hit))
  rw [← coordinate_as_words] at preserved
  have noWrite : (loadedX t).mem = (tagged t).mem := (coordinate_loaded (tagged t) 224).memory
  exact preserved.trans (congrArg (fun m => m.cells p) noWrite)

private theorem y_frame {base : Addr} {s t : CPU} {xy : Nat × Nat}
    (c : Invocation base s) (ready : AffineReady base s t xy) (p : Addr)
    (away : ¬(regionSlice (output s) 33 32).Contains p) :
    (emittedY t).mem.cells p = (emittedX t).mem.cells p := by
  have within : 33 + 32 ≤ (output s).bytes := by change 65 ≤ 65; decide
  have area := y_area ready
  have valid : (writeArea (loadedY t) 33 [17, 16, 15, 14]).Valid := by
    rw [area]
    exact regionSlice_valid _ _ _ c.outputWrite.valid within
  have preserved := emitWords_outside (loadedY t) 33 [17, 16, 15, 14] valid limbs_are_safe p
    (fun hit => away (area ▸ hit))
  rw [← coordinate_as_words] at preserved
  have noWrite : (loadedY t).mem = (emittedX t).mem := (coordinate_loaded (emittedX t) 256).memory
  exact preserved.trans (congrArg (fun m => m.cells p) noWrite)

private theorem x_value {base : Addr} {s t : CPU} {xy : Nat × Nat}
    (c : Invocation base s) (ready : AffineReady base s t xy) : (scalarWords (loadedX t)).value = xy.1 := by
  have old (p : Addr) (inside : (frame s).Contains p) : (tagged t).mem.cells p = t.mem.cells p :=
    tag_outside c ready p (fun hit => c.frameOutput p ⟨inside, hit⟩)
  have same := read_limbs_on c.memoryRead.valid old 1216 (by change 1248 ≤ 1392; decide)
  have sp : (tagged t).reg 2#5 = t.reg 2#5 := (output_tagged t).stack
  have addr : t.reg 2#5 + 224#64 = (frame s).base + 1216#64 := (local_base ready.sp 224).symm
  have limbs : scalarWords (loadedX t) = readLimbs (tagged t).mem ((tagged t).reg 2#5 + 224#64) :=
    (coordinate_loaded (tagged t) 224).value
  have x : (readLimbs t.mem (t.reg 2#5 + 224#64)).value = xy.1 := ready.x
  change readLimbs (tagged t).mem ((frame s).base + 1216#64) = readLimbs t.mem ((frame s).base + 1216#64) at same
  rw [limbs, sp, addr, same, ← addr]
  exact x

private theorem y_value {base : Addr} {s t : CPU} {xy : Nat × Nat}
    (c : Invocation base s) (ready : AffineReady base s t xy) : (scalarWords (loadedY t)).value = xy.2 := by
  have within : 1 + 32 ≤ (output s).bytes := by change 33 ≤ 65; decide
  have old (p : Addr) (inside : (frame s).Contains p) : (emittedX t).mem.cells p = t.mem.cells p := by
    have away : ¬(output s).Contains p := fun hit => c.frameOutput p ⟨inside, hit⟩
    exact (x_frame c ready p (fun hit => away
      (regionSlice_inside _ _ _ c.outputWrite.valid within p hit))).trans (tag_outside c ready p away)
  have same := read_limbs_on c.memoryRead.valid old 1248 (by change 1280 ≤ 1392; decide)
  have copiedStack : (loadedX t).reg 2#5 = t.reg 2#5 :=
    (coordinate_loaded (tagged t) 224).stack.trans (output_tagged t).stack
  have xStack : (emittedX t).reg 2#5 = t.reg 2#5 := by
    unfold emittedX
    rw [coordinate_as_words, emit_keeps_register _ _ _ _ (by decide : (2#5 : Crypto.RISCV64.Reg) ≠ 31#5)]
    exact copiedStack
  have addr : t.reg 2#5 + 256#64 = (frame s).base + 1248#64 := (local_base ready.sp 256).symm
  have limbs : scalarWords (loadedY t) = readLimbs (emittedX t).mem ((emittedX t).reg 2#5 + 256#64) :=
    (coordinate_loaded (emittedX t) 256).value
  change readLimbs (emittedX t).mem ((frame s).base + 1248#64) = readLimbs t.mem ((frame s).base + 1248#64) at same
  rw [limbs, xStack, addr, same, ← addr]
  exact ready.y

structure Serialized (base : Addr) (s t : CPU) (xy : Nat × Nat) : Prop where
  pc : t.pc = base + 1078#64
  stack : t.reg 2#5 = s.reg 2#5 - 400#64
  status : t.reg 10#5 = 0#64
  bytes : ∀ i : Fin 65, t.mem.read8 (s.reg 11#5 + BitVec.ofNat 64 i.val) = ((encode xy).get i).toBitVec

private theorem status_done (s : CPU) :
    execute successStatus s = (s.put 10#5 0#64).advance 2 := by
  have zero := Crypto.RISCV64.reg_zero s
  simp [successStatus, execute, scalar, Crypto.Poly1305.RISCV64.scalar, Op.step,
    Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, zero, CPU.advance, CPU.put, CPU.reg]

theorem serialized_outside {base : Addr} {s t : CPU} {xy : Nat × Nat}
    (c : Invocation base s) (ready : AffineReady base s t xy) (p : Addr) (apart : ¬(output s).Contains p) :
    (serialized t).mem.cells p = t.mem.cells p := by
  have status : serialized t = ((emittedY t).put 10#5 0#64).advance 2 := status_done (emittedY t)
  rw [status]
  change (emittedY t).mem.cells p = t.mem.cells p
  exact (y_frame c ready p (fun hit => apart (regionSlice_inside _ _ _ c.outputWrite.valid
    (by change 65 ≤ 65; decide) p hit))).trans ((x_frame c ready p
      (fun hit => apart (regionSlice_inside _ _ _ c.outputWrite.valid (by change 33 ≤ 65; decide) p hit))).trans
      (tag_outside c ready p apart))

theorem serialize_result {base : Addr} {s t : CPU} {xy : Nat × Nat}
    (c : Invocation base s) (ready : AffineReady base s t xy) : Serialized base s (serialized t) xy := by
  have st : serialized t = ((emittedY t).put 10#5 0#64).advance 2 := status_done (emittedY t)
  have tag := output_tagged t
  have xLoad := coordinate_loaded (tagged t) 224
  have yLoad := coordinate_loaded (emittedX t) 256
  have xSpan : (emittedX t).pc = (loadedX t).pc + 256#64 := by
    unfold emittedX
    rw [coordinate_as_words]
    exact emit_pc (loadedX t) [17,16,15,14] 1 limbs_are_safe
  have ySpan : (emittedY t).pc = (loadedY t).pc + 256#64 := by
    unfold emittedY
    rw [coordinate_as_words]
    exact emit_pc (loadedY t) [17,16,15,14] 33 limbs_are_safe
  have noWrite : (serialized t).mem = (emittedY t).mem := by rw [st]; rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [st]
    change (emittedY t).pc + 2#64 = _
    rw [ySpan, show (loadedY t).pc = (emittedX t).pc + 8#64 from yLoad.pc, xSpan,
      show (loadedX t).pc = (tagged t).pc + 8#64 from xLoad.pc,
      show (tagged t).pc = t.pc + 6#64 from tag.pc, ready.pc]
    simp only [BitVec.add_assoc]
    apply congrArg (base + ·)
    decide +kernel
  · have spX : (emittedX t).reg 2#5 = (loadedX t).reg 2#5 := by
      unfold emittedX
      rw [coordinate_as_words, emit_keeps_register _ _ _ _ (by decide : (2#5 : Crypto.RISCV64.Reg) ≠ 31#5)]
    have spY : (emittedY t).reg 2#5 = (loadedY t).reg 2#5 := by
      unfold emittedY
      rw [coordinate_as_words, emit_keeps_register _ _ _ _ (by decide : (2#5 : Crypto.RISCV64.Reg) ≠ 31#5)]
    rw [st, Crypto.RISCV64.reg_advance, Crypto.RISCV64.reg_put]
    exact spY.trans (yLoad.stack.trans (spX.trans (xLoad.stack.trans (tag.stack.trans ready.sp))))
  · rw [st, Crypto.RISCV64.reg_advance, Crypto.RISCV64.reg_put]
    rfl
  · intro i
    rw [noWrite]
    have xArea := x_area ready
    have yArea := y_area ready
    have xFit : 1 + 32 ≤ (output s).bytes := by change 33 ≤ 65; decide
    have yFit : 33 + 32 ≤ (output s).bytes := by change 65 ≤ 65; decide
    have tagFit : 0 + 1 ≤ (output s).bytes := by change 1 ≤ 65; decide
    have vx := regionSlice_valid _ _ _ c.outputWrite.valid xFit
    have vy := regionSlice_valid _ _ _ c.outputWrite.valid yFit
    have atX : (writeArea (loadedX t) 1 [17, 16, 15, 14]).Valid := xArea.symm ▸ vx
    have atY : (writeArea (loadedY t) 33 [17, 16, 15, 14]).Valid := yArea.symm ▸ vy
    have placeX : (loadedX t).reg 18#5 = s.reg 11#5 := (x_pointer t).trans ready.pointer
    have placeY : (loadedY t).reg 18#5 = s.reg 11#5 := (y_pointer t).trans ready.pointer
    have length := i.isLt
    by_cases first : i.val = 0
    · have onset : (regionSlice (output s) 0 1).Contains (s.reg 11#5) := by
        have inside := caller_region_contains_offset (regionSlice (output s) 0 1)
          (regionSlice_valid _ _ _ c.outputWrite.valid tagFit) 0 (by change 0 < 1; decide)
        change (regionSlice (output s) 0 1).Contains (s.reg 11#5 + 0#64 + 0#64) at inside
        simpa only [BitVec.add_zero] using inside
      have offX := regionSlices_disjoint (output s) 0 1 1 32 c.outputWrite.valid (by decide) xFit
      have offY := regionSlices_disjoint (output s) 0 1 33 32 c.outputWrite.valid (by decide) yFit
      have stable : (emittedY t).mem.cells (s.reg 11#5) = (tagged t).mem.cells (s.reg 11#5) :=
        (y_frame c ready _ (fun hit => offY _ ⟨onset, hit⟩)).trans (x_frame c ready _ (fun hit => offX _ ⟨onset, hit⟩))
      have beginByte : (tagged t).mem.read8 (s.reg 11#5) = 4#8 := by
        rw [show (tagged t).mem = t.mem.write8 (t.reg 18#5) 4#8 from tag.memory, ready.pointer, read8_write8, if_pos rfl]
      change (emittedY t).mem.read8 (s.reg 11#5 + BitVec.ofNat 64 i.val) = (encode xy)[i.val].toBitVec
      unfold encode
      rw [Vector.getElem_append_left (by omega : i.val < 33), Vector.getElem_append_left (by omega : i.val < 1)]
      simp only [first]
      change (emittedY t).mem.read8 (s.reg 11#5 + 0#64) = 4#8
      rw [BitVec.add_zero]
      exact (read8_of_cell _ stable).trans beginByte
    · by_cases isX : i.val < 33
      · let j : Fin 32 := ⟨i.val - 1, by omega⟩
        have jEq : 1 + j.val = i.val := by dsimp [j]; omega
        have xByte := store_coordinate_byte (loadedX t) 1 atX j
        rw [placeX, x_value c ready] at xByte
        have addr : s.reg 11#5 + 1#64 + BitVec.ofNat 64 j.val =
            s.reg 11#5 + BitVec.ofNat 64 i.val := by rw [BitVec.add_assoc, ← jEq, BitVec.ofNat_add]
        change (emittedX t).mem.read8 (s.reg 11#5 + 1#64 + BitVec.ofNat 64 j.val) = _ at xByte
        rw [addr] at xByte
        have xInside := caller_region_contains_offset (regionSlice (output s) 1 32) vx j.val j.isLt
        change (regionSlice (output s) 1 32).Contains (s.reg 11#5 + 1#64 + BitVec.ofNat 64 j.val) at xInside
        rw [addr] at xInside
        have away : ¬(regionSlice (output s) 33 32).Contains (s.reg 11#5 + BitVec.ofNat 64 i.val) :=
          fun hit => regionSlices_disjoint (output s) 1 32 33 32 c.outputWrite.valid (by decide) yFit _ ⟨xInside, hit⟩
        have preserved := read8_of_cell _ (y_frame c ready _ away)
        change (emittedY t).mem.read8 _ = (encode xy)[i.val].toBitVec
        unfold encode
        rw [Vector.getElem_append_left isX, Vector.getElem_append_right isX (by omega : 1 ≤ i.val)]
        exact preserved.trans xByte
      · let j : Fin 32 := ⟨i.val - 33, by omega⟩
        have jEq : 33 + j.val = i.val := by dsimp [j]; omega
        have yByte := store_coordinate_byte (loadedY t) 33 atY j
        rw [placeY, y_value c ready] at yByte
        have addr : s.reg 11#5 + 33#64 + BitVec.ofNat 64 j.val =
            s.reg 11#5 + BitVec.ofNat 64 i.val := by rw [BitVec.add_assoc, ← jEq, BitVec.ofNat_add]
        change (emittedY t).mem.read8 (s.reg 11#5 + 33#64 + BitVec.ofNat 64 j.val) = _ at yByte
        rw [addr] at yByte
        change (emittedY t).mem.read8 _ = (encode xy)[i.val].toBitVec
        unfold encode
        rw [Vector.getElem_append_right length (by omega : 33 ≤ i.val)]
        exact yByte

end Crypto.P256.PublicKey.RISCV64
