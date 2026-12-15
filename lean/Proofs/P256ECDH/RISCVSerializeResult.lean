import Proofs.P256ECDH.RISCVAffineRun
import Proofs.P256ECDH.RISCVCoordinateEncoding

namespace Crypto.P256.ECDH.RISCV64

open Crypto.P256.PublicKey (orderWords valid)

open Crypto.RISCV64 (CPU Addr)
open Crypto.X25519.Invert.RISCV64 (Op execute scalar)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.P256.PointLoad (read_limbs_on)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid regionSlices_disjoint)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell read8_write8 cells_write8_outside)
open EthLib.Base.ByteOrder (toBE)

set_option maxRecDepth 20000
set_option maxHeartbeats 1800000

def loadedX (s : CPU) := execute (loadCoordinate 224) s
def emittedX (s : CPU) := execute (storeCoordinate 0) (loadedX s)
def successStatus : List Op := [scalar (.addi 10 0 0) 2]
def serialized (s : CPU) := execute successStatus (emittedX s)

theorem serialize_native_shape (s : CPU) : execute successCode s = serialized s := by
  simp only [successCode,serialized,successStatus,emittedX,loadedX,execute,List.foldl_append]

private theorem limbs_are_safe : ∀ r, r ∈ ([17, 16, 15, 14] : List Crypto.RISCV64.Reg) → r ≠ 31#5 := by
  decide +kernel

private theorem x_area {base : Addr} {s t : CPU} {xy : Nat × Nat} (ready : AffineReady base s t xy) :
    writeArea (loadedX t) 0 [17, 16, 15, 14] = output s := by
  have ptr : (loadedX t).reg 18#5 = s.reg 12#5 := (coordinate_loaded t 224).output.trans ready.pointer
  unfold writeArea output
  rw [ptr, show (0 : Addr) = 0#64 from rfl,BitVec.add_zero]
  rfl

private theorem x_frame {base : Addr} {s t : CPU} {xy : Nat × Nat}
    [Prefix s] (c : Invocation base s) (ready : AffineReady base s t xy) (p : Addr)
    (away : ¬(output s).Contains p) :
    (emittedX t).mem.cells p = t.mem.cells p := by
  have area := x_area ready
  have valid : (writeArea (loadedX t) 0 [17,16,15,14]).Valid := area.symm ▸ c.outputWrite.valid
  have preserved := emitWords_outside (loadedX t) 0 [17, 16, 15, 14] valid limbs_are_safe p
    (fun hit => away (area ▸ hit))
  rw [← coordinate_as_words] at preserved
  have noWrite : (loadedX t).mem = t.mem := (coordinate_loaded t 224).memory
  exact preserved.trans (congrArg (fun m => m.cells p) noWrite)

structure Serialized (base : Addr) (s t : CPU) (xy : Nat × Nat) : Prop where
  pc : t.pc = base + 734#64
  stack : t.reg 2#5 = s.reg 2#5 - 400#64
  status : t.reg 10#5 = 0#64
  bytes : ∀ i : Fin 32, t.mem.read8 (s.reg 12#5 + BitVec.ofNat 64 i.val) = ((toBE 32 xy.1).get i).toBitVec

private theorem status_done (s : CPU) :
    execute successStatus s = (s.put 10#5 0#64).advance 2 := by
  have zero := Crypto.RISCV64.reg_zero s
  simp [successStatus, execute, scalar, Crypto.Poly1305.RISCV64.scalar, Op.step,
    Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, zero, CPU.advance, CPU.put, CPU.reg]

theorem serialized_outside {base : Addr} {s t : CPU} {xy : Nat × Nat}
    [Prefix s] (c : Invocation base s) (ready : AffineReady base s t xy) (p : Addr) (apart : ¬(output s).Contains p) :
    (serialized t).mem.cells p = t.mem.cells p := by
  have status : serialized t = ((emittedX t).put 10#5 0#64).advance 2 := status_done (emittedX t)
  rw [status]
  change (emittedX t).mem.cells p = t.mem.cells p
  exact x_frame c ready p apart

theorem serialize_result {base : Addr} {s t : CPU} {xy : Nat × Nat}
    [Prefix s] (c : Invocation base s) (ready : AffineReady base s t xy) : Serialized base s (serialized t) xy := by
  have st : serialized t = ((emittedX t).put 10#5 0#64).advance 2 := status_done (emittedX t)
  have xLoad := coordinate_loaded t 224
  have xSpan : (emittedX t).pc = (loadedX t).pc + 256#64 := by
    unfold emittedX
    rw [coordinate_as_words]
    exact emit_pc (loadedX t) [17,16,15,14] 0 limbs_are_safe
  have noWrite : (serialized t).mem = (emittedX t).mem := by rw [st]; rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [st]
    change (emittedX t).pc + 2#64 = _
    rw [xSpan,show (loadedX t).pc = t.pc + 8#64 from xLoad.pc,ready.pc]
    simp only [BitVec.add_assoc]
    apply congrArg (base + ·)
    decide +kernel
  · have spX : (emittedX t).reg 2#5 = (loadedX t).reg 2#5 := by
      unfold emittedX
      rw [coordinate_as_words, emit_keeps_register _ _ _ _ (by decide : (2#5 : Crypto.RISCV64.Reg) ≠ 31#5)]
    rw [st,Crypto.RISCV64.reg_advance,Crypto.RISCV64.reg_put]
    exact spX.trans (xLoad.stack.trans ready.sp)
  · rw [st, Crypto.RISCV64.reg_advance, Crypto.RISCV64.reg_put]
    rfl
  · intro i
    rw [noWrite]
    have valid : (writeArea (loadedX t) 0 [17,16,15,14]).Valid := (x_area ready).symm ▸ c.outputWrite.valid
    have bytes := store_coordinate_byte (loadedX t) 0 valid i
    have pointer : (loadedX t).reg 18#5 = s.reg 12#5 := xLoad.output.trans ready.pointer
    have value : (scalarWords (loadedX t)).value = xy.1 :=
      (congrArg ModAdd.Words.value xLoad.value).trans ready.x
    rw [pointer,show (0 : Addr) = 0#64 from rfl,BitVec.add_zero,value] at bytes
    exact bytes

end Crypto.P256.ECDH.RISCV64
