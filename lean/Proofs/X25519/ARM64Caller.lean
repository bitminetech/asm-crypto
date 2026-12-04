import Proofs.X25519.ARM64Geometry
import Proofs.X25519.ARM64EntryReplay
import Proofs.X25519.ARM64Readable

namespace Crypto.X25519.Ladder.ARM64

open Crypto.ARM64.Imported
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid stackRegion_aligned regionSlice_inside)
open Crypto.HMACSHA256.ARM64 (frameMem writeWords_canRead writeWords_canWrite)
open Crypto.X25519.Add (Words)
open Crypto.X25519.Add.ARM64 (readWords storeWords)
open Crypto.X25519.Invert.ARM64 (storeWords_eq)

def inputScalar (s : Arm64.State) : Region := ⟨s.readReg64 .x0, 32⟩
def inputCoordinate (s : Arm64.State) : Region := ⟨s.readReg64 .x1, 32⟩
def outputRegion (s : Arm64.State) : Region := ⟨s.readReg64 .x2, 32⟩

structure Caller (base : BitVec 64) where
  cpu : Arm64.State
  pc : cpu.pc = base
  live : cpu.status = .Running
  allocated : 832 ≤ cpu.sp.toNat
  stackAlignment : cpu.sp.toNat % 16 = 0
  returnAlignment : (cpu.readReg64 .lr).toNat % 4 = 0
  scalarExtent : (inputScalar cpu).Valid
  coordinateExtent : (inputCoordinate cpu).Valid
  outputExtent : (outputRegion cpu).Valid
  stackScalar : (stackAllocation cpu).Disjoint (inputScalar cpu)
  stackCoordinate : (stackAllocation cpu).Disjoint (inputCoordinate cpu)
  stackOutput : (stackAllocation cpu).Disjoint (outputRegion cpu)
  outputScalar : (outputRegion cpu).Disjoint (inputScalar cpu)
  outputCoordinate : (outputRegion cpu).Disjoint (inputCoordinate cpu)
  readStack : ∀ p, (stackAllocation cpu).Contains p → cpu.mem.canRead p 1 = true
  writeStack : ∀ p, (stackAllocation cpu).Contains p → cpu.mem.canWrite p 1 = true
  readScalar : ∀ p, (inputScalar cpu).Contains p → cpu.mem.canRead p 1 = true
  readCoordinate : ∀ p, (inputCoordinate cpu).Contains p → cpu.mem.canRead p 1 = true
  writeOutput : ∀ p, (outputRegion cpu).Contains p → cpu.mem.canWrite p 1 = true
  top : (image base).CodeLoaded cpu.mem
  bodies : ∀ job : Work, (WorkImage job
    (base + BitVec.ofNat 64 (routineOffset (CallPlan.work job).routine))).CodeLoaded cpu.mem
  swaps : swapCodeLoaded base cpu
  inverse : InverseInputs base cpu

def Caller.scalar {base : BitVec 64} (c : Caller base) := (readWords c.cpu.mem (inputScalar c.cpu).base).bytes

def Caller.coordinate {base : BitVec 64} (c : Caller base) := (readWords c.cpu.mem (inputCoordinate c.cpu).base).bytes

theorem Caller.stack_valid {base : BitVec 64} (c : Caller base) : (stackAllocation c.cpu).Valid :=
  stackRegion_valid _ _ c.allocated

theorem Caller.stack_read {base : BitVec 64} (c : Caller base) (i n : Nat) (fit : i + n ≤ 832) :
    c.cpu.mem.canRead ((stackAllocation c.cpu).base + BitVec.ofNat 64 i) n = true :=
  caller_region_read _ _ c.stack_valid c.readStack i n fit

theorem Caller.stack_write {base : BitVec 64} (c : Caller base) (i n : Nat) (fit : i + n ≤ 832) :
    c.cpu.mem.canWrite ((stackAllocation c.cpu).base + BitVec.ofNat 64 i) n = true :=
  caller_region_write _ _ c.stack_valid c.writeStack i n fit

theorem Caller.start {base : BitVec 64} (c : Caller base) : PrologueEffect c.cpu := by
  have aligned : c.cpu.spAligned = true := by
    simp only [Arm64.State.spAligned, beq_iff_eq]
    exact Crypto.HMACSHA256.ARM64.stack_mask _ c.stackAlignment
  have saveAligned : (c.cpu.sp - 96#64) &&& 15#64 = 0#64 :=
    Crypto.HMACSHA256.ARM64.stack_mask _ (stackRegion_aligned c.cpu.sp 96 c.stackAlignment (by decide)
      (by have := c.allocated; omega))
  apply prologue_effect c.cpu aligned saveAligned
  intro i
  have onStack := c.stack_write (736 + 8 * i.val) 8 (by have := i.isLt; omega)
  have address := saved_base c.cpu
  change (stackAllocation c.cpu).base + BitVec.ofNat 64 736 = c.cpu.sp - 96#64 at address
  rw [BitVec.ofNat_add, ← BitVec.add_assoc, address] at onStack
  exact onStack

private theorem frame_read {s : Arm64.State} (save : PrologueEffect s) (p : BitVec 64) (n : Nat)
    (read : s.mem.canRead p n = true) : (prologue s).mem.canRead p n = true := by
  rw [save.memory, frameMem]
  exact writeWords_canRead _ _ _ _ _ _ read

private theorem frame_write {s : Arm64.State} (save : PrologueEffect s) (p : BitVec 64) (n : Nat) :
    (prologue s).mem.canWrite p n = s.mem.canWrite p n := by
  rw [save.memory, frameMem, writeWords_canWrite]

private theorem copy_read (m : Arm64.Memory) (dest : BitVec 64) (words : Words)
    (p : BitVec 64) (n : Nat) (read : m.canRead p n = true) :
    (storeWords m dest words).canRead p n = true := by
  rw [storeWords_eq]
  exact writeWords_canRead _ _ _ _ _ _ read

private theorem copy_write (m : Arm64.Memory) (dest : BitVec 64) (words : Words) (p : BitVec 64) (n : Nat) :
    (storeWords m dest words).canWrite p n = m.canWrite p n := by
  rw [storeWords_eq, writeWords_canWrite]

theorem Caller.entry_grants {base : BitVec 64} (c : Caller base) : EntryGrants (prologue c.cpu) := by
  let body := prologue c.cpu
  have save := c.start
  have onStack (off : Nat) (fits : off + 32 ≤ 512) : blockWrite body.mem (body.sp + BitVec.ofNat 64 off) := by
    intro i
    have room : 224 + off + i.val * 8 + 8 ≤ 832 := by have := i.isLt; omega
    have write := c.stack_write (224 + off + i.val * 8) 8 room
    have pos := variable_base c.cpu
    change (stackAllocation c.cpu).base + BitVec.ofNat 64 224 = c.cpu.sp - 608#64 at pos
    rw [BitVec.ofNat_add, BitVec.ofNat_add, ← BitVec.add_assoc, ← BitVec.add_assoc, pos] at write
    rw [frame_write save, show body.sp = c.cpu.sp - 608#64 from save.stack]
    exact write
  have aligned : body.spAligned = true := by
    simp only [Arm64.State.spAligned, beq_iff_eq]
    rw [show body.sp = _ from save.stack]
    exact Crypto.HMACSHA256.ARM64.stack_mask _ (stackRegion_aligned c.cpu.sp 608 c.stackAlignment (by decide)
      (by have := c.allocated; omega))
  have scalar : blockRead body.mem (body.readReg64 .x0) := by
    intro i
    rw [show body.readReg64 .x0 = _ from save.scalar]
    apply frame_read save
    exact caller_region_read _ _ c.scalarExtent c.readScalar (i.val * 8) 8 (by change i.val * 8 + 8 ≤ 32; have := i.isLt; omega)
  have scalarWrite : blockWrite body.mem body.sp := by
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using onStack 0 (by decide)
  have ss := scalar_copy body aligned scalar scalarWrite
  have mem : (scalarEntry body).mem = _ := ss.1
  have sp : (scalarEntry body).sp = body.sp := ss.2.1
  have atU : (scalarEntry body).readReg64 .x1 = c.cpu.readReg64 .x1 := ss.2.2.2.1.trans save.coordinate
  have coord : blockRead (scalarEntry body).mem ((scalarEntry body).readReg64 .x1) := by
    intro i
    rw [atU, mem]
    apply copy_read
    apply frame_read save
    exact caller_region_read _ _ c.coordinateExtent c.readCoordinate (i.val * 8) 8 (by change i.val * 8 + 8 ≤ 32; have := i.isLt; omega)
  have afterScalar (off : Nat) (fits : off + 32 ≤ 512) :
      blockWrite (scalarEntry body).mem ((scalarEntry body).sp + BitVec.ofNat 64 off) := by
    intro i
    rw [mem, sp, copy_write]
    exact onStack off fits i
  have scalarAligned : (scalarEntry body).spAligned = true := by
    unfold Arm64.State.spAligned
    rw [sp]
    exact aligned
  have cc := coordinate_copy (scalarEntry body) scalarAligned coord
    (afterScalar 32 (by decide)) (afterScalar 128 (by decide))
  have memU : (coordinateEntry body).mem = _ := cc.1
  have spU : (coordinateEntry body).sp = (scalarEntry body).sp := cc.2.1
  have afterU (off : Nat) (fits : off + 32 ≤ 512) :
      blockWrite (coordinateEntry body).mem ((coordinateEntry body).sp + BitVec.ofNat 64 off) := by
    intro i
    rw [memU, spU, copy_write, copy_write]
    exact afterScalar off fits i
  exact ⟨aligned, scalar, scalarWrite, coord, afterScalar 32 (by decide), afterScalar 128 (by decide),
    afterU 160 (by decide), afterU 64 (by decide), afterU 96 (by decide)⟩

end Crypto.X25519.Ladder.ARM64
