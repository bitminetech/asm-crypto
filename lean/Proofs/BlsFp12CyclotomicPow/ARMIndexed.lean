import Proofs.BlsFp12CyclotomicPow.ARMDispatch
import Proofs.BlsFp12CyclotomicPow.ARMSeedMemory
import Proofs.BlsFp12CyclotomicPow.ARMMultiply

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

namespace Crypto.BlsFp12CyclotomicPow.ARM64

open Crypto.ARM64.Imported
open Crypto.BlsFp12Conjugate (Word copyWords source_word)
open Crypto.Poly1305.ARM64 (addImm run_append)
open Crypto.HMACSHA256.ARM64 (decodedEvents writeWords_canRead writeWords_canWrite)
open Crypto.AES128CTR.ARM64 (decoded_register_frame)
open Arm64

def again : Instr := .bCond .NE (-16#64)

def moveEvents (pc sp src dst off : Word) (last : Bool) : List InstructionObservation :=
  [⟨pc, pc+4#64, sp, sp, [⟨false,src+off,8⟩]⟩,
   ⟨pc+4#64, pc+8#64, sp, sp, [⟨true,dst+off,8⟩]⟩,
   ⟨pc+8#64, pc+12#64, sp, sp, []⟩,
   ⟨pc+12#64, pc+16#64, sp, sp, []⟩,
   ⟨pc+16#64, if last then pc+20#64 else pc, sp, sp, []⟩]

theorem copy_flags : ∀ i : Fin 72,
    ConditionHolds .NE (Arm64.AddWithCarry64 (BitVec.ofNat 64 (8 * i.val) + 8#64) (~~~576#64) true).2 =
      decide (i.val + 1 ≠ 72) := by decide +kernel

theorem one_move (s : State) (i : Fin 72)
    (idx : s.readReg64 .x9 = BitVec.ofNat 64 (8 * i.val))
    (read : s.mem.canRead (s.readReg64 .x11 + s.readReg64 .x9) 8 = true)
    (write : s.mem.canWrite (s.readReg64 .x19 + s.readReg64 .x9) 8 = true) :
    let mid := runDecoded copyBody s
    let t := runDecoded [again] mid
    mid.status = s.status ∧ t.status = s.status ∧ mid.pc = s.pc+16#64 ∧
    t.pc = (if i.val+1 = 72 then s.pc+20#64 else s.pc) ∧
    t.mem = s.mem.write64 (s.readReg64 .x19 + s.readReg64 .x9)
      (s.mem.read64 (s.readReg64 .x11 + s.readReg64 .x9)) ∧
    t.readReg64 .x9 = BitVec.ofNat 64 (8 * (i.val+1)) ∧ t.sp = s.sp ∧
    decodedEvents copyBody s ++ [instructionObservation again mid] =
      moveEvents s.pc s.sp (s.readReg64 .x11) (s.readReg64 .x19) (s.readReg64 .x9) (i.val+1 == 72) := by
  simp (config := {decide := true}) [State.readReg64, RegFile.read] at read write idx
  rw [idx] at read write
  have flags := copy_flags i
  change ConditionHolds .NE (AddWithCarry64 (BitVec.ofNat 64 (8 * i.val) + 8#64) (18446744073709551039#64) true).2 = _ at flags
  simp (config := {decide := true}) [copyBody, again, runDecoded, decodedEvents, moveEvents,
    instructionObservation, dataAccesses, addImm, execInstWithSvc, execLdr, execStr, execAddSubImm,
    evalAddSub, evalAddrMode, extendVal, State.spAligned, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, State.readReg, State.readReg64, State.writeReg,
    State.writeReg64, State.advancePC, State.setPC, State.setMem, State.setPState,
    RegFile.read, RegFile.write, Memory.readSized, Memory.writeSized, idx, read, write,
    addWithCarry64_add, BitVec.add_assoc, flags, Nat.mul_succ, BitVec.ofNat_add]
  by_cases last : i.val = 71 <;> simp [last, BitVec.add_assoc]

def moveSeries (pc sp src dst : Word) : Nat → List InstructionObservation
  | 0 => []
  | i + 1 => moveSeries pc sp src dst i ++ moveEvents pc sp src dst (BitVec.ofNat 64 (8 * i)) (i+1 == 72)

structure Moved (s out : State) (n : Nat) : Prop where
  pc : out.pc = (if n = 72 then s.pc + 20#64 else s.pc)
  idx : out.readReg64 .x9 = BitVec.ofNat 64 (8 * n)
  src : out.readReg64 .x11 = s.readReg64 .x11
  dst : out.readReg64 .x19 = s.readReg64 .x19
  input : out.readReg64 .x20 = s.readReg64 .x20
  exp : out.readReg64 .x21 = s.readReg64 .x21
  count : out.readReg64 .x22 = s.readReg64 .x22
  mem : out.mem = copyWords s.mem (s.readReg64 .x19) (s.readReg64 .x11) n
  stack : out.sp = s.sp
  live : out.status = s.status
  platform : PlatformFrame s out

def moving (s : State) (n : Nat) :=
  moveSeries s.pc s.sp (s.readReg64 .x11) (s.readReg64 .x19) n

theorem move_prefix {base : Word} {c : Invocation base} {s : State}
    (ctx : Context c s) (live : s.status = .Running) (zero : s.readReg64 .x9 = 0#64)
    (offset : Nat) (pc : s.pc = base + BitVec.ofNat 64 offset)
    (small : offset+16 < 2^64)
    (body : Crypto.Poly1305.ARM64.checkStraightLine program offset copyBody = true)
    (jump : Crypto.Poly1305.ARM64.decodeAt program (offset+16) = some again)
    (dv : (BlsFp12Conjugate.copiedRegion (s.readReg64 .x19) 72).Valid)
    (sv : (BlsFp12Conjugate.copiedRegion (s.readReg64 .x11) 72).Valid)
    (dis : (BlsFp12Conjugate.copiedRegion (s.readReg64 .x19) 72).Disjoint
      (BlsFp12Conjugate.copiedRegion (s.readReg64 .x11) 72))
    (read : ∀ i : Fin 72, s.mem.canRead (s.readReg64 .x11 + BitVec.ofNat 64 (8 * i.val)) 8 = true)
    (write : ∀ i : Fin 72, s.mem.canWrite (s.readReg64 .x19 + BitVec.ofNat 64 (8 * i.val)) 8 = true)
    (n : Nat) (fits : n ≤ 72) :
    ∃ t, LinkedExecution base s (moving s n) t ∧ Moved s t n := by
  induction n with
  | zero =>
    exact ⟨s, .nil s live, ⟨rfl,zero,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,⟨rfl,rfl,rfl,rfl⟩⟩⟩
  | succ i ih =>
    obtain ⟨t, run, h⟩ := ih (by omega)
    have pre : t.pc = s.pc := by rw [h.pc, if_neg (by omega)]
    have r : t.mem.canRead (t.readReg64 .x11 + t.readReg64 .x9) 8 = true := by
      rw [h.mem, h.src, h.idx]
      exact writeWords_canRead _ _ _ _ _ _ (read ⟨i,fits⟩)
    have w : t.mem.canWrite (t.readReg64 .x19 + t.readReg64 .x9) 8 = true := by
      rw [h.mem, h.dst, h.idx, copyWords, writeWords_canWrite]
      exact write ⟨i,fits⟩
    let mid := runDecoded copyBody t
    let out := runDecoded [again] mid
    obtain ⟨ml, ol, mp, op, mem, idx, sp, events⟩ := one_move t ⟨i,fits⟩ h.idx r w
    have midLive := ml.trans (h.live.trans live)
    have front := fragment_exact (ctx.advance run) body (pre.trans pc) midLive
    have midPC : mid.pc = base + BitVec.ofNat 64 (offset+16) := by
      rw [mp, pre, pc, BitVec.add_assoc, BitVec.ofNat_add]
    have back := wrapper_step midPC small midLive ((ctx.advance (run.append front)).code .wrapper)
      jump (.localStep (by decide)) (ol.trans (h.live.trans live))
    have path := front.append back
    rw [events, pre, h.stack, h.src, h.dst, h.idx] at path
    let keep := fun n : Nat => n == 11 || n == 18 || n == 19 || n == 20 || n == 21 || n == 22
    have ok : (copyBody ++ [again]).all (Crypto.AES128CTR.ARM64.preservesRegisters keep) = true := by decide +kernel
    have reg := decoded_register_frame keep (copyBody ++ [again]) t ok
    have pla := platform_of_frame (s := t) keep rfl ok
    rw [run_append] at reg pla
    refine ⟨out, run.append path, ⟨?_, idx, (reg.regs 11#5 rfl).trans h.src, (reg.regs 19#5 rfl).trans h.dst,
      (reg.regs 20#5 rfl).trans h.input, (reg.regs 21#5 rfl).trans h.exp, (reg.regs 22#5 rfl).trans h.count,
      ?_, sp.trans h.stack, ol.trans h.live, h.platform.trans pla⟩⟩
    · rw [op, pre]
    · rw [mem,h.mem,h.dst,h.src,h.idx,source_word _ _ _ i i 72 dv sv (.inr dis) (le_refl _) fits]
      rfl

def pickReg (back : Bool) : Reg := if back then .sp else .x20

def setupEvents (pc sp : Word) : List InstructionObservation :=
  [⟨pc,pc+4#64,sp,sp,[]⟩, ⟨pc+4#64,pc+8#64,sp,sp,[]⟩]

theorem setup_move (s : State) (back : Bool) :
    let a := runDecoded (startCopy (pickReg back)) s
    a.pc = s.pc + 8#64 ∧ a.readReg64 .x9 = 0#64 ∧
    a.readReg64 .x11 = s.readReg64 (pickReg back) ∧
    a.sp = s.sp ∧ a.status = s.status ∧ a.mem = s.mem ∧
    decodedEvents (startCopy (pickReg back)) s = setupEvents s.pc s.sp := by
  cases back <;>
    simp (config := {decide := true}) [startCopy, pickReg, setupEvents, runDecoded, decodedEvents,
      instructionObservation, dataAccesses, addImm, execInstWithSvc, execMoveWide, execAddSubImm,
      evalAddSub, checkRegSPAligned, State.readReg, State.readReg64, State.writeReg,
      State.writeReg64, State.advancePC, RegFile.read, RegFile.write, addWithCarry64_add, BitVec.add_assoc]

end Crypto.BlsFp12CyclotomicPow.ARM64
