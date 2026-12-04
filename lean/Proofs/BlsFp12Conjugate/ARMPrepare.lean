import Proofs.BlsFp12Conjugate.ARMCopy
import Proofs.BlsFp12Conjugate.Halves
import Proofs.Poly1305.ARM64Linked

namespace Crypto.BlsFp12Conjugate.ARM64

open Crypto.ARM64.Imported (runDecoded addWithCarry64_add)
open Crypto.Poly1305.ARM64 (addImm run_append routineImage checkStraightLine call_state)
open Crypto.HMACSHA256.ARM64 (frameMem enter_code enteredState restoreCode writeWords_canRead writeWords_canWrite)

def sourceAddr (s : Arm64.State) := s.readReg64 .x1
def targetAddr (s : Arm64.State) := s.readReg64 .x0
def stackBase (s : Arm64.State) := s.sp - 96#64
def beforeCall : List Arm64.Instr := prepare ++ copy ++ highArgs

structure Entered (s out : Arm64.State) : Prop where
  source : pairSource out = sourceAddr s
  target : pairTarget out = targetAddr s
  memory : out.mem = frameMem s 96#64
  cursor : out.pc = s.pc + 44#64
  live : out.status = s.status
  stack : out.sp = stackBase s
  dstSaved : out.readReg64 .x19 = targetAddr s
  srcSaved : out.readReg64 .x20 = sourceAddr s

set_option maxRecDepth 10000 in
theorem enter_effect (s : Arm64.State) (aligned : s.spAligned = true)
    (frameAligned : stackBase s &&& 15#64 = 0#64)
    (writable : ∀ i : Fin 12, s.mem.canWrite (stackBase s + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    Entered s (runDecoded prepare s) := by
  rw [prepare, run_append, enter_code _ _ aligned frameAligned writable]
  constructor <;>
    simp (config := {decide := true}) [pairSource, pairTarget, sourceAddr, targetAddr, stackBase,
      enteredState, runDecoded, move, addImm, Arm64.execInstWithSvc, Arm64.execLogicalShift,
      Arm64.evalLogical, Arm64.shiftVal, Arm64.shift64, Arm64.execAddSubImm, Arm64.evalAddSub,
      Arm64.State.readReg, Arm64.State.readReg64, Arm64.State.writeReg, Arm64.State.writeReg64,
      Arm64.State.setMem, Arm64.State.setPC, Arm64.State.advancePC, Arm64.RegFile.read,
      Arm64.RegFile.write, addWithCarry64_add, BitVec.add_assoc]

private theorem high_args (s : Arm64.State) :
    let out := runDecoded highArgs s
    targetAddr out = highAddress (s.readReg64 .x19) ∧ sourceAddr out = highAddress (s.readReg64 .x20) ∧
    out.mem = s.mem ∧ out.pc = s.pc + 8#64 ∧ out.status = s.status ∧ out.sp = s.sp := by
  simp (config := {decide := true}) [highArgs, sourceAddr, targetAddr, highAddress, runDecoded, addImm,
    Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub, Arm64.State.readReg,
    Arm64.State.readReg64, Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.advancePC,
    Arm64.RegFile.read, Arm64.RegFile.write, addWithCarry64_add, BitVec.add_assoc]

structure Prepared (s out : Arm64.State) : Prop where
  source : sourceAddr out = highAddress (sourceAddr s)
  target : targetAddr out = highAddress (targetAddr s)
  memory : out.mem = copyWords (frameMem s 96#64) (targetAddr s) (sourceAddr s) 36
  cursor : out.pc = s.pc + 196#64
  live : out.status = s.status
  stack : out.sp = stackBase s

section
attribute [local irreducible] runDecoded

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
theorem prepare_effect (s : Arm64.State) (aligned : s.spAligned = true)
    (frameAligned : stackBase s &&& 15#64 = 0#64)
    (writable : ∀ i : Fin 12, s.mem.canWrite (stackBase s + BitVec.ofNat 64 (8 * i.val)) 8 = true)
    (d : (whole (targetAddr s)).Valid) (r : (whole (sourceAddr s)).Valid)
    (shares : targetAddr s = sourceAddr s ∨ (whole (targetAddr s)).Disjoint (whole (sourceAddr s)))
    (readLow : ∀ i : Fin 36, s.mem.canRead (sourceAddr s + BitVec.ofNat 64 (8 * i.val)) 8 = true)
    (writeLow : ∀ i : Fin 36, s.mem.canWrite (targetAddr s + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    Prepared s (runDecoded beforeCall s) := by
  let start := runDecoded prepare s
  let copied := runDecoded copy start
  have entered : Entered s start := enter_effect s aligned frameAligned writable
  have ready : Copied start copied 18 := copy_prefix start
    (by rw [entered.target]; exact low_valid d)
    (by rw [entered.source]; exact low_valid r)
    (by
      rw [entered.target, entered.source]
      rcases shares with same | separate
      · exact Or.inl same
      · exact Or.inr fun p both => separate p ⟨held_low both.1, held_low both.2⟩)
    (fun i => by rw [entered.memory, entered.source]; exact writeWords_canRead _ _ _ _ _ _ (readLow i))
    (fun i => by rw [entered.memory, entered.target, frameMem, writeWords_canWrite]; exact writeLow i)
    18 (by decide)
  obtain ⟨dst, src, mem, pc, live, sp⟩ := high_args copied
  have result : runDecoded beforeCall s = runDecoded highArgs copied := by
    simp only [beforeCall, run_append, copied, start]
  rw [result]
  refine ⟨src.trans (congrArg highAddress (ready.srcSaved.trans entered.srcSaved)),
    dst.trans (congrArg highAddress (ready.dstSaved.trans entered.dstSaved)), ?_, ?_,
    live.trans (ready.live.trans entered.live), sp.trans (ready.stack.trans entered.stack)⟩
  · rw [mem, ready.memory, entered.memory, entered.target, entered.source]
  · simp only [pc, ready.pc, entered.cursor, BitVec.add_assoc]
    rfl

end

def calleeAddr (base : Word) : Word := base + BitVec.ofInt 64 arm64ReferenceDelta

theorem call_target (base : Word) (s : Arm64.State) (atCall : s.pc = base + 196#64) :
    let out := runDecoded [call] s
    out.pc = calleeAddr base ∧ out.readReg64 .lr = base + 200#64 ∧
    sourceAddr out = sourceAddr s ∧ targetAddr out = targetAddr s ∧
    out.sp = s.sp ∧ out.mem = s.mem ∧ out.status = s.status := by
  have native : runDecoded [call] s = Crypto.ChaCha20.ARM64.execute call s := rfl
  dsimp only
  rw [native, call, call_state]
  simp (config := {decide := true}) [calleeAddr, arm64ReferenceDelta, atCall, sourceAddr, targetAddr,
    Arm64.State.setPC, Arm64.State.writeReg64, Arm64.State.readReg64, Arm64.RegFile.read,
    Arm64.RegFile.write, BitVec.add_assoc]

set_option maxRecDepth 12000 in
theorem prefix_decodes :
    checkStraightLine (routineImage arm64Instructions) 0 beforeCall = true := by
  decide +kernel

theorem suffix_decodes :
    checkStraightLine (routineImage arm64Instructions) 200 (restoreCode 96#64) = true := by
  decide +kernel

end Crypto.BlsFp12Conjugate.ARM64
