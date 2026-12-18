import Proofs.BlsMillerAdd.ARMZero
import Proofs.BlsMillerAdd.ARMCopy
import Proofs.BlsMillerAdd.One
import Proofs.AES128CTR.ARM64Registers

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 5200000

namespace Crypto.BlsMillerAdd.ARM64

open Crypto.BlsMillerAdd.Image
open Crypto.BlsMiller (Layout)
open Arm64 (State Instr)
open Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.Poly1305.ARM64 (run_append addImm)
open Crypto.BlsFp12Conjugate.ARM64 (pairSource pairTarget)
open Crypto.BlsG2Add.ARM64 (CopyArguments CopyReady CopyDone copy_effect)
open Crypto.AES128CTR.ARM64 (decoded_register_frame)
open Crypto.HMACSHA256.ARM64 (writeWords_canWrite)

def constant (base : Word) := base + BitVec.ofInt 64 arm64OneDelta

def initOne : List Instr :=
  [.adr false .x11 (BitVec.ofInt 64 (arm64OneDelta - 56 - 280)), addImm .x11 .x11 56,
    addImm .x12 .x23 192]

def realCode : List Instr := initOne ++ (List.replicate 3 copyPair).flatten

def afterOne (s : State) := runDecoded fillZ s

def kept (i : Nat) : Bool := 19 ≤ i && i ≤ 23

variable {l : Layout} {s : State} {base : Word}

theorem one_setup (p : Pointers l s) (pc : s.pc = base + 280#64) :
    CopyArguments s (runDecoded initOne s) (constant base) (l.work + 192#64) 12 := by
  have work : s.regs.regs 23#5 = l.work := p.work
  constructor <;>
    simp (config := {decide := true}) [initOne, constant, pairSource, pairTarget, runDecoded, addImm,
      Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub, State.writeReg,
      State.writeReg64, State.readReg, State.readReg64, State.advancePC, Arm64.RegFile.read,
      Arm64.RegFile.write, pc, BitVec.add_assoc, addWithCarry64_add, work, arm64OneDelta]

structure FillRights (l : Layout) (s : State) (base : Word) : Prop where
  pool : Pool s.mem (l.work + 192#64) (constant base)
  source : ∀ i : Fin 6, s.mem.canRead (constant base + BitVec.ofNat 64 (8 * i.val)) 8 = true
  real : ∀ i : Fin 6, s.mem.canWrite (l.work + 192#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true
  imag : ∀ i : Fin 6, s.mem.canWrite (l.work + 240#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true

theorem real_effect (p : Pointers l s) (pc : s.pc = base + 280#64)
    (rights : FillRights l s base) :
    CopyDone s (runDecoded realCode s) (constant base) (l.work + 192#64) 3 36 := by
  have ready : CopyReady s (constant base) (l.work + 192#64) 3 :=
    ⟨rights.pool.source, (split_z rights.pool.dest).1, fun a h =>
      rights.pool.separated a ⟨BlsFp12Conjugate.prefix_subset (count := 12) (n := 6) (by decide) h.1,h.2⟩,
      rights.source,rights.real⟩
  rw [realCode,run_append]
  exact copy_effect (one_setup p pc) ready

theorem filled_memory (p : Pointers l s) (pc : s.pc = base + 280#64)
    (rights : FillRights l s base) :
    (afterOne s).mem = fill s.mem (l.work + 192#64) (constant base) 6 ∧ Pointers l (afterOne s) ∧
    (afterOne s).pc = base + 332#64 ∧ (afterOne s).status = s.status := by
  let t := runDecoded realCode s
  have re := real_effect p pc rights
  have work : t.readReg64 .x23 = l.work :=
    ((decoded_register_frame kept realCode s (by decide +kernel)).regs 23#5 (by decide)).trans p.work
  have writes : ∀ i : Fin 6, t.mem.canWrite (t.readReg64 .x23 + 240#64 +
      BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    intro i
    rw [work,re.memory,BlsFp12Conjugate.copyWords,writeWords_canWrite]
    exact rights.imag i
  obtain ⟨mem,atEnd,stack,live⟩ := zero_output t 240 3 writes
  have frame := decoded_register_frame kept fillZ s (by decide +kernel)
  have split : afterOne s = runDecoded (zeroPairs 240 3) t := by
    rw [afterOne,show fillZ = realCode ++ zeroPairs 240 3 from rfl,run_append]
  refine ⟨?_, ⟨(frame.regs 20#5 (by decide)).trans p.point,(frame.regs 21#5 (by decide)).trans p.affine,
    (frame.regs 22#5 (by decide)).trans p.scalar,(frame.regs 19#5 (by decide)).trans p.line,
    (frame.regs 23#5 (by decide)).trans p.work, ?_⟩, ?_, ?_⟩
  · rw [split,mem,work,re.memory]
    have addr : l.work + (240 : BitVec 12).zeroExtend 64 = l.work + 192#64 + 48#64 := by bv_omega
    rw [addr]
    rfl
  · rw [split,stack,re.stack,p.sp]
  · rw [split,atEnd,re.pc,pc]
    simp [BitVec.add_assoc]
  · rw [split,live,re.live]

theorem one_effect (p : Pointers l s) (pc : s.pc = base + 280#64)
    (rights : FillRights l s base) :
    SetOne (l.work + 192#64) s.mem (afterOne s).mem ∧ Pointers l (afterOne s) ∧
    (afterOne s).pc = base + 332#64 ∧ (afterOne s).status = s.status := by
  obtain ⟨mem,regs,next,live⟩ := filled_memory p pc rights
  exact ⟨by rw [mem]; exact rights.pool.complete,regs,next,live⟩

#print axioms one_setup
#print axioms real_effect
#print axioms filled_memory
#print axioms one_effect

end Crypto.BlsMillerAdd.ARM64
