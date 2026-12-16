import Proofs.BlsClearCofactor.ARMSetup
import Proofs.BlsClearCofactor.ARMLinked
import Proofs.BlsG2MulNegX.ARMPlatform

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 5500000

namespace Crypto.BlsClearCofactor.ARM64
open Arm64 (Instr State Reg)
open Crypto.BlsClearCofactorImage
open Crypto.ARM64.Imported (runDecoded InstructionObservation instructionObservation addWithCarry64_add)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305 (Word)

open Crypto.HMACSHA256.ARM64 (enter_code frameMem enteredState)
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.AES128CTR.ARM64 (RegisterFrame decoded_register_frame)
open Crypto.BlsG2MulNegX.ARM64 (Platform keepPlatform jump_frame)

structure Started (s t : State) : Prop where
  pc : t.pc = s.pc+40#64
  live : t.status = s.status
  stack : t.sp = s.sp-96#64
  memory : t.mem = frameMem s 96#64
  src : t.readReg64 .x20 = s.readReg64 .x0
  work : t.readReg64 .x21 = s.readReg64 .x1
  dst : t.readReg64 .x19 = s.readReg64 .x2

theorem start_effect (s : State) (aligned : s.spAligned = true)
    (frameAligned : (s.sp-96#64) &&& 15#64 = 0#64)
    (writable : ∀ i : Fin 12, s.mem.canWrite (s.sp-96#64+BitVec.ofNat 64 (8 * i.1)) 8 = true) :
    Started s (runDecoded start s) := by
  unfold start
  rw [run_append,enter_code _ _ aligned frameAligned writable]
  constructor <;>
    simp (config := {decide := true}) [enteredState,runDecoded,
      Arm64.execInstWithSvc,Arm64.execLogicalShift,Arm64.evalLogical,Arm64.shiftVal,Arm64.shift64,
      State.readReg,State.readReg64,State.writeReg,State.writeReg64,State.setMem,State.setPC,
      State.advancePC,Arm64.RegFile.read,Arm64.RegFile.write,BitVec.add_assoc]

def atIndex (base : Word) (n : Nat) := base + BitVec.ofNat 64 (startOffset n)
def prepare (n : Site) (s : State) := runDecoded [jump n] (runDecoded (setup (op n)) s)
def prefixEvents (n : Site) (s : State) :=
  decodedEvents (setup (op n)) s ++ [instructionObservation (jump n) (runDecoded (setup (op n)) s)]

theorem setup_safe : ∀ n : Site,
    (setup (op n)).all (Crypto.AES128CTR.ARM64.preservesRegisters keepPlatform) = true := by
  decide +kernel

theorem prepare_frame (n : Site) (s : State) : Platform s (prepare n s) :=
  (decoded_register_frame keepPlatform _ s (setup_safe n)).trans (jump_frame _ _)

theorem start_frame (s : State) : Platform s (runDecoded start s) :=
  decoded_register_frame keepPlatform start s (by decide +kernel)

theorem finish_frame (s : State) : Platform s (runDecoded finish s) :=
  decoded_register_frame keepPlatform finish s (by decide +kernel)

structure Ready (base : Word) (n : Site) (s u : State) : Prop where
  path : LinkedExecution base s (prefixEvents n s) u
  pc : u.pc = target base (op n).callee
  link : u.readReg64 .lr = atIndex base (n.val+1)
  live : u.status = .Running
  stack : u.sp = s.sp
  memory : u.mem = s.mem
  src : u.readReg64 .x20 = s.readReg64 .x20
  work : u.readReg64 .x21 = s.readReg64 .x21
  dst : u.readReg64 .x19 = s.readReg64 .x19
  args : Args (bank s) u (op n)
  platform : Platform s u

theorem ready {base : Word} {s : State} (n : Site) (pc : s.pc = atIndex base n.val)
    (loaded : (program base).CodeLoaded s.mem) (live : s.status = .Running) :
    Ready base n s (prepare n s) := by
  obtain ⟨c,_,d,len,next,fits⟩ := sites n
  let t := runDecoded (setup (op n)) s
  have h : Keeps s t (4 * (setup (op n)).length) := (setup_effect s (op n)).1
  have running := h.live.trans live
  have run := fragment c pc loaded running
  have atJump : t.pc = base + BitVec.ofNat 64 (callOffset n) := by
    rw [h.pc,pc,atIndex,BitVec.add_assoc,←BitVec.ofNat_add,len]
  have j := site d atJump fits (run.keeps_code loaded) (.call _) running running
  refine ⟨run.append j,?_,?_,running,h.stack,h.memory,h.src,h.work,h.dst,
    args_jump t _ _ _ (setup_effect s (op n)).2,prepare_frame n s⟩
  · change t.pc + BitVec.ofInt 64 (delta (op n).callee - callOffset n) = _
    rw [atJump,BitVec.add_assoc,target_offset,target]
  · change t.pc + 4#64 = _
    rw [atJump,BitVec.add_assoc,atIndex,next,BitVec.ofNat_add]

#print axioms start_effect
#print axioms ready
end Crypto.BlsClearCofactor.ARM64
