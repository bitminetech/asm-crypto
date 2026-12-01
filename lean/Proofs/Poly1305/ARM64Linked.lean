import Proofs.Poly1305.ARM64Scheduling
import Proofs.Poly1305.ARM64Code
import Proofs.ChaCha20.ARM64Scheduling

namespace Crypto.Poly1305.ARM64

open Crypto.ARM64.Imported
open Crypto.ChaCha20.ARM64 (execute)

inductive LinkedRoutine
  | initialize | absorb | emit | authenticate | seal | openPacket | chaCha20 | chaCha20Xor
  deriving DecidableEq

def LinkedRoutine.offset : LinkedRoutine → Nat
  | .initialize => initOffset
  | .absorb => blocksOffset
  | .emit => emitOffset
  | .authenticate => macOffset
  | .seal => encryptOffset
  | .openPacket => decryptOffset
  | .chaCha20 => chachaBlockOffset
  | .chaCha20Xor => chachaXorOffset

def LinkedRoutine.bytes : LinkedRoutine → List (Array UInt8)
  | .initialize => initInstructions
  | .absorb => blocksInstructions
  | .emit => emitInstructions
  | .authenticate => macInstructions
  | .seal => encryptInstructions
  | .openPacket => decryptInstructions
  | .chaCha20 => Crypto.ChaCha20.ARM64.blockInstructions ++ Crypto.ChaCha20.ARM64.xorInstructions
  | .chaCha20Xor => Crypto.ChaCha20.ARM64.xorInstructions

def LinkedRoutine.address (r : LinkedRoutine) (base : Word) := base + BitVec.ofNat 64 r.offset
def LinkedRoutine.program (r : LinkedRoutine) (base : Word) : Arm64.Program := routineImage r.bytes (r.address base)
def LinkedRoutine.decode (r : LinkedRoutine) (off : Nat) : Option Arm64.Instr := decodeAt (routineImage r.bytes) off

inductive LinkedOperation : Arm64.Instr → Prop where
  | localStep {op : Arm64.Instr} (allowed : localInstruction op = true) : LinkedOperation op
  | call (displacement : Word) : LinkedOperation (.bl displacement)

inductive LinkedExecution (base : Word) : Arm64.State → List InstructionObservation → Arm64.State → Prop where
  | nil (s : Arm64.State) (running : s.status = .Running) : LinkedExecution base s [] s
  | step {s out : Arm64.State} {op : Arm64.Instr} {routine : LinkedRoutine} {events : List InstructionObservation}
    (allowed : LinkedOperation op) (running : s.status = .Running)
    (site : (routine.program base).fetch s.pc = some op)
    (fetched : (routine.program base).fetchMem s.mem s.pc = some op)
    (rest : LinkedExecution base (execute op s) events out) :
    LinkedExecution base s (instructionObservation op s :: events) out

theorem LinkedExecution.append {base : Word} {s t out : Arm64.State} {first last : List InstructionObservation}
    (one : LinkedExecution base s first t) (other : LinkedExecution base t last out) :
    LinkedExecution base s (first ++ last) out := by
  induction one with
  | nil => exact other
  | step allowed running site fetched _ ih => exact .step allowed running site fetched (ih other)

theorem LinkedExecution.first_running {base : Word} {s t : Arm64.State} {seen : List InstructionObservation}
    (run : LinkedExecution base s seen t) : s.status = .Running := by
  cases run
  · assumption
  · assumption

theorem LinkedExecution.final_running {base : Word} {s t : Arm64.State} {seen : List InstructionObservation}
    (run : LinkedExecution base s seen t) : t.status = .Running := by
  induction run
  · assumption
  · assumption

theorem Replay.linked {base : Word} {routine : LinkedRoutine} {s t : Arm64.State} {ops : List Arm64.Instr}
    {visited : List InstructionObservation} (run : Replay (routine.program base) s ops visited t)
    (allowed : ops.all localInstruction = true) : LinkedExecution base s visited t := by
  induction run with
  | nil s live => exact .nil _ live
  | step live site fetch _ ih =>
    simp only [List.all_cons, Bool.and_eq_true] at allowed
    exact .step (.localStep allowed.1) live site fetch (ih allowed.2)

theorem call_state (s : Arm64.State) (d : Word) :
    execute (.bl d) s = (s.writeReg64 .lr (s.pc + 4#64)).setPC (s.pc + d) := rfl

theorem linked_call {base : Word} {caller callee : LinkedRoutine} {s : Arm64.State} {site : Nat} {d : Word}
    (pc : s.pc = caller.address base + BitVec.ofNat 64 site) (bound : site < 2 ^ 64)
    (code : (caller.program base).CodeLoaded s.mem) (live : s.status = .Running)
    (opcode : caller.decode site = some (.bl d))
    (relocation : BitVec.ofNat 64 caller.offset + (BitVec.ofNat 64 site + d) = BitVec.ofNat 64 callee.offset) :
    let called := execute (.bl d) s
    LinkedExecution base s [instructionObservation (.bl d) s] called ∧ called.pc = callee.address base ∧
      called.readReg64 .lr = caller.address base + BitVec.ofNat 64 (site + 4) ∧
      called.sp = s.sp ∧ called.mem = s.mem := by
  have relative : (s.pc - caller.address base).toNat = site := by
    rw [pc, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound]
  have declared : (caller.program base).fetch s.pc = some (.bl d) := by
    change ((caller.program base).readWordOff (s.pc - caller.address base).toNat).bind Arm64.decode = _
    rw [relative]
    exact opcode
  have fetch := loaded_fetch_of_fetch code declared
  have running : (execute (.bl d) s).status = .Running := by rw [call_state]; exact live
  refine ⟨.step (.call d) live declared fetch (.nil _ running), ?_, ?_, ?_, ?_⟩
  · rw [call_state]
    change s.pc + d = _
    rw [pc, LinkedRoutine.address, LinkedRoutine.address, BitVec.add_assoc, BitVec.add_assoc, relocation]
  · rw [call_state]
    simp (config := {decide := true}) [Arm64.Reg.lr, Arm64.State.setPC, Arm64.State.writeReg64,
      Arm64.State.readReg64, Arm64.RegFile.read, Arm64.RegFile.write, pc, BitVec.ofNat_add, BitVec.add_assoc]
  · rw [call_state]
    rfl
  · rw [call_state]
    rfl

theorem LinkedExecution.keeps_code {base : Word} {s t : Arm64.State} {seen : List InstructionObservation}
    (run : LinkedExecution base s seen t) (image : Arm64.Program) (loaded : image.CodeLoaded s.mem) :
    image.CodeLoaded t.mem := by
  induction run with
  | nil => exact loaded
  | @step s t i routine seen allowed _ _ _ _ ih =>
    apply ih
    cases allowed with
    | localStep form => exact local_codeLoaded i form s loaded
    | call d => rwa [call_state]

end Crypto.Poly1305.ARM64
