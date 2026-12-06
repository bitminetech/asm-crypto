import Proofs.BlsSecretKey.ARMReturn

namespace Crypto.BlsSecretKey.ARM64

open Arm64
open Crypto.ARM64.Imported (runDecoded)
open Crypto.P256.ModAdd (Word Words subLimbs)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Kzg.FrFromDigest (digestAt digestWords)
open Crypto.Kzg.FrSub (modulusWords)
open Crypto.Poly1305.ARM64 (run_append)
open EthLib.Cryptography.Bls (Fr)

def validKey (s : State) : Prop :=
  let n := keyValue (digestAt s.mem (s.readReg64 .x0))
  n ≠ 0 ∧ n < Fr.modulus

def pool (s : State) : Word := s.pc + BitVec.ofInt 64 modulusOffset

def entryPrefix : List Instr := loadKey ++ combine ++ loadModulus ++ compare ++ select

def ready (s : State) : State := runDecoded entryPrefix s

structure Ready (s t : State) : Prop where
  pc : t.pc = s.pc + 68#64
  memory : t.mem = s.mem
  status : t.status = s.status
  stack : t.sp = s.sp
  destination : t.readReg64 .x1 = s.readReg64 .x1
  linkage : t.readReg64 .lr = s.readReg64 .lr
  words : inputRegs t = digestWords s.mem (s.readReg64 .x0)
  check : t.readReg64 .x17 ≠ 0#64 ↔ validKey s

private theorem table_offset (s : State) :
    s.pc + 36#64 + BitVec.ofInt 64 (modulusOffset - 0x24) = pool s := by
  rw [pool, BitVec.add_assoc]
  rfl

private theorem loaded_words (s : State) :
    inputRegs (loaded s) = digestWords s.mem (s.readReg64 .x0) := by
  simp (config := {decide := true}) [inputRegs, loaded, State.readReg64, State.readReg, State.writeReg64,
    State.writeReg, State.setPC, RegFile.read, RegFile.write]

set_option maxRecDepth 13000 in
set_option maxHeartbeats 7000000 in
theorem ready_state (s : State) (input : Reads s.mem (s.readReg64 .x0))
    (constant : Reads s.mem (pool s)) (literal : readLimbs s.mem (pool s) = modulusWords) :
    Ready s (ready s) := by
  let a := loaded s
  let b := runDecoded combine a
  let c := modulusLoaded b
  let d := runDecoded compare c
  let t := runDecoded select d
  have posB : b.pc = s.pc + 36#64 := by
    rw [show b = _ from combined a]
    simp [a, loaded, State.writeReg64, State.writeReg, State.setPC, BitVec.add_assoc]
  have table : tableFrom b = pool s := by rw [tableFrom, posB, table_offset]
  have memB : b.mem = s.mem := by
    rw [show b = _ from combined a]
    rfl
  have constHere : Reads b.mem (tableFrom b) := by rwa [memB, table]
  have cmp := compared c
  have dpc : d.pc = c.pc + 16#64 := cmp.pc
  have dmem : d.mem = c.mem := cmp.memory
  have dstatus : d.status = c.status := cmp.running
  have dsp : d.sp = c.sp := cmp.stack
  have dregs : d.regs = c.regs := cmp.registers
  have numbers : inputRegs c = digestWords s.mem (s.readReg64 .x0) := by
    rw [show inputRegs c = inputRegs b by
      simp (config := {decide := true}) [c, modulusLoaded, inputRegs, State.writeReg64, State.writeReg,
        State.readReg64, State.readReg, State.setPC, RegFile.read, RegFile.write]]
    rw [show inputRegs b = inputRegs a by
      rw [show b = _ from combined a]
      simp (config := {decide := true}) [inputRegs, State.writeReg64, State.writeReg,
        State.readReg64, State.readReg, State.setPC, RegFile.read, RegFile.write]]
    exact loaded_words s
  have modulus : modulusRegs c = modulusWords := by
    calc
      modulusRegs c = readLimbs b.mem (tableFrom b) := by
        simp (config := {decide := true}) [c, modulusLoaded, modulusRegs, State.writeReg64, State.writeReg,
          State.readReg64, State.readReg, State.setPC, RegFile.read, RegFile.write]
      _ = modulusWords := by rw [memB, table, literal]
  have carries : d.pstate.c = !(subLimbs (digestWords s.mem (s.readReg64 .x0)) modulusWords).2 := by
    rw [cmp.carry, numbers, modulus]
  have sign : d.readReg64 .x17 = anyWord (digestWords s.mem (s.readReg64 .x0)) := by
    have equals : d.readReg64 .x17 = c.readReg64 .x17 := by
      simp only [State.readReg64, State.readReg, dregs]
    rw [equals]
    have before : c.readReg64 .x17 = b.readReg64 .x17 := by
      simp (config := {decide := true}) [c, modulusLoaded, State.writeReg64, State.writeReg,
        State.readReg64, State.readReg, State.setPC, RegFile.read, RegFile.write]
    rw [before, show b = _ from combined a]
    simp (config := {decide := true}) [a, State.writeReg64, State.writeReg, State.readReg64,
      State.readReg, State.setPC, RegFile.read, RegFile.write, loaded_words]
  have sequence : ready s = t := by
    simp only [ready, entryPrefix, run_append, load_key s input]
    rw [show runDecoded loadModulus b = c from load_modulus b constHere]
  rw [sequence, show t = _ from selected d]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [State.setPC, dpc, c, modulusLoaded, posB, BitVec.add_assoc]
  · simp [State.setPC, State.writeReg64, State.writeReg, dmem, c, modulusLoaded, memB]
  · simp [State.setPC, State.writeReg64, State.writeReg, dstatus, c, modulusLoaded, b, combined, a, loaded]
  · simp [State.setPC, State.writeReg64, State.writeReg, dsp, c, modulusLoaded, b, combined, a, loaded]
  · simp (config := {decide := true}) [State.setPC, State.writeReg64, State.writeReg, State.readReg64, State.readReg,
      dregs, c, modulusLoaded, b, combined, a, loaded, RegFile.read, RegFile.write]
  · simp (config := {decide := true}) [State.setPC, State.writeReg64, State.writeReg, State.readReg64, State.readReg,
      dregs, c, modulusLoaded, b, combined, a, loaded, RegFile.read, RegFile.write]
  · have keep (value : Word) : inputRegs ((d.writeReg64 .x17 value).setPC (d.pc + 4#64)) = inputRegs c := by
      simp (config := {decide := true}) [inputRegs, State.setPC, State.writeReg64, State.writeReg,
        State.readReg64, State.readReg, dregs, RegFile.read, RegFile.write]
    rw [keep, numbers]
  · have flag : ((d.writeReg64 .x17 (if d.pstate.c then 0 else d.readReg64 .x17)).setPC
        (d.pc + 4#64)).readReg64 .x17 = if d.pstate.c then 0#64 else d.readReg64 .x17 := by
      simp (config := {decide := true}) [State.setPC, State.writeReg64, State.writeReg, State.readReg64,
        State.readReg, RegFile.read, RegFile.write]
    rw [flag, carries, sign, validKey, ← check_key]
    cases (subLimbs (digestWords s.mem (s.readReg64 .x0)) modulusWords).2 <;> simp

end Crypto.BlsSecretKey.ARM64
