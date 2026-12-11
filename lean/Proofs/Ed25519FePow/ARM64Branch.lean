import Reference.Ed25519FePow
import Proofs.Ed25519FePow.ARM64Code
import Proofs.X25519Invert.ARM64Control

namespace Crypto.Ed25519.FePow.ARM64

open Arm64
open Crypto.ARM64.Imported (runDecoded reg_advance pc_advance)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.X25519.Invert.ARM64 (variableShift skipProduct shift_effect skip_effect variableShift_memory skipProduct_memory)

def powerProbeLoad : List Instr := powerProbe.take 2
def powerLoaded (s : State) : State := runDecoded powerProbeLoad s
def powerShifted (s : State) : State := execute variableShift (powerLoaded s)
def skipProduct : Instr := .tbz .W32 false .x9 0 24#64

theorem skip_effect (s : State) :
    execute skipProduct s =
      if (s.readReg64 .x9).getLsbD 0 then s.advancePC else s.setPC (s.pc + 24#64) := by
  change (if (s.readReg64 .x9).getLsbD 0 == false then s.setPC (s.pc + 24#64) else s.advancePC) = _
  cases (s.readReg64 .x9).getLsbD 0 <;> rfl

theorem skipProduct_memory (s : State) : (execute skipProduct s).mem = s.mem := by
  rw [skip_effect]
  split <;> rfl

def powerChosen (s : State) : State := execute skipProduct (powerShifted s)

def wordOffset (i : Nat) : BitVec 64 := BitVec.ofNat 64 (8 * i)

def exponentAddress (s : State) (i : Fin 255) : BitVec 64 :=
  s.readReg64 .x21 + wordOffset (i.val / 64)

structure ProbeInput (index : Fin 255) (e : Nat) (s : State) : Prop where
  counter : s.readReg64 .x20 = BitVec.ofNat 64 index.val
  readable : s.mem.canRead (exponentAddress s index) 8 = true
  exponent : s.mem.read64 (exponentAddress s index) = exponentWord e (index.val / 64)

structure ProbeLoad (index : Fin 255) (e : Nat) (s out : State) : Prop where
  counter : out.readReg64 .x20 = s.readReg64 .x20
  exponent : out.readReg64 .x9 = exponentWord e (index.val / 64)
  memory : out.mem = s.mem
  status : out.status = s.status
  position : out.pc = s.pc + 8#64

private theorem exponent_index : ∀ i : Fin 255,
    ((BitVec.ofNat 64 i.val >>> (6 : Nat)) <<< (3 : Nat)) = wordOffset (i.val / 64) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem probe_load (s : State) (index : Fin 255) (e : Nat) (grants : ProbeInput index e s) :
    ProbeLoad index e s (powerLoaded s) := by
  have count : s.regs.regs 20#5 = BitVec.ofNat 64 index.val := grants.counter
  have access := grants.readable
  have payload := grants.exponent
  simp (config := {decide := true}) [exponentAddress, State.readReg64, RegFile.read] at access payload
  constructor <;> simp (config := {decide := true}) [powerLoaded, powerProbeLoad, powerProbe, runDecoded,
    execInstWithSvc, execBitfield, evalBitfield, execLdr, evalAddrMode,
    extendVal, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
    State.readReg64, State.writeReg, State.writeReg64, State.readReg, State.advancePC,
    RegFile.read, RegFile.write, Memory.readSized, count, exponent_index, access, payload, BitVec.add_assoc]

theorem exponent_branch (s : State) (i : Fin 255) (e : Nat)
    (counter : s.readReg64 .x20 = BitVec.ofNat 64 i.val)
    (limb : s.readReg64 .x9 = exponentWord e (i.val / 64)) :
    (execute skipProduct (execute variableShift s)).pc =
      if e.testBit i.val then s.pc + 8#64 else s.pc + 28#64 := by
  let shifted := execute variableShift s
  have count : (s.readReg64 .x20).toNat = i.val := by
    rw [counter, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := i.isLt; omega)]
  have value : shifted.readReg64 .x9 = exponentWord e (i.val / 64) >>> (i.val % 64) := by
    change (execute variableShift s).readReg64 .x9 = _
    rw [shift_effect, reg_advance]
    change s.readReg64 .x9 >>> ((s.readReg64 .x20).toNat % 64) = _
    rw [limb, count]
  have bit : (shifted.readReg64 .x9).getLsbD 0 = e.testBit i.val := by
    rw [value, BitVec.getLsbD_ushiftRight, Nat.add_zero]
    exact exponentBit e i.val
  have next : shifted.pc = s.pc + 4#64 := by
    change (execute variableShift s).pc = _
    rw [shift_effect, pc_advance]
    rfl
  change (execute skipProduct shifted).pc = _
  rw [skip_effect, bit]
  split <;> simp [next, pc_advance, State.setPC, BitVec.add_assoc]

theorem power_chosen (s : State) (i : Fin 255) (e : Nat) (grants : ProbeInput i e s) :
    (powerChosen s).pc = s.pc + (if e.testBit i.val then 16#64 else 36#64) ∧
      (powerChosen s).mem = s.mem := by
  have loaded := probe_load s i e grants
  have route := exponent_branch (powerLoaded s) i e (loaded.counter.trans grants.counter) loaded.exponent
  refine ⟨?_, (skipProduct_memory (powerShifted s)).trans ((variableShift_memory (powerLoaded s)).trans loaded.memory)⟩
  rw [show (powerChosen s).pc = _ from route, loaded.position]
  split <;> simp [BitVec.add_assoc]

end Crypto.Ed25519.FePow.ARM64
