import Proofs.SHA512Block.RISCV64GroupEffect
import Proofs.Ed25519PublicKey.ARM64EncodeImages
import Proofs.X25519Invert.ARM64Control

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.ARM64.Imported (runDecoded address_delta instructionObservation loaded_fetch_of_fetch)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.X25519.Invert (exponent exponentWord)
open Crypto.X25519.Invert.ARM64 (variableShift skipProduct exponent_branch variableShift_memory skipProduct_memory shift_effect skip_effect)
open Crypto.Poly1305.ARM64 (checkStraightLine decodeAt Replay fragment_replay)
open Crypto.SHA512Block.RISCV64 (wordOffset)

def powerProbeLoad := powerProbe.take 2
def powerLoaded (s : Arm64.State) := runDecoded powerProbeLoad s
def powerShifted (s : Arm64.State) := execute variableShift (powerLoaded s)
def powerChosen (s : Arm64.State) := execute skipProduct (powerShifted s)
def exponentAddress (s : Arm64.State) (i : Fin 255) := s.readReg64 .x21 + wordOffset (i.val / 64)

theorem powerProbe_exact :
    checkStraightLine powerProgram 88 powerProbeLoad = true ∧
    decodeAt powerProgram 96 = some variableShift ∧ decodeAt powerProgram 100 = some skipProduct := by decide +kernel

structure PowerProbeInput (s : Arm64.State) (i : Fin 255) : Prop where
  index : s.readReg64 .x20 = BitVec.ofNat 64 i.val
  read : s.mem.canRead (exponentAddress s i) 8 = true
  word : s.mem.read64 (exponentAddress s i) = exponentWord (i.val / 64)

structure PowerProbeLoadView (s out : Arm64.State) (i : Fin 255) : Prop where
  index : out.readReg64 .x20 = s.readReg64 .x20
  word : out.readReg64 .x9 = exponentWord (i.val / 64)
  memory : out.mem = s.mem
  status : out.status = s.status
  pc : out.pc = s.pc + 8#64

private theorem expIndex : ∀ i : Fin 255,
    ((BitVec.ofNat 64 i.val >>> (6 : Nat)) <<< (3 : Nat)) = wordOffset (i.val / 64) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem powerLoaded_effect (s : Arm64.State) (i : Fin 255) (ready : PowerProbeInput s i) :
    PowerProbeLoadView s (powerLoaded s) i := by
  have index : s.regs.regs 20#5 = BitVec.ofNat 64 i.val := ready.index
  have read := ready.read
  have value := ready.word
  simp (config := {decide := true}) [exponentAddress, Arm64.State.readReg64, Arm64.RegFile.read] at read value
  constructor <;> simp (config := {decide := true}) [powerLoaded, powerProbeLoad, powerProbe, runDecoded,
    Arm64.execInstWithSvc, Arm64.execBitfield, Arm64.evalBitfield, Arm64.execLdr, Arm64.evalAddrMode,
    Arm64.extendVal, Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg,
    Arm64.State.readReg64, Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.readReg, Arm64.State.advancePC,
    Arm64.RegFile.read, Arm64.RegFile.write, Arm64.Memory.readSized, index, expIndex, read, value, BitVec.add_assoc]

theorem powerChosen_effect (s : Arm64.State) (i : Fin 255) (ready : PowerProbeInput s i) :
    (powerChosen s).pc = s.pc + (if exponent.testBit i.val then 16#64 else 32#64) ∧
      (powerChosen s).mem = s.mem := by
  have front := powerLoaded_effect s i ready
  have route := exponent_branch (powerLoaded s) i.isLt (front.index.trans ready.index) front.word
  refine ⟨?_, (skipProduct_memory (powerShifted s)).trans ((variableShift_memory (powerLoaded s)).trans front.memory)⟩
  rw [show (powerChosen s).pc = _ from route, front.pc]
  split <;> simp [BitVec.add_assoc]

private theorem power_fetch (base : BitVec 64) (s : Arm64.State) (offset : Nat) (op : Arm64.Instr)
    (fits : offset < 2^64) (site : s.pc = base + BitVec.ofNat 64 offset)
    (decoded : decodeAt powerProgram offset = some op) :
    (powerProgram base).fetch s.pc = some op := by
  have here : (s.pc - base).toNat = offset := by rw [site, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]
  change ((powerProgram base).readWordOff (s.pc - base).toNat).bind Arm64.decode = _
  rw [here]
  exact decoded

private theorem shift_control (s : Arm64.State) :
    (execute variableShift s).pc = s.pc + 4#64 ∧ (execute variableShift s).status = s.status := by
  rw [shift_effect]
  exact ⟨rfl, rfl⟩

private theorem branch_awake (s : Arm64.State) : (execute skipProduct s).status = s.status := by
  rw [skip_effect]
  split <;> rfl

structure PowerProbeExecution (base : BitVec 64) (s : Arm64.State) : Prop where
  load : ∃ events, Replay (powerProgram base) s powerProbeLoad events (powerLoaded s)
  shift : Replay (powerProgram base) (powerLoaded s) [variableShift]
    [instructionObservation variableShift (powerLoaded s)] (powerShifted s)
  branch : Replay (powerProgram base) (powerShifted s) [skipProduct]
    [instructionObservation skipProduct (powerShifted s)] (powerChosen s)

set_option maxRecDepth 8192 in
theorem powerProbe_replays (base : BitVec 64) (s : Arm64.State) (i : Fin 255) (ready : PowerProbeInput s i)
    (pc : s.pc = base + 88#64) (text : (powerProgram base).CodeLoaded s.mem)
    (awake : s.status = .Running) : PowerProbeExecution base s := by
  have first := powerLoaded_effect s i ready
  have loadLive := first.status.trans awake
  have afterLoad : (powerLoaded s).pc = base + 96#64 := by rw [first.pc, pc, BitVec.add_assoc]; rfl
  have shiftFetched := power_fetch base (powerLoaded s) 96 variableShift (by decide) afterLoad powerProbe_exact.2.1
  have sourceText : (powerProgram base).CodeLoaded (powerLoaded s).mem := first.memory.symm ▸ text
  have shifted := shift_control (powerLoaded s)
  have afterShift : (powerShifted s).pc = base + 100#64 := by
    rw [show (powerShifted s).pc = _ from shifted.1, afterLoad, BitVec.add_assoc]
    rfl
  have branchFetched := power_fetch base (powerShifted s) 100 skipProduct (by decide) afterShift powerProbe_exact.2.2
  have shiftText : (powerProgram base).CodeLoaded (powerShifted s).mem :=
    (variableShift_memory (powerLoaded s)).symm ▸ sourceText
  have shiftLive : (powerShifted s).status = .Running := shifted.2.trans loadLive
  exact ⟨fragment_replay powerProbe_exact.1 pc text loadLive,
    .step loadLive shiftFetched (loaded_fetch_of_fetch sourceText shiftFetched) (.nil _ shiftLive),
    .step shiftLive branchFetched (loaded_fetch_of_fetch shiftText branchFetched)
      (.nil _ ((branch_awake (powerShifted s)).trans shiftLive))⟩

end Crypto.Ed25519.PublicKey.ARM64
