import Proofs.X25519Invert.ARM64Multiply

namespace Crypto.X25519.Invert.ARM64

open Crypto.ARM64.Imported
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append)
open Crypto.Poly1305.ARM64 (checkStraightLine_permitted decodeAt fragment_replay)

private theorem caller_step {base : BitVec 64} {s : Arm64.State} {op : Arm64.Instr} {offset : Nat}
    (form : StepForm op) (pc : s.pc = base + BitVec.ofNat 64 offset) (inside : offset < 2 ^ 64)
    (decoded : decodeAt image offset = some op) (loaded : (image base).CodeLoaded s.mem)
    (live : s.status = .Running) (afterLive : (execute op s).status = .Running) :
    LinkedReplay base s [instructionObservation op s] (execute op s) := by
  have relative : (s.pc - base).toNat = offset := by
    rw [pc, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt inside]
  have opAtPC : (image base).fetch s.pc = some op := by
    change ((image base).readWordOff (s.pc - base).toNat).bind Arm64.decode = _
    rw [relative]
    exact decoded
  exact .step (routine := .invert) form live opAtPC (loaded_fetch_of_fetch loaded opAtPC) (.nil _ afterLive)

theorem table_trace {base : BitVec 64} (s : Arm64.State) {index : Nat} (range : index < 255)
    (atTable : s.pc = base + 0x54#64) (counter : s.readReg64 .x20 = BitVec.ofNat 64 index)
    (loaded : (image base).CodeLoaded s.mem) (live : s.status = .Running)
    (read : s.mem.canRead (tableAddress s index) 8 = true)
    (word : s.mem.read64 (tableAddress s index) = exponentWord (index / 64)) :
    let out := runDecoded exponentTest s
    LinkedReplay base s (decodedEvents exponentTest s) out ∧
      out.pc = (if exponent.testBit index then base + 0x68#64 else base + 0x78#64) := by
  let ready := runDecoded beforeExponentBranch s
  let shifted := execute variableShift ready
  have state := table_prefix_effect s range counter read word
  have readyLive : ready.status = .Running := state.2.2.2.2.2.trans live
  obtain ⟨frontEvents, front⟩ := fragment_replay fragments.2.2.1 atTable loaded readyLive
  have first := LinkedReplay.ofLocal (routine := .invert) front (checkStraightLine_permitted fragments.2.2.1)
  have shiftPC : ready.pc = base + 0x60#64 := by rw [state.2.2.1, atTable, BitVec.add_assoc]; rfl
  have shiftLive : shifted.status = .Running := by
    dsimp only [shifted]
    rw [shift_effect]
    exact readyLive
  have second := caller_step .shift shiftPC (by decide +kernel) fragments.2.2.2.1
    (first.keeps_code loaded) readyLive shiftLive
  have skipPC : shifted.pc = base + 0x64#64 := by
    dsimp only [shifted]
    rw [shift_effect, pc_advance]
    change ready.pc + 4 = _
    rw [shiftPC, BitVec.add_assoc]
    rfl
  have doneLive : (execute skipProduct shifted).status = .Running := by
    rw [skip_effect]
    split <;> exact shiftLive
  have third := caller_step .skip skipPC (by decide +kernel) fragments.2.2.2.2.1
    (second.keeps_code (first.keeps_code loaded)) shiftLive doneLive
  refine ⟨?_, ?_⟩
  · have splitOps : exponentTest = (beforeExponentBranch ++ [variableShift]) ++ [skipProduct] := rfl
    rw [splitOps, decodedEvents_append, decodedEvents_append, ← front.decoded_events]
    exact (first.append second).append third
  · rw [table_branch s range counter read word, atTable]
    cases exponent.testBit index <;> simp [BitVec.add_assoc]

theorem table_replay {base : BitVec 64} (s : Arm64.State) {index : Nat} (range : index < 255)
    (atTable : s.pc = base + 0x54#64) (counter : s.readReg64 .x20 = BitVec.ofNat 64 index)
    (loaded : (image base).CodeLoaded s.mem) (live : s.status = .Running)
    (read : s.mem.canRead (tableAddress s index) 8 = true)
    (word : s.mem.read64 (tableAddress s index) = exponentWord (index / 64)) :
    let out := runDecoded exponentTest s
    (∃ events, LinkedReplay base s events out) ∧
      out.pc = (if exponent.testBit index then base + 0x68#64 else base + 0x78#64) := by
  obtain ⟨path, branch⟩ := table_trace s range atTable counter loaded live read word
  exact ⟨⟨_, path⟩, branch⟩

theorem latch_trace {base : BitVec 64} (s : Arm64.State) (index : Fin 255)
    (atLatch : s.pc = base + 0x78#64) (counter : s.readReg64 .x20 = BitVec.ofNat 64 index.val)
    (loaded : (image base).CodeLoaded s.mem) (live : s.status = .Running) :
    let out := runDecoded advanceRound s
    LinkedReplay base s (decodedEvents advanceRound s) out ∧
      out.pc = (if 0 < index.val then base + 0x44#64 else base + 0x80#64) ∧
      out.readReg64 .x20 = s.readReg64 .x20 - 1#64 ∧ out.mem = s.mem := by
  have state := round_latch s index counter
  have outLive : (runDecoded advanceRound s).status = .Running := state.2.2.2.trans live
  obtain ⟨events, replay⟩ := fragment_replay fragments.2.2.2.2.2.2.1 atLatch loaded outLive
  have path := LinkedReplay.ofLocal (routine := .invert) replay
    (checkStraightLine_permitted fragments.2.2.2.2.2.2.1)
  refine ⟨replay.decoded_events ▸ path, ?_, state.2.1, state.2.2.1⟩
  rw [state.1, atLatch]
  split
  · rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  · rw [BitVec.add_assoc]
    rfl

theorem latch_replay {base : BitVec 64} (s : Arm64.State) (index : Fin 255)
    (atLatch : s.pc = base + 0x78#64) (counter : s.readReg64 .x20 = BitVec.ofNat 64 index.val)
    (loaded : (image base).CodeLoaded s.mem) (live : s.status = .Running) :
    let out := runDecoded advanceRound s
    (∃ events, LinkedReplay base s events out) ∧
      out.pc = (if 0 < index.val then base + 0x44#64 else base + 0x80#64) ∧
      out.readReg64 .x20 = s.readReg64 .x20 - 1#64 ∧ out.mem = s.mem := by
  obtain ⟨path, rest⟩ := latch_trace s index atLatch counter loaded live
  exact ⟨⟨_, path⟩, rest⟩

end Crypto.X25519.Invert.ARM64
