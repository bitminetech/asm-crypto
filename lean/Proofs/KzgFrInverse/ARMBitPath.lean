import Proofs.KzgFrInverse.ARMLinked
import Proofs.KzgFrInverse.ARMPureControl
import Proofs.Poly1305.ARM64MacTraceModel

namespace Crypto.Kzg.FrInverse.ARM64

open Arm64
open Crypto.Kzg.FrPow (ExponentWords inverseWords)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution PureOperation replay_linked)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (Replay decodeAt checkStraightLine_permitted fragment_replay)

inductive BitSite where
  | scan
  | round

def BitSite.offset : BitSite → Nat
  | .scan => 0x60
  | .round => 0x8c

def BitSite.instruction : BitSite → Instr
  | .scan => scanBranch
  | .round => roundBranch

def BitSite.next (site : BitSite) (start : Word) (bit : Bool) : Word :=
  match site with
  | .scan => start + (if bit then 28#64 else 16#64)
  | .round => start + (if bit then 16#64 else 32#64)

private theorem BitSite.pure (site : BitSite) : PureOperation site.instruction := by
  cases site
  · exact test_bit_pure true 16
  · exact test_bit_pure false 20

private theorem BitSite.next_correct_for (e : ExponentWords) (site : BitSite) (s : State) (i : Nat) (bound : i < 256) :
    (execute site.instruction (checkedBitFor e s i)).pc = site.next s.pc (e.value.testBit i) := by
  cases site
  · rw [BitSite.instruction, scan_effect_for e s i bound]
    cases e.value.testBit i <;> rfl
  · rw [BitSite.instruction, round_test_effect_for e s i bound]
    cases e.value.testBit i <;> rfl

theorem pure_fetched {base : Word} {s : State} {op : Instr} {off : Nat}
    (pure : PureOperation op) (pc : s.pc = powerBase base + BitVec.ofNat 64 off)
    (fits : off < 2 ^ 64) (exactBytes : decodeAt powerImage off = some op)
    (loaded : (imageAt base .power).CodeLoaded s.mem)
    (running : s.status = .Running) (next : (execute op s).status = .Running) :
    LinkedExecution (imageAt base) s [instructionObservation op s] (execute op s) := by
  have relative : (s.pc - powerBase base).toNat = off := by
    rw [pc, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]
  have declared := declared_instruction arm64PowerInstructions (powerBase base) s.pc off op relative exactBytes
  have fetched := loaded_fetch_of_fetch (prog := imageAt base .power) loaded declared
  exact LinkedExecution.step (imageAt := imageAt base) (routine := Image.power) (.pure pure) running declared fetched
    (.nil _ next)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 7000000 in
theorem BitSite.path_trace_for (e : ExponentWords) (site : BitSite) {base : Word} {s : State} {i : Nat}
    (pc : s.pc = powerBase base + BitVec.ofNat 64 site.offset)
    (loaded : (imageAt base .power).CodeLoaded s.mem)
    (range : i < 256) (counter : s.readReg64 .x21 = BitVec.ofNat 64 i)
    (readable : s.mem.canRead (exponentAddress s i) 8 = true)
    (literal : s.mem.read64 (exponentAddress s i) = e.word (i / 64))
    (live : s.status = .Running) :
    let out := execute site.instruction (checkedBitFor e s i)
    LinkedExecution (imageAt base) s (decodedEvents (examineBit ++ [site.instruction]) s) out ∧
      out.pc = site.next s.pc (e.value.testBit i) ∧ out.mem = s.mem ∧ out.status = s.status := by
  let read := runDecoded (examineBit.take 2) s
  have test : execute shiftWord read = checkedBitFor e s i := bit_effect_for e s i range counter readable literal
  have shifted : (checkedBitFor e s i).status = .Running := live
  have readLive : read.status = .Running := by
    have same : (execute shiftWord read).status = read.status := rfl
    exact same.symm.trans ((congrArg State.status test).trans shifted)
  have permitted : Crypto.Poly1305.ARM64.checkStraightLine powerImage site.offset (examineBit.take 2) = true := by
    cases site
    · exact scan_test_fetched
    · exact round_test_fetched
  obtain ⟨readEvents, firstSteps⟩ := fragment_replay permitted pc loaded readLive
  have safe := checkStraightLine_permitted permitted
  have code := firstSteps.keeps_code safe loaded
  have readMem : read.mem = s.mem := by
    have same := shift_pure.keepsMemory read
    rw [test] at same
    exact same.symm
  have readPC : read.pc = powerBase base + BitVec.ofNat 64 (site.offset + 8) := by
    have progress : (execute shiftWord read).pc = read.pc + 4#64 := rfl
    rw [test] at progress
    have checkedPC : (checkedBitFor e s i).pc = s.pc + 12#64 := rfl
    have plus : s.pc + 12#64 = (powerBase base + BitVec.ofNat 64 (site.offset + 8)) + 4#64 := by
      rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc]
    rw [checkedPC, plus] at progress
    exact (BitVec.add_right_inj 4#64).mp (by simpa only [BitVec.add_comm 4#64] using progress.symm)
  have shiftBytes : decodeAt powerImage (site.offset + 8) = some shiftWord := by cases site <;> decide +kernel
  have shiftFits : site.offset + 8 < 2 ^ 64 := by cases site <;> decide +kernel
  have shiftLive : (execute shiftWord read).status = .Running := (congrArg State.status test).trans shifted
  have step := pure_fetched shift_pure readPC shiftFits shiftBytes code readLive shiftLive
  rw [test] at step
  have testPC : (checkedBitFor e s i).pc = powerBase base + BitVec.ofNat 64 (site.offset + 12) := by
    change s.pc + 12#64 = _
    rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have testBytes : decodeAt powerImage (site.offset + 12) = some site.instruction := by cases site <;> decide +kernel
  have testFits : site.offset + 12 < 2 ^ 64 := by cases site <;> decide +kernel
  have testCode : (imageAt base .power).CodeLoaded (checkedBitFor e s i).mem := loaded
  have sameStatus : (execute site.instruction (checkedBitFor e s i)).status = s.status := by
    cases site <;> simp only [BitSite.instruction, scanBranch, roundBranch, test_bit_effect] <;> split <;> rfl
  have branch := pure_fetched site.pure testPC testFits testBytes testCode shifted (sameStatus.trans live)
  have start := replay_linked (imageAt := imageAt base) (routine := Image.power) firstSteps safe
  have observed : decodedEvents (examineBit ++ [site.instruction]) s =
      (readEvents ++ [instructionObservation shiftWord read]) ++ [instructionObservation site.instruction (checkedBitFor e s i)] := by
    rw [firstSteps.decoded_events]
    have e : decodedEvents (examineBit ++ [site.instruction]) s =
        (decodedEvents (examineBit.take 2) s ++ [instructionObservation shiftWord read]) ++
          [instructionObservation site.instruction (execute shiftWord read)] := rfl
    exact e.trans (congrArg (fun st => (decodedEvents (examineBit.take 2) s ++ [instructionObservation shiftWord read]) ++
      [instructionObservation site.instruction st]) test)
  exact ⟨observed.symm ▸ (start.append step).append branch, site.next_correct_for e s i range, site.pure.keepsMemory _, sameStatus⟩

theorem BitSite.path_trace (site : BitSite) {base : Word} {s : State} {i : Nat}
    (pc : s.pc = powerBase base + BitVec.ofNat 64 site.offset)
    (loaded : (imageAt base .power).CodeLoaded s.mem)
    (range : i < 256) (counter : s.readReg64 .x21 = BitVec.ofNat 64 i)
    (readable : s.mem.canRead (exponentAddress s i) 8 = true)
    (literal : s.mem.read64 (exponentAddress s i) = exponentWord (i / 64))
    (live : s.status = .Running) :
    let out := execute site.instruction (checkedBit s i)
    LinkedExecution (imageAt base) s (decodedEvents (examineBit ++ [site.instruction]) s) out ∧
      out.pc = site.next s.pc (inverseExponent.testBit i) ∧ out.mem = s.mem ∧ out.status = s.status :=
  site.path_trace_for inverseWords pc loaded range counter readable literal live

theorem BitSite.path (site : BitSite) {base : Word} {s : State} {i : Nat}
    (pc : s.pc = powerBase base + BitVec.ofNat 64 site.offset)
    (loaded : (imageAt base .power).CodeLoaded s.mem)
    (range : i < 256) (counter : s.readReg64 .x21 = BitVec.ofNat 64 i)
    (readable : s.mem.canRead (exponentAddress s i) 8 = true)
    (literal : s.mem.read64 (exponentAddress s i) = exponentWord (i / 64))
    (live : s.status = .Running) :
    let out := execute site.instruction (checkedBit s i)
    (∃ events, LinkedExecution (imageAt base) s events out) ∧
      out.pc = site.next s.pc (inverseExponent.testBit i) ∧ out.mem = s.mem ∧ out.status = s.status := by
  obtain ⟨walk, rest⟩ := site.path_trace pc loaded range counter readable literal live
  exact ⟨⟨_, walk⟩, rest⟩

end Crypto.Kzg.FrInverse.ARM64
