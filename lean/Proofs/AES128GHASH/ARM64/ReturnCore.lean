import Proofs.AES128GHASH.ARM64.Control
import Proofs.ChaCha20.KernelBV
import Proofs.HMACSHA256.ARM64Memory

namespace AES128GHASH.ARM64

open Crypto.ARM64.Imported (runDecoded)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_word writeWords_outside)
open Crypto.Poly1305.ARM64 (run_append Replay fragment_replay checkStraightLine_permitted)

private theorem rev_rev (a : BitVec 64) : Arm64.rev64 (Arm64.rev64 a) = a := by
  unfold Arm64.rev64
  bv_kernel

def resultWords (s : Arm64.State) (i : Nat) : BitVec 64 :=
  Arm64.rev64 (if i = 0 then (rolling s).high else (rolling s).low)

theorem return_value (s : Arm64.State) (grant : writePair s (s.readReg64 .x0)) :
    let out := runDecoded returnCode s
    limbsAt out.mem (s.readReg64 .x0) = rolling s ∧
    (∀ p, 16 ≤ (p - s.readReg64 .x0).toNat → out.mem.cells p = s.mem.cells p) := by
  obtain ⟨mem, _, _, _⟩ := return_effect s grant
  have wrote : (runDecoded returnCode s).mem = writeWords s.mem (s.readReg64 .x0) (resultWords s) 2 := by
    rw [mem]
    simp only [writeWords, resultWords, Nat.reduceMul, BitVec.add_zero, if_true, Nat.one_ne_zero, if_false]
  refine ⟨?_, ?_⟩
  · rw [wrote]
    have first := writeWords_word s.mem (s.readReg64 .x0) (resultWords s) 2 0 (by decide) (by decide)
    have second := writeWords_word s.mem (s.readReg64 .x0) (resultWords s) 2 1 (by decide) (by decide)
    change (writeWords s.mem (s.readReg64 .x0) (resultWords s) 2).read64 (s.readReg64 .x0 + 0#64) = _ at first
    change (writeWords s.mem (s.readReg64 .x0) (resultWords s) 2).read64 (s.readReg64 .x0 + 8#64) = _ at second
    rw [BitVec.add_zero] at first
    unfold limbsAt
    rw [first, second]
    simp [resultWords, rev_rev]
  · intro p outside
    rw [wrote]
    exact writeWords_outside _ _ _ 2 p outside

def finishCode := emptyGate ++ returnCode
def finish (s : Arm64.State) := runDecoded returnCode (runDecoded emptyGate s)

theorem finish_replay {base : BitVec 64} (s : Arm64.State) (pc : s.pc = base + 0x20#64)
    (live : s.status = .Running) (loaded : (image base).CodeLoaded s.mem)
    (zero : count s = 0#64) (writable : writePair s (s.readReg64 .x0)) :
    ∃ observed, Replay (image base) s finishCode observed (finish s) ∧
      observed.length = 6 ∧ limbsAt (finish s).mem (s.readReg64 .x0) = rolling s ∧
      (finish s).pc = s.readReg64 .lr ∧ (finish s).sp = s.sp + 16#64 ∧
      ∀ p, 16 ≤ (p - s.readReg64 .x0).toNat → (finish s).mem.cells p = s.mem.cells p := by
  let tagged := runDecoded emptyGate s
  have jump : tagged = s.setPC (s.pc + 0xa0#64) := by
    unfold tagged
    rw [empty_gate_effect, if_pos (show s.readReg64 .x3 = 0#64 from zero)]
  have running : tagged.status = .Running := by rw [jump]; exact live
  have addr : tagged.pc = base + 0xc0#64 := by
    rw [jump, show (s.setPC (s.pc + 0xa0#64)).pc = _ from rfl, pc, BitVec.add_assoc]
    rfl
  obtain ⟨first, branch⟩ := fragment_replay outer_code_bound.2.1 pc loaded running
  have allowed : writePair tagged (tagged.readReg64 .x0) := by rw [jump]; exact writable
  have resultRegister : tagged.readReg64 .x0 = s.readReg64 .x0 := by rw [jump]; rfl
  have sameMemory : tagged.mem = s.mem := by rw [jump]; rfl
  have sameStack : tagged.sp = s.sp := by rw [jump]; rfl
  have sameValue : rolling tagged = rolling s := by rw [jump]; rfl
  have sameReturn : tagged.readReg64 .lr = s.readReg64 .lr := by rw [jump]; rfl
  obtain ⟨output, frame⟩ := return_value tagged allowed
  obtain ⟨_, restored, done, ret⟩ := return_effect tagged allowed
  obtain ⟨tail, retSteps⟩ := fragment_replay outer_code_bound.2.2.2.2.2 addr
    (branch.keeps_code (checkStraightLine_permitted outer_code_bound.2.1) loaded) (done.trans running)
  have path : Replay (image base) s finishCode (first ++ tail) (finish s) := branch.append retSteps
  rw [resultRegister] at output frame
  exact ⟨_, path, path.event_count.trans (by rfl), output.trans sameValue,
    ret.trans sameReturn, restored.trans (congrArg (· + 16#64) sameStack),
    fun p outside => (frame p outside).trans (congrArg (fun m : Arm64.Memory => m.cells p) sameMemory)⟩

#print axioms finish_replay
end AES128GHASH.ARM64
