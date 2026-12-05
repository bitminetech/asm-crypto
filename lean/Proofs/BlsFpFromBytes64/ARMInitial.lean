import Proofs.BlsFpFromBytes64.ARMLoad
import Proofs.BlsFpFromBytes64.ARMFragments

namespace Crypto.BlsFpFromBytes64.ARM64

open Arm64
open Crypto.Baseline Crypto.ARM64.Imported Crypto.ARM64.Linked
open Crypto.Poly1305.ARM64 (Replay run_append fragment_replay checkStraightLine_permitted)
open Crypto.BlsFpNeg.ARM64 (readWords)

def initialized (s : State) : State := runDecoded loadInput (captured s)

structure Initialized (s t : State) : Prop where
  pointers : Pointers s t
  memory : t.mem = loadingMemory s 12
  pc : t.pc = s.pc + 116#64
  live : t.status = s.status

theorem initialized_facts {base : Word} (c : Invocation base) :
    Initialized c.cpu (initialized c.cpu) := by
  have shape : loadInput = pairs 4 ++ clearUpper := by decide +kernel
  rw [initialized, shape, run_append]
  have prep := pairs_load c 4 (by decide)
  let s := runDecoded (pairs 4) (captured c.cpu)
  have w0 : s.mem.canWrite (s.sp + 64#64) 8 = true := by
    rw [prep.pointers.localStack]
    exact load_write c prep 64 (by decide)
  have w1 : s.mem.canWrite (s.sp + 72#64) 8 = true := by
    rw [prep.pointers.localStack]
    exact load_write c prep 72 (by decide)
  have w2 : s.mem.canWrite (s.sp + 80#64) 8 = true := by
    rw [prep.pointers.localStack]
    exact load_write c prep 80 (by decide)
  have w3 : s.mem.canWrite (s.sp + 88#64) 8 = true := by
    rw [prep.pointers.localStack]
    exact load_write c prep 88 (by decide)
  rw [zero_effect s w0 w1 w2 w3]
  refine ⟨⟨?_, ?_, prep.pointers.localStack⟩, ?_, ?_, prep.live⟩
  · simpa [zeroed, State.setMem, State.setPC, State.readReg64, State.writeReg64, RegFile.read, RegFile.write,
      Reg.x12, Reg.x20] using prep.pointers.input
  · simpa [zeroed, State.setMem, State.setPC, State.readReg64, State.writeReg64, RegFile.read, RegFile.write,
      Reg.x12, Reg.x19] using prep.pointers.result
  · change zeroedMemory s = _
    unfold zeroedMemory
    rw [prep.memory, prep.pointers.localStack]
    rfl
  · change s.pc + 12#64 = _
    rw [prep.pc, BitVec.add_assoc]
    rfl

theorem initialized_operands {base : Word} (c : Invocation base) :
    readWords (initialized c.cpu).mem (low c.cpu).base = lowWords c.cpu.mem (input c.cpu).base ∧
      readWords (initialized c.cpu).mem (high c.cpu).base = highWords c.cpu.mem (input c.cpu).base := by
  rw [(initialized_facts c).memory]
  exact ⟨loading_low _, loading_high _⟩

def InitTrace (base : Word) (s : State) (events : List InstructionObservation) : Prop :=
  ∃ first last, Replay (imageAt base .wrapper) s capture first (captured s) ∧
    Replay (imageAt base .wrapper) (captured s) loadInput last (initialized s) ∧ events = first ++ last

theorem initialized_path {base : Word} (c : Invocation base) :
    ∃ events, LinkedExecution (imageAt base) c.cpu events (initialized c.cpu) ∧ InitTrace base c.cpu events := by
  have entry := capture_effect c
  have entryPC : c.cpu.pc = base + BitVec.ofNat 64 0 := by simpa using c.pc
  have entryLive := entry.live.trans c.live
  obtain ⟨_, captureRun⟩ := fragment_replay wrapper_fragments.1 entryPC (c.loaded .wrapper) entryLive
  have entryAllowed := checkStraightLine_permitted wrapper_fragments.1
  have loaded := captureRun.keeps_code entryAllowed (c.loaded .wrapper)
  have nextPC : (captured c.cpu).pc = base + BitVec.ofNat 64 40 := by rw [entry.pc, c.pc]
  have nextLive := (initialized_facts c).live.trans c.live
  obtain ⟨_, loadRun⟩ := fragment_replay wrapper_fragments.2.1 nextPC loaded nextLive
  have loadAllowed := checkStraightLine_permitted wrapper_fragments.2.1
  have first := replay_linked (imageAt := imageAt base) (routine := Image.wrapper) captureRun entryAllowed
  have last := replay_linked (imageAt := imageAt base) (routine := Image.wrapper) loadRun loadAllowed
  exact ⟨_, first.append last, ⟨_, _, captureRun, loadRun, rfl⟩⟩

end Crypto.BlsFpFromBytes64.ARM64
