import Proofs.KzgShiftVals.ARMIterationValues

set_option autoImplicit false

namespace Crypto.Kzg.ShiftVals.ARM64

open Arm64
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.Poly1305.ARM64 (Replay)
open Crypto.AES128CTR.ARM64 (RegisterFrame nativeSaved decoded_register_frame)

theorem tested_memory (s : State) : (tested s).mem = s.mem := by
  rw [test_effect]
  rfl

theorem tested_stack (s : State) : (tested s).sp = s.sp := by
  rw [test_effect]
  rfl

theorem tested_live (s : State) : (tested s).status = s.status := by
  rw [test_effect]
  rfl

theorem tested_register (s : State) (r : Reg) : (tested s).readReg64 r = s.readReg64 r := by
  rw [test_effect]
  cases r <;> rfl

theorem tested_site {base : Word} {c : Invocation base} {s : State} {i : Nat} (loop : LoopAt c s i) :
    (tested s).pc = base + (if i < c.n then 80#64 else 156#64) := by
  have within : i < 2 ^ 64 := loop.range.trans_lt c.count_fits
  rw [test_effect, show ∀ (t : State) (value : Word), (t.setPC value).pc = value from fun _ _ => rfl,
    loop.count, loop.index, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt c.count_fits,
    Nat.mod_eq_of_lt within, loop.pc, BitVec.add_assoc]
  by_cases more : i < c.n
  · rw [if_neg (by omega : ¬ c.n ≤ i), if_pos more]
    rfl
  · rw [if_pos (by omega : c.n ≤ i), if_neg more]
    rfl

theorem test_linked {base : Word} {c : Invocation base} {s : State} {i : Nat} (loop : LoopAt c s i) :
    ∃ trace, trace.length = 2 ∧ LinkedExecution (imageAt base) s trace (tested s) := by
  have site : s.pc = base + BitVec.ofNat 64 72 := loop.pc
  have live := (tested_live s).trans loop.live
  obtain ⟨trace, replay, path⟩ := wrapper_fragment fragments_checked.2.2.1 site (loop.loaded .shift) live
  exact ⟨trace, replay.event_count.trans (by decide +kernel), path⟩

theorem value_setup_linked {base : Word} {s : State} (site : s.pc = base + 80#64)
    (loaded : (imageAt base .shift).CodeLoaded s.mem) (live : s.status = .Running) :
    ∃ trace, trace.length = 3 ∧ Replay (imageAt base .shift) s valueOperands trace (valueArguments s) ∧
      LinkedExecution (imageAt base) s trace (valueArguments s) := by
  have ready := value_arguments s
  obtain ⟨trace, replay, path⟩ := wrapper_fragment fragments_checked.2.2.2.1 site loaded (ready.status.trans live)
  exact ⟨trace, replay.event_count.trans (by decide +kernel), replay, path⟩

theorem power_setup_linked {base : Word} {s : State} (site : s.pc = base + 116#64)
    (loaded : (imageAt base .shift).CodeLoaded s.mem) (live : s.status = .Running) :
    ∃ trace, trace.length = 3 ∧ Replay (imageAt base .shift) s powerOperands trace (powerArguments s) ∧
      LinkedExecution (imageAt base) s trace (powerArguments s) := by
  have ready := power_arguments s
  obtain ⟨trace, replay, path⟩ := wrapper_fragment fragments_checked.2.2.2.2.2.2.1 site loaded (ready.status.trans live)
  exact ⟨trace, replay.event_count.trans (by decide +kernel), replay, path⟩

theorem advanced_site {base : Word} {s : State} (site : s.pc = base + 148#64) :
    (advanced s).pc = base + 72#64 := by
  rw [advance_effect]
  change s.pc - 76#64 = _
  rw [site, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

theorem advanced_index (s : State) : (advanced s).readReg64 .x22 = s.readReg64 .x22 + 1#64 := by
  rw [advance_effect]
  simp [State.readReg64, State.writeReg64, State.setPC, RegFile.read, RegFile.write]

theorem latch_linked {base : Word} {s : State} (site : s.pc = base + 148#64)
    (loaded : (imageAt base .shift).CodeLoaded s.mem) (live : s.status = .Running) :
    ∃ trace, trace.length = 2 ∧ LinkedExecution (imageAt base) s trace (advanced s) := by
  have nextLive : (advanced s).status = .Running := by rw [advance_effect]; exact live
  obtain ⟨trace, replay, path⟩ := wrapper_fragment fragments_checked.2.2.2.2.2.2.2.2.2.1 site loaded nextLive
  exact ⟨trace, replay.event_count.trans (by decide +kernel), path⟩

def loopRegisters (r : Nat) : Bool := decide (19 ≤ r ∧ r ≤ 22)

theorem value_setup_registers (s : State) : RegisterFrame loopRegisters s (valueArguments s) :=
  decoded_register_frame _ valueOperands s (by decide +kernel)

theorem power_setup_registers (s : State) : RegisterFrame loopRegisters s (powerArguments s) :=
  decoded_register_frame _ powerOperands s (by decide +kernel)

end Crypto.Kzg.ShiftVals.ARM64
