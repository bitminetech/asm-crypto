import Proofs.HKDFSHA256.RISCV64ExpandOutputCode
import Proofs.HKDFSHA256.RISCV64ExpandDigest
import Proofs.HKDFSHA256.OutputMemory

namespace Crypto.HKDFSHA256.RISCV64

open Crypto.RISCV64 Crypto.Baseline Crypto.Reference
open Crypto.HMACSHA256 (regionSlice)
open Crypto.HMACSHA256.RISCV64 (routineAddress ProgramExecution runOpsEvents)

set_option maxRecDepth 8192
set_option maxHeartbeats 4700000

structure OutputSetup (base : Addr) (b : ExpandBuffers) (s ready out : CPU) (length iteration : Nat)
    (events : List (List Access)) : Prop where
  pc : out.pc = routineAddress base expand + 0x198#64
  source : out.reg 30#5 = localStack s + 64#64
  destination : out.reg 29#5 = (blockOutputSlice b length iteration).base
  count : out.reg 6#5 = BitVec.ofNat 64 (min (length - 32 * iteration) 32)
  memory : out.mem = ready.mem
  kept : ∀ r : Reg, r ≠ 5 → r ≠ 6 → r ≠ 29 → r ≠ 30 → out.reg r = ready.reg r
  shape : events = (runOpsEvents amountCode ready ++
    (if length - 32 * iteration < 32 then [] else runOpsEvents capAmountCode (amountState ready))) ++
    runOpsEvents outputAddressesCode
      (if length - 32 * iteration < 32 then amountState ready else capAmount (amountState ready))

theorem ExpandCall.setup_output {base s b prk info length iteration head ready events}
    (c : ExpandCall base s b prk info length) (room : ExpandRoom b info length)
    (prior : ProgramExecution base s events ready) (inv : LoopInvariant base b s head prk info length iteration)
    (d : DigestReady base b s head ready prk info length iteration) (more : iteration < hkdfBlockCount length) :
    ∃ out obs, ProgramExecution base ready obs out ∧ obs.length ≤ 6 ∧
      OutputSetup base b s ready out length iteration obs := by
  let stage := amountState ready
  let small := length - 32 * iteration < 32
  let capped := if small then stage else capAmount stage
  let out := outputAddresses capped
  have bound : length ≤ 8160 := room.lengthBound
  have hasRoom := (hkdfMoreBlocks length iteration).mpr more
  have n := (d.kept ⟨2, by decide⟩).trans inv.lengthValue
  have emitted := (d.kept ⟨5, by decide⟩).trans inv.produced
  have output := (d.kept ⟨6, by decide⟩).trans inv.outputPtr
  have diff : ready.reg 21#5 - ready.reg 24#5 = BitVec.ofNat 64 (length - 32 * iteration) := by
    rw [show ready.reg 21#5 = BitVec.ofNat 64 length from n, show ready.reg 24#5 = BitVec.ofNat 64 (32 * iteration) from emitted]
    exact BitVec.ofNat_sub_ofNat_of_le length (32 * iteration) (by omega) hasRoom.le
  have diffNat : (ready.reg 21#5 - ready.reg 24#5).toNat = length - 32 * iteration := by
    rw [diff, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have run := amount_fetched base ready d.pc (c.code.preserved prior)
  have atStage : stage.pc = routineAddress base expand + (if small then 0x190#64 else 0x18e#64) := by
    change ready.pc + BitVec.ofNat 64 (if (ready.reg 21#5 - ready.reg 24#5).toNat < 32 then 14 else 12) = _
    rw [diffNat, d.pc, BitVec.add_assoc]
    unfold small
    split <;> rfl
  have capRun : ProgramExecution base stage (if small then [] else runOpsEvents capAmountCode stage) capped := by
    by_cases h : small
    · simpa only [capped, h, if_true] using ProgramExecution.nil (base := base) stage
    · have atCap : stage.pc = routineAddress base expand + 0x18e#64 := by
        simpa only [h, if_false] using atStage
      simpa only [capped, h, if_false] using cap_amount_fetched base stage atCap (c.code.preserved (prior.append run))
  have atOut : capped.pc = routineAddress base expand + 0x190#64 := by
    by_cases h : small
    · simpa only [capped, h, if_true] using atStage
    · simp only [capped, h, if_false, capAmount, pc_advance, pc_put, atStage, BitVec.add_assoc]
      rfl
  have assembled := run.append capRun
  have args := output_addresses_fetched base capped atOut (c.code.preserved (prior.append assembled))
  have stable (r : Reg) (no5 : r ≠ 5) (no6 : r ≠ 6) : capped.reg r = ready.reg r := by
    by_cases z : r = 0
    · subst r
      rw [reg_zero, reg_zero]
    · by_cases h : small <;>
        simp only [capped, h, if_true, if_false, capAmount, stage, amountState, reg_advance, reg_put,
          if_neg z, if_neg no5, if_neg no6]
  have pc : out.pc = routineAddress base expand + 0x198#64 := by
    change capped.pc + 8#64 = _
    rw [atOut, BitVec.add_assoc]
    rfl
  have keep (r : Reg) (no5 : r ≠ 5) (no6 : r ≠ 6) (no29 : r ≠ 29) (no30 : r ≠ 30) :
      out.reg r = ready.reg r := by
    by_cases z : r = 0
    · subst r
      rw [reg_zero, reg_zero]
    · simpa only [out, outputAddresses, reg_advance, reg_put, if_neg z, if_neg no29, if_neg no30] using stable r no5 no6
  have memory : out.mem = ready.mem := by
    change capped.mem = _
    by_cases h : small <;> simp only [capped, h, if_true, if_false, capAmount, stage, amountState, memory_advance, memory_put]
  refine ⟨out, _, assembled.append args, ?_, ⟨pc, ?_, ?_, ?_, memory, keep, rfl⟩⟩
  · rw [List.length_append, List.length_append]
    have start : (runOpsEvents amountCode ready).length = 3 := rfl
    have stop : (runOpsEvents outputAddressesCode capped).length = 2 := rfl
    rw [start, stop]
    split
    · decide
    · change 3 + 1 + 2 ≤ 6
      decide
  · rw [show out.reg 30#5 = capped.reg 2#5 + 64#64 from by
      simp (config := {decide := true}) only [out, outputAddresses, reg_advance, reg_put, if_true, if_false]]
    rw [stable 2#5 (by decide) (by decide), d.sp]
  · rw [show out.reg 29#5 = capped.reg 25#5 + capped.reg 24#5 from by
      simp (config := {decide := true}) only [out, outputAddresses, reg_advance, reg_put, if_true, if_false]]
    rw [stable 25#5 (by decide) (by decide), stable 24#5 (by decide) (by decide)]
    rw [show ready.reg 25#5 = b.output.base + 24#64 from output,
      show ready.reg 24#5 = BitVec.ofNat 64 (32 * iteration) from emitted]
    simp only [blockOutputSlice, regionSlice, BitVec.ofNat_add, BitVec.add_assoc]
  · rw [show out.reg 6#5 = capped.reg 6#5 from by
      simp (config := {decide := true}) only [out, outputAddresses, reg_advance, reg_put, if_true, if_false]]
    by_cases h : small
    · have yes : length - 32 * iteration ≤ 32 := (show length - 32 * iteration < 32 from h).le
      rw [Nat.min_eq_left yes]
      simpa (config := {decide := true}) only [capped, h, if_true, stage, amountState, reg_advance, reg_put, if_false, if_true] using diff
    · have no : 32 ≤ length - 32 * iteration := Nat.le_of_not_gt h
      rw [Nat.min_eq_right no]
      simp (config := {decide := true}) only [capped, h, if_false, capAmount, stage, amountState,
        reg_advance, reg_put, if_true]

end Crypto.HKDFSHA256.RISCV64
