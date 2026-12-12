import Proofs.KzgValidateG1.ARMAdmission
import Proofs.HMACSHA256.ARM64FrameTrace

set_option maxRecDepth 18000
set_option maxHeartbeats 6000000

namespace Crypto.KzgValidateG1.ARM64

open Arm64 (State)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256 (regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.ARM64 (frameMem savedRegister restoreState restoreRegs return_code
  restored_register restore_code_events frameReturnEvents writeWords_word)
open Crypto.BlsG1Uncompress.ARM64 (word_of_same_cells)
open Crypto.BlsFp2Inverse.ARM64 (keeps_read)

def finishOffset (infinity : Bool) : Nat := if infinity then 208 else 248

structure Returned (s t u : State) : Prop where
  stack : u.sp = s.sp
  pc : u.pc = s.readReg64 .lr
  status : u.status = .Running
  value : u.readReg64 .x0 = t.readReg64 .x0
  saved : ∀ i : Fin 12, u.readReg64 (savedRegister i.val) = s.readReg64 (savedRegister i.val)
  memory : u.mem = t.mem

theorem restore {base : Address} {s t : State} {events : List InstructionObservation}
    (r : Resources base s) (execution : LinkedExecution (imageAt base) s events t)
    (infinity : Bool) (site : t.pc = base + BitVec.ofNat 64 (finishOffset infinity))
    (placed : t.sp = s.sp - 96#64) (tLive : t.status = .Running)
    (stable : ∀ p, (saved s).Contains p → t.mem.cells p = (frameMem s 96#64).cells p) :
    ∃ u, LinkedExecution (imageAt base) t
      (frameReturnEvents (base + BitVec.ofNat 64 (finishOffset infinity))
        (s.sp - 96#64) 96#64 (s.readReg64 .lr)) u ∧ Returned s t u := by
  have valid := stack_valid r.stackSpace
  have fits : 2640 + 96 ≤ 2736 := by decide
  have savedValid : (saved s).Valid := regionSlice_valid _ _ _ valid fits
  have words (i : Fin 12) :
      t.mem.read64 (t.sp + BitVec.ofNat 64 (8 * i.val)) = s.readReg64 (savedRegister i.val) := by
    have bound : 8 * i.val + 8 ≤ (saved s).bytes := by
      have bounded := i.isLt
      change 8 * i.val + 8 ≤ 96
      omega
    have word := word_of_same_cells (saved s) savedValid (8 * i.val) bound stable
    rw [saved_address, ← placed] at word
    rw [word, placed, frameMem]
    exact writeWords_word _ _ _ _ _ i.isLt (by decide)
  have readable (i : Fin 12) :
      t.mem.canRead (t.sp + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    rw [placed, ← saved_address]
    apply caller_region_read _ _ savedValid
    · intro p held
      exact keeps_read execution _ _ (r.stackRead p (regionSlice_inside _ _ _ valid fits p held))
    · have bounded := i.isLt
      change 8 * i.val + 8 ≤ 96
      omega
  have aligned : t.spAligned = true := by
    rw [State.spAligned, placed,
      BlsG1Double.ARM64.aligned_sub _ 96#64 (beq_iff_eq.mp r.parser.alignedStack) (by decide)]
    rfl
  let u := runDecoded finish t
  have executed : u = restoreState t 96#64 := return_code _ _ aligned readable
  have uLive : u.status = .Running := by rw [executed]; exact tLive
  have trace : Crypto.HMACSHA256.ARM64.decodedEvents finish t =
      frameReturnEvents (base + BitVec.ofNat 64 (finishOffset infinity))
        (s.sp - 96#64) 96#64 (s.readReg64 .lr) := by
    change Crypto.HMACSHA256.ARM64.decodedEvents (Crypto.HMACSHA256.ARM64.restoreCode 96#64) t = _
    rw [restore_code_events _ _ aligned readable, site,
      show t.mem.read64 (t.sp + 8#64) = s.readReg64 .lr from words ⟨1, by decide⟩, placed]
  have shape : Crypto.Poly1305.ARM64.checkStraightLine wrapper (finishOffset infinity) finish = true := by
    cases infinity
    · exact fragments.2.2.2.2.2.2.2
    · exact fragments.2.2.2.2.1
  have run := segment shape site (execution.keeps_code r.outerImage) uLive
  rw [trace] at run
  refine ⟨u,run,⟨?_, ?_, uLive, ?_, ?_, ?_⟩⟩
  · rw [executed]
    change t.sp + 96#64 = s.sp
    rw [placed]
    bv_omega
  · rw [executed]
    exact words ⟨1, by decide⟩
  · rw [executed]
    simp (config := {decide := true}) [restoreState, restoreRegs, State.setPC, State.writeReg64,
      State.readReg64, Arm64.RegFile.write, Arm64.RegFile.read]
  · intro i
    rw [executed, restored_register]
    exact words i
  · rw [executed]
    rfl

end Crypto.KzgValidateG1.ARM64
