import Proofs.BlsSkToPk.ARMCompressReady
import Proofs.BlsSkToPk.ARMRestore

namespace Crypto.BlsSkToPk.ARM64
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation runDecoded caller_region_read)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256.ARM64 (frameMem savedRegister writeWords_word)
open Crypto.BlsG1Uncompress.ARM64 (word_of_same_cells setupEvents)
open Crypto.BlsFp2Inverse.ARM64 (keeps_read)
open Crypto.BlsFpNeg.ARM64 (readWords)
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

structure Post (s : State) (m : Arm64.Memory) : Prop where
  value : ∀ bytes, reference (key s) = some bytes → (readWords m (output s).base).bytes = bytes
  failure : status (key s) ≠ 0#64 → ∀ p, (output s).Contains p → m.cells p = s.mem.cells p
  frame : ∀ p, ¬(layoutAt s).area.Contains p → ¬(output s).Contains p → m.cells p = s.mem.cells p

structure Result (s out : State) : Prop where
  status : out.readReg64 .x0 = BlsSkToPk.status (key s)
  post : Post s out.mem
  pc : out.pc = s.readReg64 .lr
  stackRestored : out.sp = s.sp
  live : out.status = .Running
  saved : ∀ i : Fin 12, out.readReg64 (savedRegister i.val) = s.readReg64 (savedRegister i.val)

structure Exit (base : Address) (s t : State) : Prop where
  pc : t.pc = base+184#64
  stack : t.sp = (layoutAt s).low
  live : t.status = .Running
  value : t.readReg64 .x0 = status (key s)
  post : Post s t.mem
  saved : ∀ p, (layoutAt s).savedArea.Contains p → t.mem.cells p = (launch base s).mem.cells p

variable {base : Address} {s t x : State}

def exitTrace (base : Address) (s : State) :=
  returnEvents (base+184#64) (layoutAt s).low (s.readReg64 .lr)

theorem finish {e} (r : Resources base s) (path : LinkedExecution (imageAt base) s e t)
    (h : Exit base s t) :
    LinkedExecution (imageAt base) s (e ++ exitTrace base s) (returned t) ∧ Result s (returned t) := by
  have fit : 2272+96 ≤ (layoutAt s).bytes := by change _ ≤ 2368;decide
  have v : (layoutAt s).savedArea.Valid := r.good.extent _ _ fit
  have start : (layoutAt s).savedArea.base = s.sp - 96#64 := by rw [r.good.saved_eq];rfl
  have fits (i : Fin 12) : 8 * i.val + 8 ≤ (layoutAt s).savedArea.bytes := by
    change 8 * i.val + 8 ≤ 96
    have := i.isLt
    omega
  have saved (i : Fin 12) :
      t.mem.read64 (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) = s.readReg64 (savedRegister i.val) := by
    have eq := word_of_same_cells _ v _ (fits i) h.saved
    have first := launch_effect base s r.pc r.aligned r.frameAligned r.writable
    rw [start,first.memory] at eq
    rw [eq,frameMem]
    exact writeWords_word _ _ _ _ _ i.isLt (by decide)
  have read (i : Fin 12) :
      t.mem.canRead (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    rw [← start]
    exact keeps_read path _ _ (caller_region_read _ _ v
      (fun p hit => r.stackRead p (r.good.inside _ _ fit p hit)) _ _ (fits i))
  have z := finish_effect s t h.stack r.aligned h.live read saved
  have last := segment fragments.2.2.2.2.2.2.2.2.2.2.2.2 h.pc (path.keeps_code r.loaded) z.live
  rw [z.events,h.pc,h.stack] at last
  exact ⟨path.append last,z.value.trans h.value,by rw [z.memory];exact h.post,z.pc,z.stack,z.live,z.saved⟩

theorem rejected (r : Resources base s) (h : Selected base s t) (bad : accepted (key s) = false) :
    Exit base s t := by
  have first := launch_effect base s r.pc r.aligned r.frameAligned r.writable
  have mem := h.memory.failure bad
  have outside p (away : ¬(layoutAt s).area.Contains p) : t.mem.cells p = s.mem.cells p := by
    rw [mem];exact first.outside r.good p away
  refine ⟨by rw [h.pc,destination,bad];rfl,h.stack,h.live,h.result,⟨?_,?_,?_⟩,?_⟩
  · intro bytes eq
    rw [rejected_result bad] at eq
    cases eq
  · exact fun _ p hit => outside p (fun x => r.outputSeparate p hit (.inr x))
  · exact fun p x _ => outside p x
  · intro p _
    rw [mem]

end Crypto.BlsSkToPk.ARM64
