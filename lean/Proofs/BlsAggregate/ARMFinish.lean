import Proofs.BlsG1Uncompress.ARMLocalMemory
import Proofs.BlsAggregate.ARMResources

namespace Crypto.BlsAggregate.ARM64
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation runDecoded caller_region_read caller_region_write)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256.ARM64 (frameMem savedRegister writeWords_word decodedEvents)
open Crypto.BlsG1Uncompress.ARM64 (word_of_same_cells)
open Crypto.BlsFp2Inverse.ARM64 (keeps_read keeps_write)
set_option maxRecDepth 23000
set_option maxHeartbeats 3600000

structure SerialResult (s out : State) : Prop where
  status : out.readReg64 .x0 = BlsAggregate.status (entries s)
  post : Post (layoutAt s) (output s) (entries s) s.mem out.mem
  pc : out.pc = s.readReg64 .lr
  stackRestored : out.sp = s.sp
  live : out.status = .Running
  saved : ∀ i : Fin 12, out.readReg64 (savedRegister i.val) = s.readReg64 (savedRegister i.val)

variable {s t : State}

def exitTrace (s : State) := returnEvents (s.pc+276#64) (s.sp-960#64) (s.readReg64 .lr)

theorem finish {e} (r : Resources s) (path : LinkedExecution (imageAt s.pc) s e t)
    (h : Exit s t) :
    LinkedExecution (imageAt s.pc) s (e ++ exitTrace s) (returned t) ∧ SerialResult s (returned t) := by
  have fit : 3456+96 ≤ (layoutAt s).bytes := by change _ ≤ 3552;decide
  have v : (layoutAt s).savedArea.Valid := r.placed.good.extent _ _ fit
  have start : (layoutAt s).savedArea.base = s.sp - 96#64 := by rw [r.placed.good.saved_eq];rfl
  have fits (i : Fin 12) : 8 * i.val + 8 ≤ (layoutAt s).savedArea.bytes := by
    change 8 * i.val + 8 ≤ 96
    have := i.isLt
    omega
  have saved (i : Fin 12) :
      t.mem.read64 (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) = s.readReg64 (savedRegister i.val) := by
    have eq := word_of_same_cells _ v _ (fits i) h.result.savedEq
    rw [start] at eq
    rw [eq,savedMemory,frameMem]
    exact writeWords_word _ _ _ _ _ i.isLt (by decide)
  have read (i : Fin 12) :
      t.mem.canRead (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    rw [← start]
    exact keeps_read path _ _ (caller_region_read _ _ v
      (fun p hit => r.readStack p (r.placed.good.inside _ _ fit p hit)) _ _ (fits i))
  have z := finish_effect s t h.stack r.stackAligned h.live read saved
  have last := segment (ops := restore) (off := 276) (by decide +kernel) h.pc (path.keeps_code r.code) z.live
  have sp : t.sp = s.sp - 960#64 := h.stack
  rw [z.events,h.pc,sp] at last
  exact ⟨path.append last,z.value.trans h.result.statusEq,by rw [z.memory];exact h.result.post,z.pc,z.stack,z.live,z.saved⟩

#print axioms finish

end Crypto.BlsAggregate.ARM64
