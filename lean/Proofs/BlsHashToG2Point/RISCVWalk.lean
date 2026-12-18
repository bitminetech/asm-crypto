import Proofs.BlsHashToG2Point.RISCVRetain
import Proofs.BlsHashToG2Point.RISCVWorker
import Proofs.BlsHashToG2Point.RISCVContinue

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsHashToG2Point.RISCV64.Stages

open Crypto.RISCV64 (CPU Addr Access BorrowAgreement MemorySchedule memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.Baseline (Address BorrowScope CallAccess)
open Crypto.BlsClearCofactor.RISCV64 (Included Permits Trace Ambient)
open Crypto.BlsG2Uncompress.RISCV64 (Walk TextImage linked_stable)
variable {s t u a b entry : CPU} {sc small : BorrowScope} {base top : Addr}
  {e f : Trace} {tick : Nat} {m n : Machine} {ctx : Ambient sc}

theorem wrapper_walk (run : Replay base s e t) (ready : ReadyToBranch base s)
    (exec : s.mem.canExec base (Crypto.Keccak256.byteLength riscvInstructions + 2) = true) :
    Walk s e t := by
  refine .scalar (base := base) ⟨ready.loaded.bytes,exec⟩ wrapper_sail ?_
  clear ready exec
  induction run with
  | nil => exact .nil _
  | @step a b op tail fetch grant _ ih => exact .step (op := op) fetch grant ih

theorem field_walk (run : BlsFpFromBytes64.RISCV64.Path entry s e t)
    (images : ∀ i : BlsFpFromBytes64.RISCV64.Image, TextImage i.bytes (i.addr entry) s) :
    Walk s e t := by
  induction run with
  | nil => exact .nil _
  | segment i front _ ih =>
    exact .append (.scalar (images i) i.verified front) (ih (fun j => (images j).advance (linked_stable front)))

theorem add_walk (run : BlsG2Add.RISCV64.Path entry s e t)
    (images : ∀ i : BlsG2Add.RISCV64.Image, TextImage i.bytes (i.addr entry) s) :
    Walk s e t := by
  induction run with
  | nil => exact .nil _
  | segment i front _ ih =>
    exact .append (.scalar (images i) i.verified front) (ih (fun j => (images j).advance (linked_stable front)))

theorem convert_walk {l : Layout} {k : Fin 4} (h : Convert.Setup l k base s)
    (run : Convert.Run (Convert.caller h) e t) : Walk s e t := by
  apply field_walk run.path
  intro i
  have here : i.addr s = i.address base := congrArg (fun p => i.address p) h.pc
  change TextImage i.bytes (i.addr s) s
  rw [here]
  exact ⟨h.loaded i,h.executable i⟩

theorem sum_walk {l : Layout} (h : AddCall.Setup l base s)
    (run : AddCall.Run h e t) : Walk s e t := by
  apply add_walk run.path
  exact fun i => ⟨h.placed.image i,h.placed.exec i⟩

#print axioms wrapper_walk
#print axioms field_walk
#print axioms add_walk
#print axioms convert_walk
#print axioms sum_walk

end Crypto.BlsHashToG2Point.RISCV64.Stages
