import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.RISCVBlocks
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.RISCVSail
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64

open Crypto.RISCV64 (CPU Reg Addr Instruction reg_advance reg_put pc_advance reg_zero)
open Crypto.X25519.Invert.RISCV64 (Op scalar)
open Crypto.Kzg.FrInverse.RISCV64 (run)

open Crypto.Baseline (BorrowScope CallAccess Authority)
open Crypto.RISCV64 (Access MemorySchedule BorrowAgreement memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.RISCV64.Linked (Loaded Replay Scheduled)
open Crypto.Keccak256 (byteLength)
open Crypto.X25519.Invert.RISCV64 (observations DataGrants)
open Crypto.HMACSHA256.RISCV64 (within_scope)
open Crypto.Poly1305.RISCV64 (CodeGrants)

abbrev Trace := List (List Access)
abbrev ReplayAt (base : Addr) := Replay (images base)
def Allowed (scope : BorrowScope) (es : Trace) :=
  ∀ e ∈ es, ∀ a ∈ e, CallAccess scope (memoryEvent a)

variable {s u : CPU} {base : BitVec 64} {scope : BorrowScope} {es : Trace}

namespace Block

def eval (block : Block) (s : CPU) := run block.code s
def trace (block : Block) (s : CPU) := observations block.code s

theorem trace_length (block : Block) (s : CPU) : (block.trace s).length = block.code.length := by
  unfold trace
  induction block.code generalizing s with
  | nil => rfl
  | cons i tail ih => simp only [observations,List.length_cons,ih]

theorem trace_bound (block : Block) (s : CPU) : (block.trace s).length ≤ 32 :=
  (block.trace_length s).le.trans block.bound

theorem replay (block : Block) (pc : s.pc = base + BitVec.ofNat 64 block.offset)
    (code : Loaded (images base) s.mem) (exec : CodeGrants riscvInstructions base s)
    (data : DataGrants block.code s) : ReplayAt base s (block.trace s) (block.eval s) :=
  straight block.checked pc code exec data

end Block

theorem schedule (env : MemorySchedule scope.protected) (tick : Nat)
    (code : Loaded (images base) s.mem) (place : ChunkCodePlacement riscvInstructions base s.mem)
    (held : ∀ j < byteLength riscvInstructions + 2, scope.protected (base + BitVec.ofNat 64 j))
    (ram : ∀ p, scope.protected p → RAMWindow p 1)
    (path : ReplayAt base s es u) (rights : Allowed scope es)
    {m : Machine} (board : ScalarBoard m) (view : StateAgrees m s) :
    ∃ n out, SailWrapper env tick m s es n out ∧ StateAgrees n out ∧
      SystemRegistersAgree m n ∧ BorrowAgreement scope.protected u out := by
  obtain ⟨out,ran,agreement⟩ := path.scheduled env tick (BorrowAgreement.refl _ _)
    (fun e seen a member => within_scope (rights e seen a member))
    (fun r j inside => held j (by cases r; change j < byteLength riscvInstructions at inside;omega))
  obtain ⟨n,actual,agreed,stable⟩ := scheduled_wrapper_sail ran code place held ram rights board view
  exact ⟨n,out,actual,agreed,stable,agreement⟩

#print axioms Block.replay
#print axioms Block.trace_bound
#print axioms schedule
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64
