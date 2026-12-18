import Proofs.BlsG1Uncompress.RISCVCallerImage
import Proofs.BlsG2Decode.RISCVAmbient

set_option maxRecDepth 22000
set_option maxHeartbeats 6000000

namespace Crypto.BlsG2Decode.RISCV64

open Crypto.RISCV64 (CPU Addr Access MemorySchedule BorrowAgreement memoryEvent)
open Crypto.RISCV64.SailPort (Machine ScalarBoard StateAgrees SystemRegistersAgree ScheduledCode)
open Crypto.Baseline (BorrowScope CallAccess Region)
open Crypto.BlsG2Decode.Image (riscvInstructions)
open Crypto.BlsFp6Mul.RISCV64 (view view_mem)
open Crypto.BlsG1Uncompress.RISCV64 (read_region write_region)
open Crypto.Poly1305.RISCV64 (savedOffset reservedStack savedBase PublicFlow)
open Crypto.HMACSHA256.RISCV64 (frameSlot frameSlots)
open Crypto.AES128CTR.RISCV64 (Op DataGrants observations runDecoded public_fragment)
open Crypto.P256.ModAdd.RISCV64.Linked (checkFragment)
open Crypto.BlsFp12Conjugate (slice slice_inside slice_valid)

theorem stack_write_view {base : Addr} {s t : CPU}
    (w : ∀ p, (fullStack s).Contains p → t.mem.canWrite p 1 = true) :
    ∀ p, (fullStack s).Contains p → (view (scopeAt base s) t).mem.canWrite p 1 = true :=
  fun p h => BlsG1Uncompress.RISCV64.view_write_byte (Or.inl h) (w p h)

theorem stack_read_view {base : Addr} {s t : CPU}
    (r : ∀ p, (fullStack s).Contains p → t.mem.canRead p 1 = true) :
    ∀ p, (fullStack s).Contains p → (view (scopeAt base s) t).mem.canRead p 1 = true :=
  fun p h => BlsG1Uncompress.RISCV64.view_read_byte (Or.inr (Or.inl h)) (r p h)

theorem retire_parser_launch {base : Addr} {s : CPU} {env : MemorySchedule (scopeAt base s).protected}
    {machine : Machine} {tick : Nat} (pc : s.pc = base) (h : Resources base s)
    (board : ScalarBoard machine) (state : StateAgrees machine s) :
    ∃ final entered, Tracked env tick machine s (observations parserLaunch s) final entered ∧
      StateAgrees final entered ∧ SystemRegistersAgree machine final ∧
      BorrowAgreement (scopeAt base s).protected (runDecoded parserLaunch s) entered ∧
      ∀ e ∈ observations parserLaunch s, ∀ a ∈ e, CallAccess (scopeAt base s) (memoryEvent a) := by
  have align : base.toNat % 2 = 0 := by have := h.aligned; omega
  exact retire_ambient_fragment launch_fragments.1 (by simpa using pc) align
    (h.wrapperAt env (fun _ _ => rfl))
    (parser_launch_grants s (launch_write h.memory h.memory.writeStack))
    (parser_launch_grants _ (launch_write (s := s) h.memory (stack_write_view (base := base) h.memory.writeStack)))
    (parser_launch_public rfl rfl) h.ram board state

#print axioms stack_write_view
#print axioms stack_read_view
#print axioms retire_parser_launch

end Crypto.BlsG2Decode.RISCV64
