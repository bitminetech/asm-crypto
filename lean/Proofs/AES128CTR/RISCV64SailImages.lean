import Proofs.AES128CTR.RISCV64SailLinked
import Proofs.RISCV64.Generated.SailAES128CTRCtrDecode
import Proofs.RISCV64.Generated.SailAES128CTRExpandDecode
import Proofs.RISCV64.Generated.SailAES128CTRCtrxorDecode
import Proofs.RISCV64.Generated.SailAES128CTREncrypt4Decode
import Proofs.RISCV64.Generated.SailAES128CTRBitsliceDecode
import Proofs.RISCV64.Generated.SailAES128CTRSboxDecode
import Proofs.RISCV64.Generated.SailAES128CTRMixDecode

namespace Crypto.AES128CTR.RISCV64

open Crypto.RISCV64 (Addr CPU memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.Baseline (BorrowScope CallAccess)

theorem ctr_certificates : CtrCerts := by
  intro m r i profile inside
  cases r
  case wrapper =>
    apply aes128ctrctrDecodeAtStarts m profile
    rw [← Option.some.inj aes128ctrctrDecodeStartsComplete]
    exact List.mem_range.mpr inside
  case expand =>
    apply aes128ctrexpandDecodeAtStarts m profile
    rw [← Option.some.inj aes128ctrexpandDecodeStartsComplete]
    exact List.mem_range.mpr inside
  case xor =>
    apply aes128ctrctrxorDecodeAtStarts m profile
    rw [← Option.some.inj aes128ctrctrxorDecodeStartsComplete]
    exact List.mem_range.mpr inside
  case encrypt =>
    apply aes128ctrencrypt4DecodeAtStarts m profile
    rw [← Option.some.inj aes128ctrencrypt4DecodeStartsComplete]
    exact List.mem_range.mpr inside
  case bitslice =>
    apply aes128ctrbitsliceDecodeAtStarts m profile
    rw [← Option.some.inj aes128ctrbitsliceDecodeStartsComplete]
    exact List.mem_range.mpr inside
  case sbox =>
    apply aes128ctrsboxDecodeAtStarts m profile
    rw [← Option.some.inj aes128ctrsboxDecodeStartsComplete]
    exact List.mem_range.mpr inside
  case mix =>
    apply aes128ctrmixDecodeAtStarts m profile
    rw [← Option.some.inj aes128ctrmixDecodeStartsComplete]
    exact List.mem_range.mpr inside

def CtrBoard.Execution {base : Addr} {s : CPU} {scope : BorrowScope}
    (platform : CtrBoard base s scope) (env : CtrEnvironment scope)
    (events : List (List Crypto.RISCV64.Access)) (out : CPU) : Prop :=
  ∃ final, CtrSailRun env.schedule 0 platform.machine s events final out ∧ StateAgrees final out

theorem CtrBoard.execute {base : Addr} {s out : CPU} {scope : BorrowScope} {env : CtrEnvironment scope}
    {events : List (List Crypto.RISCV64.Access)} (platform : CtrBoard base s scope)
    (code : CtrCodeLoaded base s.mem) (run : CtrScheduledRun base env.schedule 0 s events out)
    (held : ∀ p, codeBytes base p → scope.protected p)
    (rights : ∀ e ∈ events, ∀ a ∈ e, CallAccess scope (memoryEvent a)) :
    platform.Execution env events out :=
  scheduled_transfer run code (fun r => ⟨platform.image r,platform.fetch r,ctr_chunks_packed r⟩)
    held platform.ram rights ctr_certificates platform.board platform.state

/-- The scheduled Sail execution also preserves all registers outside the integer
    and PC projection, including the floating-point register file. -/
def CtrBoard.SystemExecution {base : Addr} {s : CPU} {scope : BorrowScope}
    (platform : CtrBoard base s scope) (env : CtrEnvironment scope)
    (events : List (List Crypto.RISCV64.Access)) (out : CPU) : Prop :=
  ∃ final, CtrSailRun env.schedule 0 platform.machine s events final out ∧ StateAgrees final out ∧
    SystemRegistersAgree platform.machine final

theorem CtrBoard.execute_preserves_system {base : Addr} {s out : CPU} {scope : BorrowScope}
    {env : CtrEnvironment scope} {events : List (List Crypto.RISCV64.Access)}
    (platform : CtrBoard base s scope)
    (code : CtrCodeLoaded base s.mem) (run : CtrScheduledRun base env.schedule 0 s events out)
    (held : ∀ p, codeBytes base p → scope.protected p)
    (rights : ∀ e ∈ events, ∀ a ∈ e, CallAccess scope (memoryEvent a)) :
    platform.SystemExecution env events out :=
  scheduled_transfer_preserves_system run code (fun r => ⟨platform.image r, platform.fetch r, ctr_chunks_packed r⟩)
    held platform.ram rights ctr_certificates platform.board platform.state

end Crypto.AES128CTR.RISCV64
