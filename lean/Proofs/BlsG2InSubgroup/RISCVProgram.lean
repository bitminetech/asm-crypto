import Proofs.BlsClearCofactor.RISCVPsiFrame
import Proofs.BlsG2InSubgroup.RISCVSailTransfer

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 7500000

namespace Crypto.BlsG2InSubgroup.RISCV64
export Crypto.BlsClearCofactor.RISCV64 (Permits Fixed Included Ambient extend resume_entry
  schedule_byte aes_byte product_byte wrapper_byte power_byte inverse_byte fp2_byte affine_byte multiply_byte psi_byte)

open Crypto.RISCV64 (CPU Reg Addr Access)
open Crypto.X25519.Invert.RISCV64 (Op scalar execute observations DataGrants)
open Crypto.BlsG2InSubgroupImage
open Crypto.Baseline (Region)
open Crypto.HMACSHA256.ARM64 (writeWords read64_eq_of_cells writeWords_word writeWords_outside)
open Crypto.HMACSHA256.RISCV64 (FrameSlot frameSlot frameSlots)

open Crypto.RISCV64 (MemorySchedule memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.Baseline (BorrowScope CallAccess)
open Crypto.RISCV64 (BorrowAgreement)
open Crypto.RISCV64.Linked (Loaded Replay Scheduled)
open Crypto.Keccak256 (byteLength)

variable {scope : BorrowScope} {p : Addr} {P : Addr → Prop}
  {env : MemorySchedule P} {tick : Nat} {m m' : Machine}
  {s t : CPU} {e f : Trace} {base : Addr}

variable {entry u v a b : CPU} {ctx : Ambient scope} {last : Machine}

structure Program (scope : BorrowScope) (entry : CPU) (s : CPU) : Prop where
  code : Loaded (linkedAt entry) s.mem
  place : ∀ r, ChunkCodePlacement ((linkedAt entry).bytes r) ((linkedAt entry).address r) s.mem
  held : ∀ p, codeBytes entry p → scope.protected p

theorem Program.lift (pr : Program scope entry s)
    (agree : ∀ p, codeBytes entry p → s.mem.cells p = t.mem.cells p) :
    Program scope entry t := by
  have cells (r : FullImage) (i : Nat) (hi : i < byteLength ((linkedAt entry).bytes r)+2) :=
    agree _ ⟨r,i,hi,rfl⟩
  refine ⟨⟨?_,?_⟩,?_,pr.held⟩
  · intro r i hi
    exact (congrArg UInt8.ofBitVec (Crypto.ARM64.Imported.read8_of_cell _ (cells r i (by omega)).symm)).trans
      (pr.code.bytes r i hi)
  · intro r i hi
    have h := cells r i (by omega)
    simpa only [Arm64.Memory.perm, ← h] using pr.code.readOnly r i hi
  · intro r
    exact ⟨(pr.place r).window,(Crypto.ARM64.Imported.canExec_cells_eq _ _ _ _ (cells r)).symm.trans
      (pr.place r).executable,(pr.place r).packed⟩

structure Live (scope : BorrowScope) (m : Machine) (s actual : CPU) : Prop where
  board : ScalarBoard m
  state : StateAgrees m actual
  agree : BorrowAgreement scope.protected s actual

theorem walk (ctx : Ambient scope) (tick : Nat) (pr : Program scope entry s)
    (run : Replay (linkedAt entry) s e t) (rights : Permits scope e)
    (now : Live scope m s a) :
    ∃ n b, Scheduled (linkedAt entry) ctx.schedule tick a e b ∧
      SailRun ctx.schedule tick m a e n b ∧ Live scope n t b ∧ SystemRegistersAgree m n := by
  have physical := pr.lift (t := a) (fun p h => now.agree.memory p (pr.held p h))
  obtain ⟨out,run',same⟩ := run.scheduled ctx.schedule tick now.agree
    (fun row hr x hx => Crypto.HMACSHA256.RISCV64.within_scope (rights row hr x hx))
    (fun r i hi => pr.held _ ⟨r,i,Nat.lt_of_lt_of_le hi (Nat.le_add_right _ 2),rfl⟩)
  obtain ⟨n,sail,view,regs⟩ := scheduled_transfer_preserves_system entry run' physical.code
    physical.place pr.held ctx.ram rights now.board now.state
  exact ⟨n,out,run',sail,⟨now.board.of_system regs,view,same⟩,regs⟩

#print axioms walk
end Crypto.BlsG2InSubgroup.RISCV64
