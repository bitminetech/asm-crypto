import Proofs.BlsEthFastAggregateVerify.RISCVPublish

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 20000000

namespace Crypto.BlsEthFastAggregateVerify.RISCV64.Empty

open Crypto.AES128CTR.RISCV64 (Op)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)
open Crypto.Poly1305.RISCV64 (scalar)
open Crypto.RISCV64 (CPU Addr Width reg_put reg_advance reg_zero pc_put pc_advance)

open Crypto.BlsG2Uncompress.RISCV64 (tailValue)
open Stages (insn)

open Crypto.RISCV64 (Access)
open Crypto.AES128CTR.RISCV64 (observations DataGrants)

def blockLog (pc sig out : Addr) : List (List Access) :=
  [[.fetch (pc+0) 4,.read (sig+0) .byte],
   [.fetch (pc+4) 4],
   [.fetch (pc+8) 4,.read (sig+0) .word],
   [.fetch (pc+12) 4],
   [.fetch (pc+16) 4,.read (sig+4) .word],
   [.fetch (pc+20) 4],
   [.fetch (pc+24) 4],
   [.fetch (pc+28) 4,.read (sig+8) .double],
   [.fetch (pc+32) 4],
   [.fetch (pc+36) 4,.read (sig+16) .double],
   [.fetch (pc+40) 4],
   [.fetch (pc+44) 4,.read (sig+24) .double],
   [.fetch (pc+48) 4],
   [.fetch (pc+52) 4,.read (sig+32) .double],
   [.fetch (pc+56) 4],
   [.fetch (pc+60) 4,.read (sig+40) .double],
   [.fetch (pc+64) 4],
   [.fetch (pc+68) 4,.read (sig+48) .double],
   [.fetch (pc+72) 4],
   [.fetch (pc+76) 4,.read (sig+56) .double],
   [.fetch (pc+80) 4],
   [.fetch (pc+84) 4,.read (sig+64) .double],
   [.fetch (pc+88) 4],
   [.fetch (pc+92) 4,.read (sig+72) .double],
   [.fetch (pc+96) 4],
   [.fetch (pc+100) 4,.read (sig+80) .double],
   [.fetch (pc+104) 4],
   [.fetch (pc+108) 4,.read (sig+88) .double],
   [.fetch (pc+112) 4],
   [.fetch (pc+116) 4],
   [.fetch (pc+120) 4],
   [.fetch (pc+124) 4,.write out .double]]

theorem block_events (s : CPU) :
    observations blockOps s = blockLog s.pc (s.reg 12#5) (s.reg 14#5) := by
  simp (config := {decide := true}) [blockLog,blockOps,prefixOps,tailScan,foldWord,firstBytes,publish,
    observations,insn,scalar,Op.accesses,Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.accesses,Crypto.HMACSHA256.RISCV64.Op.accesses,Crypto.RISCV64.Op.accesses,
    Op.step,Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,reg_put,pc_put,pc_advance,
    reg_advance,BitVec.add_assoc]

theorem block_access (s : CPU)
    (rd : ∀ (i : Nat) (w : Width), i + w.bytes ≤ 96 → i % w.bytes = 0 →
      (Access.read (s.reg 12#5 + BitVec.ofNat 64 i) w).permitted s.mem = true)
    (wr : (Access.write (s.reg 14#5) .double).permitted s.mem = true) : DataGrants blockOps s := by
  apply Wrapper.data_from_rows
  intro row here a hit
  rw [block_events] at here
  simp only [blockLog,List.mem_cons,List.not_mem_nil,or_false] at here
  rcases here with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [List.drop_succ_cons,List.drop_zero,List.mem_singleton,List.not_mem_nil] at hit
  all_goals subst a
  · exact rd 0 .byte (by decide) (by decide)
  · exact rd 0 .word (by decide) (by decide)
  · exact rd 4 .word (by decide) (by decide)
  · exact rd 8 .double (by decide) (by decide)
  · exact rd 16 .double (by decide) (by decide)
  · exact rd 24 .double (by decide) (by decide)
  · exact rd 32 .double (by decide) (by decide)
  · exact rd 40 .double (by decide) (by decide)
  · exact rd 48 .double (by decide) (by decide)
  · exact rd 56 .double (by decide) (by decide)
  · exact rd 64 .double (by decide) (by decide)
  · exact rd 72 .double (by decide) (by decide)
  · exact rd 80 .double (by decide) (by decide)
  · exact rd 88 .double (by decide) (by decide)
  · exact wr

#print axioms block_events
#print axioms block_access

end Crypto.BlsEthFastAggregateVerify.RISCV64.Empty
