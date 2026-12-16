import Proofs.KzgQuotientInDomain.RISCVInvert

set_option autoImplicit false
namespace Crypto.Kzg.QuotientInDomain.RISCV64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open Crypto.RISCV64 (CPU Access)
open Crypto.RISCV64.Linked (Replay Loaded)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.FrMul (riscvInstructions riscvFetchSuffix)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

open Crypto.Kzg.BatchInverse (disjoint_part)

open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.BatchInverse (FieldCall residue)

open Crypto.Kzg.BatchInverse (slot scalar_same)

open Crypto.X25519.Invert.RISCV64 (Op observations execute scalar)
open Crypto.RISCV64.Linked (fragment_replay)
open Crypto.HMACSHA256.ARM64 (writeWords)

open Crypto.X25519.Invert.RISCV64 (DataGrants)
open Crypto.ARM64.Imported (canWrite_write64)

theorem clear_grants (s : CPU)
    (w : ∀ j < 4, (Access.write (s.reg 9#5 + BitVec.ofNat 64 (8*j)) .double).permitted s.mem = true) :
    DataGrants clear s := by
  rw [clear_bytes]
  simp (config := {decide := true}) [clearOps,Crypto.RISCV64.Width.store,Op.accesses,Op.step,scalar,Crypto.Poly1305.RISCV64.scalar,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Op.accesses,CPU.put,CPU.advance,CPU.reg,CPU.write,DataGrants,Access.permitted,canWrite_write64]
  simpa (config := {decide := true}) [CPU.reg,Access.permitted] using And.intro (w 0 (by decide)) (And.intro (w 1 (by decide))
    (And.intro (w 2 (by decide)) (w 3 (by decide))))

theorem clear_public (s t : CPU) (pc : s.pc = t.pc) (dst : s.reg 9#5 = t.reg 9#5) :
    observations clear s = observations clear t ∧ (observations clear s).length ≤ 6 := by
  rw [clear_bytes]
  simp (config := {decide := true}) [CPU.reg] at dst
  simp (config := {decide := true}) [clearOps,Crypto.RISCV64.Width.store,Op.accesses,Op.step,scalar,Crypto.Poly1305.RISCV64.scalar,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Op.accesses,CPU.put,CPU.advance,CPU.reg,CPU.write,observations,pc,dst]

variable {c d : Context} {s t u v : CPU} {k : Site} {i : Nat} {op : Field} {x y : Fr}

def clearEvents (s : CPU) := observations clear s
def reset (s : CPU) := execute clear s

theorem reset_trace (h : Running c s) (g : Running d t) (same : Public c d)
    (pc : s.pc = t.pc) : clearEvents s = clearEvents t ∧ (clearEvents s).length ≤ 6 := by
  have out : s.reg 9#5 = t.reg 9#5 :=
    h.regs.dest.trans ((congrArg Request.result same.req).trans g.regs.dest.symm)
  exact clear_public s t pc out

theorem reset_path (r : Running c s) (pc : s.pc = link c.base .batch) :
    c.Path s (clearEvents s) (reset s) := by
  have a := r.active.ready

  refine embed_main (fragment_replay (fragment _ _ _ fragments.clearOK) pc a.main a.exec (clear_grants s ?_))
  rw [r.regs.dest]
  have atDest : (request c.entry).result = c.req.dest.base := rfl
  rw [atDest]
  exact a.writable a.layout.result.toBlock fun _ hp => .inr (.inr hp)

end Crypto.Kzg.QuotientInDomain.RISCV64
