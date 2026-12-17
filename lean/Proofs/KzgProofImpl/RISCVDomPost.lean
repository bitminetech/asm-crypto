import Proofs.KzgProofImpl.RISCVDomGranted
namespace Crypto.Kzg.ProofImpl.RISCV64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open Crypto.RISCV64 (CPU Access)
open Crypto.RISCV64.Linked (Replay Loaded)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.FrMul (riscvInstructions riscvFetchSuffix)

set_option maxRecDepth 18000
set_option maxHeartbeats 6800000

open Crypto.Kzg.BatchInverse (disjoint_part)

open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.BatchInverse (FieldCall residue)

open Crypto.Kzg.BatchInverse (slot scalar_same)

open Crypto.X25519.Invert.RISCV64 (Op observations execute scalar)
open Crypto.RISCV64.Linked (fragment_replay)
variable {c d : Context} {s t u v : CPU} {k : Site} {i : Nat} {op : Field} {x y : Fr}


set_option linter.unusedSimpArgs false
open Crypto.ARM64.Imported (caller_region_write caller_region_contains_offset)

open Crypto.RISCV64 (Addr MemorySchedule memoryEvent BorrowAgreement)
open Crypto.RISCV64.SailPort
open Crypto.RISCV64.Linked (Loaded Replay)
open Crypto.BlsFp6Mul.RISCV64 (restricted_scope restrictMem restrictPerm view_mem view_register restricted_read64 restricted_read restricted_write)
open Crypto.BlsG1Mul.Standard.RISCV64 (restore_replay)
open Crypto.HMACSHA256.RISCV64 (within_scope)
open Crypto.Kzg.Evaluate.RISCV64 (restrictedCPU owned_cells)
open Crypto.Kzg.Evaluate.RISCV64.DomainSerial (Flags)
open Crypto.Keccak256 (byteLength)
open Crypto.ARM64.Imported (canExec_cells_eq)
variable {es fs gs : List (List Access)} {m n : Machine} {mem : Arm64.Memory} {a : Edge}

variable {j : Session c} {k' : Session d} {b : BorrowScope} {base : Addr}
open Crypto.Kzg.Domain.Qualified.RISCV64 (Call)

open Crypto.Kzg.QuotientInDomain (Generated)
open Crypto.KzgBitReversal (address_in_arena)

theorem Transit.domain_progress (a : Transit c .domain s u fs)
    (r : Reached j es u v m mem) (im : ImageFacts j)
    (run : Domain.Qualified.RISCV64.Scheduled (a.domainCall r im) (a.domainEnv r im) gs t) :
    ∃ w, Progress j (es ++ gs) w ∧ DomainDone c s w := by
  have l := a.push.active.ready.layout
  have sub := a.domainMap r im
  let scope := Domain.Qualified.RISCV64.scope (domBase c) u
  let w := shadow j scope v t
  have out (p : Addr) (hp : j.area.protected p) (no : ¬scope.exclusive p) :
      t.mem.cells p = mem.cells p :=
    QuotientInDomain.RISCV64.DomainSerial.frame run p (fun k y => (j.schedule.preserves (es.length + k) y p hp).symm) no
  have flags (p : Addr) (hp : j.area.protected p) : Flags p mem t.mem :=
    Evaluate.RISCV64.DomainSerial.flags run p (fun k y => (j.schedule.preserves (es.length + k) y p hp).symm)
  have frame := a.domain_frame (t := w) (fun p no => r.held.outside no)
  have stable := frame.keep l (fun p x => .inl (l.valid.roots_inside p x))
  obtain ⟨res,ok⟩ := run.safe
  have ret : ChildReturn u w :=
    ⟨res.link,res.stack,res.saved 2,res.saved 3,res.saved 4,res.saved 5,res.saved 6,res.saved 7,
      res.saved 8,res.saved 9,res.saved 10⟩
  obtain ⟨fin,path,state,sys⟩ := QuotientInDomain.RISCV64.DomainSerial.finish run
  have hist : History j (es ++ gs) fin t :=
    .domain (a.domainCall r im) (a.domainEnv r im) r.path sub rfl rfl path
  refine ⟨w,r.next sub out hist (sub.allowed ok) state sys
    (res.fixedRegisters _ (by decide)) (res.fixedRegisters _ (by decide)),
    a.domain_done ret ?_ frame (r.held.active sub a.push.active flags stable)⟩
  have roots : c.req.roots.base = u.reg 10#5 := by rw [← a.table_eq];rfl
  intro i q
  have hp := address_in_arena (base := c.req.roots.base) (bits := 12) (stride := 32) l.valid.roots i q
  have pin : (Domain.Qualified.RISCV64.table u).Contains (Crypto.KzgBitReversal.address c.req.roots.base i q) := by rw [a.table_eq];exact hp
  have val : Generated c.req.roots (view t) := by
    intro i q
    rw [roots];exact res.value i q
  have cell : w.mem.cells (Crypto.KzgBitReversal.address c.req.roots.base i q) =
      t.mem.cells (Crypto.KzgBitReversal.address c.req.roots.base i q) := by
    exact sub.inside (.inr pin)
  simpa only [Arm64.Memory.read8,view,cell] using val i q

#print axioms Transit.domain_progress

end Crypto.Kzg.ProofImpl.RISCV64
