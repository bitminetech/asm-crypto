import Proofs.KzgProofImpl.X86DomGranted
namespace Crypto.Kzg.ProofImpl.X86_64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open X86
open Crypto.X86_64 (byteView Event)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)

set_option maxRecDepth 18000
set_option maxHeartbeats 6800000

open Crypto.Kzg.BatchInverse (disjoint_part)

open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.BatchInverse (FieldCall residue)

open Crypto.Kzg.BatchInverse (slot scalar_same)

open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (DataGrants step_add_operand)
open Crypto.X86_64 (DataByte)
variable {c d : Context} {s t u v : Cpu} {k : Site} {i : Nat} {op : Field} {x y : Fr}


set_option linter.unusedSimpArgs false
open Crypto.ARM64.Imported (caller_region_write caller_region_contains_offset)
open Crypto.Kzg.BatchInverse.X86_64 (WriteWord)
open Crypto.X86_64 (Environment ReportedAccess byteView_read64)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.Kzg.Domain.Qualified.X86_64 (shifted)
open Crypto.Kzg.Evaluate.X86_64 (same_cells)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
variable {es fs gs : List Event} {m n : Mem} {a : Edge}



open Crypto.Kzg.Domain.Qualified.X86_64 (Call StaticMap Invocation table frame incoming)
open Crypto.Kzg.FrPow.X86_64 (abiPlatform)
variable {j : Session c} {k' : Session d}

open Crypto.Kzg.QuotientInDomain (Generated)
open Crypto.KzgBitReversal (address_in_arena)
open Crypto.Kzg.QuotientInDomain.X86_64.DomainSerial (frame)

theorem Transit.domain_progress (a : Transit c .domain s u fs)
    (r : Reached j es u m) (im : ImageFacts j)
    (run : Domain.Qualified.X86_64.Scheduled (a.domainCall r im)
      ((a.domainMap r im).shift es.length) gs t) :
    Progress j (es ++ gs) (overlay j u t) ∧ DomainDone c s (overlay j u t) := by
  have l := a.push.active.ready.layout
  have sub := a.domainMap r im
  have out (p : Val) (hp : j.area.protected p) (no : ¬(domScope c u).exclusive p) :
      t.mem.read p = m.read p :=
    QuotientInDomain.X86_64.DomainSerial.frame run p (fun k v => j.env.keeps (es.length + k) v p hp) no
  have frame := a.domain_frame (t := overlay j u t) (overlay_frame r.held sub out)
  have stable := frame.keep l (fun p x => .inl (l.valid.roots_inside p x))
  have link := r.held.link l a.push.stack
  obtain ⟨res,ok⟩ := run.safe
  have z := domain_returns res
  have ret : ChildReturn u (overlay j u t) :=
    ⟨res.link.trans link,res.stack,res.live,res.saved 0,res.saved 1,res.saved 2,res.saved 3,res.saved 4,res.saved 5⟩
  refine ⟨r.next (.domain _ r.path sub run) (sub.allowed ok) res.platform stable,
    a.domain_done ret ?_ frame (a.push.active.resume_overlay stable)⟩
  have roots : c.req.roots.base = u.regs.get .rdi := by rw [← a.table_eq];rfl
  intro i q
  have hp := address_in_arena (base := c.req.roots.base) (bits := 12) (stride := 32) l.valid.roots i q
  have cell := same_cells (overlay_in j u t _ (.inr (.inr (.inl (l.valid.roots_inside _ hp)))))
  have val : Generated c.req.roots (view t) := by
    intro i q
    rw [roots];exact res.value i q
  simpa only [Arm64.Memory.read8,view,cell] using val i q

#print axioms Transit.domain_progress

end Crypto.Kzg.ProofImpl.X86_64
