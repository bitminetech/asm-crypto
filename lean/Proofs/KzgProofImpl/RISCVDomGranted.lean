import Proofs.KzgProofImpl.RISCVGranted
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

open Crypto.Kzg.Domain.Qualified.RISCV64 (table frame StaticMap Invocation)
theorem Transit.domain_actual (a : Transit c .domain s u es)
    (r : Reached j fs u v m mem)
    (aligned : (Edge.link c.base .domain).toNat % 2 = 0)
    (im : StaticMap (Edge.receiver c.base .domain) {u with mem := mem}) :
    Invocation (Edge.receiver c.base .domain) {u with mem := mem} := by
  have h := a.push.active.ready
  have l := h.layout
  have root (p) (pin : (table u).Contains p) : c.req.scratch.Contains p :=
    l.valid.roots_inside _ (a.table_eq ▸ pin)
  have stack (p) (pin : (frame u).Contains p) := l.child p (a.domain_child.inside p pin)
  have apart : (frame u).Disjoint (table u) :=
    fun p hit => l.apart p (.inr (.inl (root p hit.2))) (stack p hit.1)
  have align : (u.reg 10#5).toNat % 8 = 0 := by rw [a.domain_request];exact l.aligned.scratch
  have valid : (table u).Valid := a.table_eq.symm ▸ l.valid.roots
  have sz := l.good.low_room
  have room : 592 ≤ (u.reg 2#5).toNat := by
    rw [a.push.stack];exact Nat.le_trans (by change 592 ≤ 1616;decide) sz
  have stackAlign : (u.reg 2#5).toNat % 16 = 0 := a.push.stack.symm ▸ l.stack
  exact {
    pc := a.push.pc
    wrapperAlign := im.wrapperAlign
    enoughStack := room
    stackAlign := stackAlign
    returnAlign := by change (u.reg 1#5).toNat % 2 = 0; rw [a.push.ret];exact aligned
    tableAlign := align
    rootsAlign := im.rootsAlign
    inputAlign := im.inputAlign
    orderAlign := im.orderAlign
    strideAlign := im.strideAlign
    rootOrder := im.rootOrder
    reverseOrder := im.reverseOrder
    reverseStride := im.reverseStride
    tableValid := valid
    codeValid := im.codeValid
    reversalValid := im.reversalValid
    rootCodeValid := im.rootCodeValid
    poolValid := im.poolValid
    stackTable := apart
    stackFixed := im.stackFixed
    tableFixed := im.tableFixed
    stackRead := fun p hp => (r.held.read p (.inr (.inl (stack p hp)))).trans (h.read p (.inr (stack p hp)))
    stackWrite := fun p hp => (r.held.write p (.inl (stack p hp))).trans (h.write p (.inl (stack p hp)))
    tableRead := fun p hp => (r.held.read p (.inr (.inr (.inl (root p hp))))).trans (h.read p (.inl (.inr (.inl (root p hp)))))
    tableWrite := fun p hp => (r.held.write p (.inr (.inl (root p hp)))).trans (h.write p (.inr (.inl (root p hp))))
    poolRead := im.poolRead
    wrapperBytes := im.wrapperBytes
    reversalBytes := im.reversalBytes
    rootsBytes := im.rootsBytes
    wrapperExec := im.wrapperExec
    reversalExec := im.reversalExec
    rootExec := im.rootExec
    exponentBytes := im.exponentBytes
    tableOne := im.tableOne
    powerOne := im.powerOne
    radix := im.radix
    modulus := im.modulus
    inverse := im.inverse
  }


theorem Transit.domImage (a : Transit c .domain s u es) (r : Reached j fs u v m mem) (im : ImageFacts j) :
    DomainImage j {u with mem := mem} :=
  im.domain {u with mem := mem} a.push.pc a.push.stack a.domain_request r.held.actual

def Transit.domainCall (a : Transit c .domain s u es)
    (r : Reached j fs u v m mem) (im : ImageFacts j) : Call (domBase c) :=
  ⟨{u with mem := mem},a.domain_actual r im.aligned (a.domImage r im).installed⟩

theorem Transit.domainMap (a : Transit c .domain s u es)
    (r : Reached j fs u v m mem) (im : ImageFacts j) :
    RegionMap j (Domain.Qualified.RISCV64.scope (domBase c) (a.domainCall r im).cpu) := by
  have l := a.push.active.ready.layout
  have own (p) (hp : (frame u).Contains p ∨ (table u).Contains p) : j.area.exclusive p := by
    rw [a.table_eq] at hp
    exact hp.elim (fun x => .inl (l.child p (a.domain_child.inside p x)))
      (fun x => .inr (.inl (l.valid.roots_inside p x)))
  exact ⟨fun p hp => hp.elim ((a.domImage r im).shared p) (fun x => .inr (own p x)),own⟩

def Transit.domainEnv (a : Transit c .domain s u es) (r : Reached j fs u v m mem) (im : ImageFacts j) :
    Domain.Qualified.RISCV64.Environment (domBase c) (a.domainCall r im).cpu :=
  let h := a.domImage r im
  let sub := a.domainMap r im
  ⟨sub.shift fs.length,fun i => j.event (fs.length + i),sub.permitted fs.length,m,
    j.board.of_system r.system,r.state,h.parent,h.reversal,h.roots,fun p hp => j.ram p (sub.cover p hp)⟩

end Crypto.Kzg.ProofImpl.RISCV64
