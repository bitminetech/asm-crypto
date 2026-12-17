import Proofs.KzgProofImpl.RISCVReach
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
open Crypto.Kzg.BatchInverse (Scratch)
open Crypto.HMACSHA256 (stackRegion)

structure EvaluateImage (j : Session c) (cpu : CPU) : Prop where
  installed : Evaluate.RISCV64.Installed (evalCtx cpu)
  shared : ∀ p, (Evaluate.RISCV64.sc cpu).shared p → j.area.protected p
  separate : ∀ p, (Evaluate.RISCV64.sc cpu).exclusive p → ¬(Evaluate.RISCV64.sc cpu).shared p
  code : Loaded (Evaluate.RISCV64.images cpu.pc) cpu.mem
  place : ∀ r : Evaluate.RISCV64.Piece, ChunkCodePlacement ((Evaluate.RISCV64.images cpu.pc).bytes r) ((Evaluate.RISCV64.images cpu.pc).address r) cpu.mem
  image : Evaluate.RISCV64.DomainImage ⟨cpu⟩
  domainPlace : ChunkCodePlacement Domain.Qualified.riscvInstructions (Evaluate.RISCV64.Context.mk cpu).domain cpu.mem
  reversalPlace : ChunkCodePlacement Crypto.KzgBitReversal.riscvInstructions
    (Domain.Qualified.RISCV64.reversalBase (Evaluate.RISCV64.Context.mk cpu).domain) cpu.mem
  rootsPlace : ∀ r : RootsOfUnity.Qualified.RISCV64.Routine,
    ChunkCodePlacement r.bytes (r.address (Domain.Qualified.RISCV64.rootsBase (Evaluate.RISCV64.Context.mk cpu).domain)) cpu.mem


structure QuotientInDomainImage (j : Session c) (cpu : CPU) : Prop where
  installed : QuotientInDomain.RISCV64.Installed (hitCtx cpu)
  shared : ∀ p, (QuotientInDomain.RISCV64.sc cpu).shared p → j.area.protected p
  separate : ∀ p, (QuotientInDomain.RISCV64.sc cpu).exclusive p → ¬(QuotientInDomain.RISCV64.sc cpu).shared p
  code : Loaded (QuotientInDomain.RISCV64.images cpu.pc) cpu.mem
  place : ∀ r : QuotientInDomain.RISCV64.Piece, ChunkCodePlacement ((QuotientInDomain.RISCV64.images cpu.pc).bytes r) ((QuotientInDomain.RISCV64.images cpu.pc).address r) cpu.mem
  image : QuotientInDomain.RISCV64.DomainImage ⟨cpu⟩
  domainPlace : ChunkCodePlacement Domain.Qualified.riscvInstructions (QuotientInDomain.RISCV64.Context.mk cpu).domain cpu.mem
  reversalPlace : ChunkCodePlacement Crypto.KzgBitReversal.riscvInstructions
    (Domain.Qualified.RISCV64.reversalBase (QuotientInDomain.RISCV64.Context.mk cpu).domain) cpu.mem
  rootsPlace : ∀ r : RootsOfUnity.Qualified.RISCV64.Routine,
    ChunkCodePlacement r.bytes (r.address (Domain.Qualified.RISCV64.rootsBase (QuotientInDomain.RISCV64.Context.mk cpu).domain)) cpu.mem


abbrev domBase (c : Context) := Edge.receiver c.base .domain

structure DomainImage (j : Session c) (cpu : CPU) : Prop where
  installed : StaticMap (domBase c) cpu
  shared : ∀ p, (Domain.Qualified.RISCV64.scope (domBase c) cpu).shared p → j.area.protected p
  parent : ChunkCodePlacement Domain.Qualified.riscvInstructions (domBase c) cpu.mem
  reversal : ChunkCodePlacement Crypto.KzgBitReversal.riscvInstructions
    (Domain.Qualified.RISCV64.reversalBase (domBase c)) cpu.mem
  roots : ∀ r : RootsOfUnity.Qualified.RISCV64.Routine,
    ChunkCodePlacement r.bytes (r.address (Domain.Qualified.RISCV64.rootsBase (domBase c))) cpu.mem

structure ImageFacts (j : Session c) : Prop where
  ret : ∀ k, Edge.link c.base k &&& ~~~(1#64) = Edge.link c.base k
  aligned : (Edge.link c.base .domain).toNat % 2 = 0
  domain : ∀ u : CPU, u.pc = domBase c → u.reg 2#5 = c.frame.low →
    u.reg 10#5 = c.req.work → LoadedROM j u.mem → DomainImage j u
  eval : ∀ (u : CPU), u.pc = Edge.receiver c.base .evaluate → u.reg 2#5 = c.frame.low →
    Evaluate.RISCV64.request u = c.req.eval → LoadedROM j u.mem → EvaluateImage j u
  hit : ∀ (u : CPU) (i : Nat), i < 4096 → u.pc = Edge.receiver c.base .hit → u.reg 2#5 = c.frame.low →
    QuotientInDomain.RISCV64.request u = (c.req.hit i) → LoadedROM j u.mem → QuotientInDomainImage j u

theorem Transit.eval_installed (a : Transit c .evaluate s u es)
    (r : Reached j fs u v m mem) (im : ImageFacts j) : EvaluateImage j {u with mem := mem} :=
  im.eval {u with mem := mem} a.push.pc a.push.stack a.evaluate_request r.held.actual

theorem Transit.eval_map (a : Transit c .evaluate s u es)
    (r : Reached j fs u v m mem) (im : ImageFacts j) :
    RegionMap j (Evaluate.RISCV64.sc {u with mem := mem}) := by
  have own := a.eval_own (j := j)
  have sh := (a.eval_installed r im).shared
  exact ⟨fun p hp => hp.elim (sh p) (fun x => .inr (own p x)),own⟩

noncomputable def Transit.eval_call (a : Transit c .evaluate s u es)
    (r : Reached j fs u v m mem) (im : ImageFacts j)
    (valid : c.req.eval.Canonical (view s)) : Evaluate.RISCV64.Caller (Edge.receiver c.base .evaluate) :=
  let facts := a.eval_installed r im
  let sub := a.eval_map r im
  ⟨{u with mem := mem},m,a.push.pc,a.eval_actual r valid (im.ret _) facts.installed,
    facts.separate,facts.code,facts.place,fun p hp => j.ram p (sub.cover p hp),j.board.of_system r.system,
    r.state,facts.image,facts.domainPlace,facts.reversalPlace,facts.rootsPlace⟩

theorem Transit.hit_installed (a : Transit c .hit s u es) (idx : AtIndex c s i (scanChoice true)) (off : s.reg 24#5 = BitVec.ofNat 64 (32 * i)) (hi : i < 4096)
    (r : Reached j fs u v m mem) (im : ImageFacts j) : QuotientInDomainImage j {u with mem := mem} :=
  im.hit {u with mem := mem} i hi a.push.pc a.push.stack (a.hit_request idx off) r.held.actual

theorem Transit.hit_map (a : Transit c .hit s u es) (idx : AtIndex c s i (scanChoice true)) (off : s.reg 24#5 = BitVec.ofNat 64 (32 * i)) (hi : i < 4096)
    (r : Reached j fs u v m mem) (im : ImageFacts j) :
    RegionMap j (QuotientInDomain.RISCV64.sc {u with mem := mem}) := by
  have own := a.hit_own (j := j) idx off hi
  have sh := (a.hit_installed idx off hi r im).shared
  exact ⟨fun p hp => hp.elim (sh p) (fun x => .inr (own p x)),own⟩

noncomputable def Transit.hit_call (a : Transit c .hit s u es) (idx : AtIndex c s i (scanChoice true)) (off : s.reg 24#5 = BitVec.ofNat 64 (32 * i)) (hi : i < 4096)
    (r : Reached j fs u v m mem) (im : ImageFacts j)
    (valid : (c.req.hit i).Canonical (view s)) : QuotientInDomain.RISCV64.Caller (Edge.receiver c.base .hit) :=
  let facts := a.hit_installed idx off hi r im
  let sub := a.hit_map idx off hi r im
  ⟨{u with mem := mem},m,a.push.pc,a.hit_actual idx off hi r valid (im.ret _) facts.installed,
    facts.separate,facts.code,facts.place,fun p hp => j.ram p (sub.cover p hp),j.board.of_system r.system,
    r.state,facts.image,facts.domainPlace,facts.reversalPlace,facts.rootsPlace⟩

end Crypto.Kzg.ProofImpl.RISCV64
