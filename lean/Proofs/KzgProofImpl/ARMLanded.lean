import Proofs.KzgEvaluate.ARMFrame
import Proofs.KzgQuotientInDomain.ARMFrame
import Proofs.KzgG1Lincomb.ARMExit
import Proofs.KzgProofImpl.ARMTransit
namespace Crypto.Kzg.ProofImpl.ARM64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)

set_option maxRecDepth 18000
set_option maxHeartbeats 6800000

open Crypto.Kzg.BatchInverse (disjoint_part)

open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.BatchInverse (FieldCall residue)

open Crypto.Kzg.BatchInverse (slot scalar_same)

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)
variable {c d : Context} {s t u v : State} {k : Site} {i : Nat} {op : Field} {x y : Fr}


set_option linter.unusedSimpArgs false
open Crypto.ARM64.Imported (caller_region_write caller_region_contains_offset)
open Crypto.HMACSHA256 (regionSlice)
open Crypto.Kzg.BatchInverse (scaled)
variable {es : List (InstructionObservation)}

theorem Transit.evaluate_request (a : Transit c .evaluate s u es) :
    Evaluate.ARM64.request u = c.req.eval := by
  have h := a.start
  have r := h.regs
  have init := a.initial rfl
  have cap := h.grant_length
  have hd : s.readReg64 .x2 = c.req.length.base := init.third
  rw [← hd] at cap
  have e := header_effect s cap
  have a0 : u.readReg64 .x0 = (runDecoded header s).readReg64 .x0 := a.push.same 0#5 (by decide)
  have a1 : u.readReg64 .x1 = (runDecoded header s).readReg64 .x1 := a.push.same 1#5 (by decide)
  have a2 : u.readReg64 .x2 = (runDecoded header s).readReg64 .x2 := a.push.same 2#5 (by decide)
  have a3 : u.readReg64 .x3 = (runDecoded header s).readReg64 .x3 := a.push.same 3#5 (by decide)
  unfold Evaluate.ARM64.request
  rw [a0,e.1,a1,e.2.1,a2,e.2.2.1,a3,e.2.2.2.1]
  rw [init.first,init.second,init.third,init.fourth];rfl

theorem Transit.domain_request (a : Transit c .domain s u es) :
    u.readReg64 .x0 = c.req.work := by
  have h := a.start
  have r := h.regs
  have e := domainArgs_effect s
  have a0 : u.readReg64 .x0 = (runDecoded domainArgs s).readReg64 .x0 := a.push.same 0#5 (by decide)
  rw [a0,e.1]
  exact r.work

theorem Transit.hit_request (a : Transit c .hit s u es)
    (i₀ : AtIndex c s i (scanChoice true)) (off : s.readReg64 .x27 = (slot c.req.quotient i).base) :
    QuotientInDomain.ARM64.request u = c.req.hit i := by
  have h := a.start
  have r := h.regs
  have cap := h.grant_length
  change s.mem.canWrite ((c.entry.readReg64 .x3) + 655360#64) 8 = true at cap
  have wk : s.readReg64 .x22 = c.entry.readReg64 .x3 := h.regs.work
  rw [← wk] at cap
  have e := hitArgs_effect s cap
  have a0 : u.readReg64 .x0 = (runDecoded hitArgs s).readReg64 .x0 := a.push.same 0#5 (by decide)
  have a1 : u.readReg64 .x1 = (runDecoded hitArgs s).readReg64 .x1 := a.push.same 1#5 (by decide)
  have a2 : u.readReg64 .x2 = (runDecoded hitArgs s).readReg64 .x2 := a.push.same 2#5 (by decide)
  have a3 : u.readReg64 .x3 = (runDecoded hitArgs s).readReg64 .x3 := a.push.same 3#5 (by decide)
  have a4 : u.readReg64 .x4 = (runDecoded hitArgs s).readReg64 .x4 := a.push.same 4#5 (by decide)
  unfold QuotientInDomain.ARM64.request
  rw [a0,e.1,a1,e.2.1,a2,e.2.2.1,a3,e.2.2.2.1,a4,e.2.2.2.2.1]
  simp only [r.work,r.poly,r.y,i₀.indexEq,off,scaled,Context.req,Request.hit,Request.roots,Request.scratch,Request.space,Request.quotient,regionSlice,slot,BitVec.add_zero]
  all_goals simp [BitVec.add_assoc,BitVec.add_comm (BitVec.ofNat 64 (32 * i))]

theorem Transit.linear_request (a : Transit c .linear s u es) :
    G1Lincomb.ARM64.request u 4096 168232 = c.req.combination := by
  have h := a.start
  have r := h.regs
  have cap := h.grant_length
  change s.mem.canWrite ((c.entry.readReg64 .x3) + 655360#64) 8 = true at cap
  have wk : s.readReg64 .x22 = c.entry.readReg64 .x3 := h.regs.work
  rw [← wk] at cap
  have more := h.grant_arena
  change s.mem.canWrite (c.entry.readReg64 .x3 + 655368#64) 8 = true at more
  rw [← wk] at more
  have e := linearArgs_effect s cap more
  have a0 : u.readReg64 .x0 = (runDecoded linearArgs s).readReg64 .x0 := a.push.same 0#5 (by decide)
  have a1 : u.readReg64 .x1 = (runDecoded linearArgs s).readReg64 .x1 := a.push.same 1#5 (by decide)
  have a2 : u.readReg64 .x2 = (runDecoded linearArgs s).readReg64 .x2 := a.push.same 2#5 (by decide)
  have a3 : u.readReg64 .x3 = (runDecoded linearArgs s).readReg64 .x3 := a.push.same 3#5 (by decide)
  have a4 : u.readReg64 .x4 = (runDecoded linearArgs s).readReg64 .x4 := a.push.same 4#5 (by decide)
  unfold G1Lincomb.ARM64.request
  rw [a0,e.1,a1,e.2.1,a2,e.2.2.1,a3,e.2.2.2.1,a4,e.2.2.2.2.1]
  rw [r.settings,r.work,r.proof];rfl


end Crypto.Kzg.ProofImpl.ARM64
