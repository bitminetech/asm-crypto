import Proofs.KzgEvaluate.RISCVFrame
import Proofs.KzgQuotientInDomain.RISCVFrame
import Proofs.KzgG1Lincomb.RISCVExit
import Proofs.KzgProofImpl.RISCVTransit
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
open Crypto.HMACSHA256 (regionSlice)
open Crypto.Kzg.BatchInverse (scaled)
variable {es : List (List Access)}

theorem Transit.evaluate_request (a : Transit c .evaluate s u es) :
    Evaluate.RISCV64.request u = c.req.eval := by
  have h := a.start
  have r := h.regs
  have init := a.initial rfl
  have cap := h.grant_length
  have hd : s.reg 12#5 = c.req.length.base := init.third
  rw [← hd] at cap
  have e := header_effect s
  have a0 : u.reg 10#5 = (execute header s).reg 10#5 := a.push.same 10#5 (by decide)
  have a1 : u.reg 11#5 = (execute header s).reg 11#5 := a.push.same 11#5 (by decide)
  have a2 : u.reg 12#5 = (execute header s).reg 12#5 := a.push.same 12#5 (by decide)
  have a3 : u.reg 13#5 = (execute header s).reg 13#5 := a.push.same 13#5 (by decide)
  unfold Evaluate.RISCV64.request
  rw [a0,e.1,a1,e.2.1,a2,e.2.2.1,a3,e.2.2.2.1]
  rw [init.first,init.second,init.third,init.fourth];rfl

theorem Transit.domain_request (a : Transit c .domain s u es) :
    u.reg 10#5 = c.req.work := by
  have h := a.start
  have r := h.regs
  have e := domainArgs_effect s
  have a0 : u.reg 10#5 = (execute domainArgs s).reg 10#5 := a.push.same 10#5 (by decide)
  rw [a0,e.1]
  exact r.work

theorem Transit.hit_request (a : Transit c .hit s u es)
    (i₀ : AtIndex c s i (scanChoice true)) (off : s.reg 24#5 = BitVec.ofNat 64 (32 * i)) :
    QuotientInDomain.RISCV64.request u = c.req.hit i := by
  have h := a.start
  have r := h.regs
  have cap := h.grant_length
  change s.mem.canWrite ((c.entry.reg 13#5) + 655360#64) 8 = true at cap
  have wk : s.reg 20#5 = c.entry.reg 13#5 := h.regs.work
  rw [← wk] at cap
  have e := hitArgs_effect s
  have a0 : u.reg 10#5 = (execute hitArgs s).reg 10#5 := a.push.same 10#5 (by decide)
  have a1 : u.reg 11#5 = (execute hitArgs s).reg 11#5 := a.push.same 11#5 (by decide)
  have a2 : u.reg 12#5 = (execute hitArgs s).reg 12#5 := a.push.same 12#5 (by decide)
  have a3 : u.reg 13#5 = (execute hitArgs s).reg 13#5 := a.push.same 13#5 (by decide)
  have a4 : u.reg 14#5 = (execute hitArgs s).reg 14#5 := a.push.same 14#5 (by decide)
  unfold QuotientInDomain.RISCV64.request
  rw [a0,e.1,a1,e.2.1,a2,e.2.2.1,a3,e.2.2.2.1,a4,e.2.2.2.2.1]
  simp only [r.work,r.poly,r.y,i₀.indexEq,off,scaled,Context.req,Request.hit,Request.roots,Request.scratch,Request.space,Request.quotient,regionSlice,slot,BitVec.add_zero]
  all_goals simp [BitVec.add_assoc,BitVec.add_comm (BitVec.ofNat 64 (32 * i))]

theorem Transit.linear_request (a : Transit c .linear s u es) :
    G1Lincomb.RISCV64.request u 4096 168232 = c.req.combination := by
  have h := a.start
  have r := h.regs
  have cap := h.grant_length
  change s.mem.canWrite ((c.entry.reg 13#5) + 655360#64) 8 = true at cap
  have wk : s.reg 20#5 = c.entry.reg 13#5 := h.regs.work
  rw [← wk] at cap
  have more := h.grant_arena
  change s.mem.canWrite (c.entry.reg 13#5 + 655368#64) 8 = true at more
  rw [← wk] at more
  have e := linearArgs_effect s
  have a0 : u.reg 10#5 = (execute linearArgs s).reg 10#5 := a.push.same 10#5 (by decide)
  have a1 : u.reg 11#5 = (execute linearArgs s).reg 11#5 := a.push.same 11#5 (by decide)
  have a2 : u.reg 12#5 = (execute linearArgs s).reg 12#5 := a.push.same 12#5 (by decide)
  have a3 : u.reg 13#5 = (execute linearArgs s).reg 13#5 := a.push.same 13#5 (by decide)
  have a4 : u.reg 14#5 = (execute linearArgs s).reg 14#5 := a.push.same 14#5 (by decide)
  unfold G1Lincomb.RISCV64.request
  rw [a0,e.1,a1,e.2.1,a2,e.2.2.1,a3,e.2.2.2.1,a4,e.2.2.2.2.1]
  rw [r.settings,r.work,r.proof];rfl


end Crypto.Kzg.ProofImpl.RISCV64
