import Proofs.KzgEvaluate.X86Frame
import Proofs.KzgQuotientInDomain.X86Frame
import Proofs.KzgG1Lincomb.X86Exit
import Proofs.KzgProofImpl.X86Transit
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
open Crypto.HMACSHA256 (regionSlice)
open Crypto.Kzg.BatchInverse (scaled)
variable {es : List (Event)}

theorem Transit.evaluate_request (a : Transit c .evaluate s u es) :
    Evaluate.X86_64.request u = c.req.eval := by
  have h := a.start
  have r := h.regs
  have init := a.initial rfl
  have cap := h.grant_length
  have hd : s.regs.get .rdx = c.req.length.base := init.third
  rw [← hd] at cap
  have e := header_effect s h.live
  have a0 : u.regs.get .rdi = (execute header s).regs.get .rdi := a.push.same .rdi (by decide)
  have a1 : u.regs.get .rsi = (execute header s).regs.get .rsi := a.push.same .rsi (by decide)
  have a2 : u.regs.get .rdx = (execute header s).regs.get .rdx := a.push.same .rdx (by decide)
  have a3 : u.regs.get .rcx = (execute header s).regs.get .rcx := a.push.same .rcx (by decide)
  unfold Evaluate.X86_64.request
  rw [a0,e.1,a1,e.2.1,a2,e.2.2.1,a3,e.2.2.2.1]
  rw [init.first,init.second,init.third,init.fourth];rfl

theorem Transit.domain_request (a : Transit c .domain s u es) :
    u.regs.get .rdi = c.req.work := by
  have h := a.start
  have r := h.regs
  have e := domainArgs_effect s h.live
  have a0 : u.regs.get .rdi = (execute domainArgs s).regs.get .rdi := a.push.same .rdi (by decide)
  rw [a0,e.1]
  exact r.work

theorem Transit.hit_request (a : Transit c .hit s u es)
    (i₀ : AtIndex c s i (scanChoice true)) (off : True) :
    QuotientInDomain.X86_64.request u = c.req.hit i := by
  have h := a.start
  have r := h.regs
  have cap := h.grant_length
  change WriteWord c.auth ((c.entry.regs.get .rcx) + 655360#64) at cap
  have wk : s.regs.get .r13 = c.entry.regs.get .rcx := h.regs.work
  rw [← wk] at cap
  have e := hitArgs_effect s h.live
  have a0 : u.regs.get .rdi = (execute hitArgs s).regs.get .rdi := a.push.same .rdi (by decide)
  have a1 : u.regs.get .rsi = (execute hitArgs s).regs.get .rsi := a.push.same .rsi (by decide)
  have a2 : u.regs.get .rdx = (execute hitArgs s).regs.get .rdx := a.push.same .rdx (by decide)
  have a3 : u.regs.get .rcx = (execute hitArgs s).regs.get .rcx := a.push.same .rcx (by decide)
  have a4 : u.regs.get .r8 = (execute hitArgs s).regs.get .r8 := a.push.same .r8 (by decide)
  unfold QuotientInDomain.X86_64.request
  rw [a0,e.1,a1,e.2.1,a2,e.2.2.1,a3,e.2.2.2.1,a4,e.2.2.2.2.1]
  simp only [r.work,r.poly,r.y,i₀.indexEq,off,scaled,Context.req,Request.hit,Request.roots,Request.scratch,Request.space,Request.quotient,regionSlice,slot,BitVec.add_zero]
  all_goals simp [BitVec.add_assoc,BitVec.add_comm (BitVec.ofNat 64 (32 * i))]

theorem Transit.linear_request (a : Transit c .linear s u es) :
    G1Lincomb.X86_64.request u 4096 168232 = c.req.combination := by
  have h := a.start
  have r := h.regs
  have cap := h.grant_length
  change WriteWord c.auth ((c.entry.regs.get .rcx) + 655360#64) at cap
  have wk : s.regs.get .r13 = c.entry.regs.get .rcx := h.regs.work
  rw [← wk] at cap
  have more := h.grant_arena
  change WriteWord c.auth (c.entry.regs.get .rcx + 655368#64) at more
  rw [← wk] at more
  have e := linearArgs_effect s h.live
  have a0 : u.regs.get .rdi = (execute linearArgs s).regs.get .rdi := a.push.same .rdi (by decide)
  have a1 : u.regs.get .rsi = (execute linearArgs s).regs.get .rsi := a.push.same .rsi (by decide)
  have a2 : u.regs.get .rdx = (execute linearArgs s).regs.get .rdx := a.push.same .rdx (by decide)
  have a3 : u.regs.get .rcx = (execute linearArgs s).regs.get .rcx := a.push.same .rcx (by decide)
  have a4 : u.regs.get .r8 = (execute linearArgs s).regs.get .r8 := a.push.same .r8 (by decide)
  unfold G1Lincomb.X86_64.request
  rw [a0,e.1,a1,e.2.1,a2,e.2.2.1,a3,e.2.2.2.1,a4,e.2.2.2.2.1]
  rw [r.settings,r.work,r.proof];rfl


end Crypto.Kzg.ProofImpl.X86_64
