import Proofs.KzgQuotientInDomain.RISCVEntryTrace

namespace Crypto.Kzg.QuotientInDomain.RISCV64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack)
open Crypto.RISCV64 (CPU Access)
open Crypto.RISCV64.Linked (Replay Loaded)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.FrMul (riscvInstructions riscvFetchSuffix)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000



open Crypto.X25519.Invert.RISCV64 (Op observations execute scalar)
open Crypto.BlsG1Mul.Standard.RISCV64 (linkedCall)
open Crypto.RISCV64.Linked (checkFragment fragment_replay)

open Crypto.Kzg.QuotientInDomain.Image
open Crypto.Kzg.BatchInverse (Outside)
open Crypto.BlsG1Mul.Standard.RISCV64 (call_effect)

variable {c d : Context} {s t u v : CPU}

abbrev Context.domain (c : Context) := c.base + BitVec.ofInt 64 riscvDomainDelta
abbrev Context.resumePC (c : Context) := c.base + 60#64
def dispatch (_c : Context) (s : CPU) := execute [linkedCall riscvDomainDelta 56] s
def jumpEvents (_c : Context) (s : CPU) := observations [linkedCall riscvDomainDelta 56] s
def preludeTrace (c : Context) := entryEvents c.entry ++ jumpEvents c (reserved c.entry)
def callee (c : Context) := dispatch c (reserved c.entry)

structure Dispatched (c : Context) (u : CPU) : Prop where
  active : Active c u
  path : c.Path c.entry (preludeTrace c) u
  outside : Outside c.frame.area (view c.entry) (view u)
  pc : u.pc = c.domain
  ret : u.reg 1#5 = c.resumePC
  live : Live u
  first : u.reg 10#5 = c.req.work
  stack : u.reg 2#5 = c.frame.low
  dest : u.reg 9#5 = c.req.result
  point : u.reg 18#5 = c.req.z
  poly : u.reg 19#5 = c.req.poly
  value : u.reg 20#5 = c.req.y
  roots : u.reg 21#5 = c.req.work
  factors : u.reg 22#5 = c.req.factors.base
  inverse : u.reg 23#5 = c.req.reciprocals.base

theorem transfer_domain (c : Context) (u : CPU)
    (pc : u.pc = c.base + 56#64) :
    let t := dispatch c u
    t.pc = c.domain ∧ t.reg 1#5 = c.resumePC ∧ t.mem = u.mem ∧
    ∀ i : BitVec 5, i ≠ 1#5 → t.reg i = u.reg i := by
  have h := call_effect u c.base riscvDomainDelta 56 pc
  refine ⟨h.1,h.2.1,h.2.2.2.2.2.2,?_⟩
  intro i ne
  have distinct : 1 ≠ i.toNat := fun eq => ne (BitVec.eq_of_toNat_eq eq.symm)
  simp [dispatch,linkedCall,execute,Op.step,Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,CPU.put,CPU.advance,CPU.reg,Vector.getElem_set,distinct]

theorem to_domain (h : Ready c c.entry) (l : Live c.entry)
    (entry : c.Path c.entry (entryEvents c.entry) s) (e : Initialized c.entry s)
    (a : Active c s) (away : Outside c.frame.area (view c.entry) (view s))
    (eq : s = reserved c.entry) :
    Dispatched c (dispatch c s) := by
  have pos : s.pc = c.base + 56#64 := e.pc
  have st : s.reg 2#5 = c.frame.low := e.stack

  obtain ⟨address,ret,m,regs⟩ := transfer_domain c s pos
  have live : Live (dispatch c s) := trivial
  have path : c.Path s (jumpEvents c s) (dispatch c s) := by
    have code := fragments.domainCallOK
    rw [domainCall_bytes] at code
    exact embed_main (fragment_replay (fragment _ _ _ code) pos a.ready.main a.ready.exec ⟨rfl,trivial⟩)
  have sp := (regs 2#5 (by decide)).trans st

  have active := a.same path m
  have outside : Outside c.frame.area (view c.entry) (view (dispatch c s)) := by
    unfold view
    rw [m]
    exact away

  have chain : c.Path c.entry (preludeTrace c) (dispatch c s) := by
    unfold preludeTrace
    rw [← eq]
    exact entry.append path
  refine ⟨active,chain,outside,address,ret,live,(regs 10#5 (by decide)).trans e.first,sp,
    (regs 9#5 (by decide)).trans e.registers.dest,
    (regs 18#5 (by decide)).trans e.registers.point,
    (regs 19#5 (by decide)).trans e.registers.poly,
    (regs 20#5 (by decide)).trans e.registers.value,
    (regs 21#5 (by decide)).trans e.registers.roots,
    (regs 22#5 (by decide)).trans e.registers.factors,
    (regs 23#5 (by decide)).trans e.registers.inverse⟩

theorem Ready.dispatch (h : Ready c c.entry) (l : Live c.entry) :
    Dispatched c (callee c) := by
  obtain ⟨entry,e,a,away⟩ := h.reserve l
  exact to_domain h l entry e a away rfl

end Crypto.Kzg.QuotientInDomain.RISCV64
