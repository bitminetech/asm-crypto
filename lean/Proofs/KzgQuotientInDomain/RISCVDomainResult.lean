import Proofs.KzgQuotientInDomain.RISCVDomainCall

set_option autoImplicit false
namespace Crypto.Kzg.QuotientInDomain.RISCV64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack)
open Crypto.RISCV64 (CPU Access)
open Crypto.RISCV64.Linked (Replay Loaded)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.FrMul (riscvInstructions riscvFetchSuffix)

set_option maxRecDepth 18000
set_option maxHeartbeats 2600000



open Crypto.X25519.Invert.RISCV64 (Op observations execute scalar)
open Crypto.BlsG1Mul.Standard.RISCV64 (linkedCall)
open Crypto.RISCV64.Linked (checkFragment fragment_replay)

open Crypto.Kzg.QuotientInDomain.Image
open Crypto.Kzg.BatchInverse (Outside)
open Crypto.BlsG1Mul.Standard.RISCV64 (call_effect)

variable {c d : Context} {s t u v : CPU}
open Crypto.Kzg.Domain.Qualified.RISCV64 (frame table scope)

structure DomainResult (c : Context) (t : CPU) : Prop where
  pc : t.pc = c.resumePC
  live : Live t
  regs : Registers c.entry t
  generated : Generated c.req.roots (view t)

theorem Dispatched.result (h : Dispatched c s) (r : Crypto.Kzg.Domain.Qualified.RISCV64.Result c.domain s t) :
    DomainResult c t := by
  have roots : c.req.roots.base = s.reg 10#5 := by
    rw [← h.table_eq]
    rfl

  refine ⟨r.link.trans h.ret,trivial,⟨r.stack.trans h.stack,
    (r.saved 2).trans h.dest,
    (r.saved 3).trans h.point,
    (r.saved 4).trans h.poly,
    (r.saved 5).trans h.value,
    (r.saved 6).trans h.roots,
    (r.saved 7).trans h.factors,
    (r.saved 8).trans h.inverse⟩,?_⟩

  intro i j
  rw [roots]
  exact r.value i j

def Stable (c : Context) (s t : CPU) :=
  ∀ p, ¬(scope c.domain s).exclusive p → (view t).cells p = (view s).cells p

theorem Dispatched.preserved (h : Dispatched c s) (st : Stable c s t) :
    Preserved c.req c.frame (view s) (view t) := by
  refine Preserved.external h.active.ready.layout (a := table s) ?_ h.table_in
  exact fun p hp hq => st p (fun hit => hit.elim (mt (h.frame_child p) hp) hq)

theorem Dispatched.shared (h : Dispatched c s) (st : Stable c s t) :
    ∀ p, c.req.shared p → (view t).cells p = (view c.entry).cells p := by
  intro p hp
  have l := h.active.ready.layout
  have a := l.apart p (.inl hp)
  exact ((h.preserved st).frame p a (l.valid.fixed p hp)).trans (h.outside p a)

structure ReturnedDomain (c : Context) (t : CPU) : Prop extends DomainResult c t where
  active : Active c t
  shared : ∀ p, c.req.shared p → (view t).cells p = (view c.entry).cells p

end Crypto.Kzg.QuotientInDomain.RISCV64
