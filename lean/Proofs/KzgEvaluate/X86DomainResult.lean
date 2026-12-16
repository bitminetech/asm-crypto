import Proofs.KzgEvaluate.X86DomainCall

set_option autoImplicit false
namespace Crypto.Kzg.Evaluate.X86_64
open Crypto.Kzg.QuotientInDomain (Generated)
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack)
open X86
open Crypto.X86_64 (byteView Event)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)

set_option maxRecDepth 18000
set_option maxHeartbeats 2600000



open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace callAt)
open Crypto.BlsFp2Neg.X86_64 (lea_reg)
open Crypto.X86_64 (DataByte)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (DataGrants)
open Crypto.Keccak256 (byteLength)


open Crypto.Kzg.Evaluate.Image
open Crypto.Kzg.BatchInverse (Outside)
open Crypto.BlsG1Mul.Standard.X86_64 (called)

variable {c d : Context} {s t u v : Cpu}
open Crypto.Kzg.Domain.Qualified.X86_64 (frame table scope)

structure DomainResult (c : Context) (t : Cpu) : Prop where
  pc : t.rip = c.resumePC
  live : Live t
  regs : Registers c.entry t
  generated : Generated c.req.roots (view t)

theorem Dispatched.result (h : Dispatched c s) (r : Crypto.Kzg.Domain.Qualified.X86_64.Result c.profile c.domain s t) :
    DomainResult c t := by
  have roots : c.req.roots.base = s.regs.get .rdi := by
    rw [← h.table_eq]
    rfl

  have sp := r.stack
  rw [h.stack,BitVec.sub_add_cancel] at sp
  refine ⟨r.link.trans h.ret,r.live,⟨sp,
    (r.saved 0).trans h.dest,
    (r.saved 2).trans h.point,
    (r.saved 1).trans h.poly,
    (r.saved 3).trans h.roots,
    (r.saved 4).trans h.factors,
    (r.saved 5).trans h.inverse⟩,?_⟩

  intro i j
  rw [roots]
  exact r.value i j

def Stable (c : Context) (s t : Cpu) :=
  ∀ p, ¬(scope c.profile c.domain s).exclusive p → (view t).cells p = (view s).cells p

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

structure ReturnedDomain (c : Context) (t : Cpu) : Prop extends DomainResult c t where
  active : Active c t
  shared : ∀ p, c.req.shared p → (view t).cells p = (view c.entry).cells p

end Crypto.Kzg.Evaluate.X86_64
