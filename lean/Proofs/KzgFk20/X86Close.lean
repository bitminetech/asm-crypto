import Proofs.KzgFk20.X86EndFrame
import Proofs.KzgFk20.X86CompressLoop
import Proofs.KzgFk20.X86Body
import Proofs.KzgFk20.PadSpec
import Proofs.BlsG1Mul.X86InfinityTrace

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3800000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.Fk20.X86_64
open X86 Crypto.Baseline
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace observes_eq parent_trace_append)
open Crypto.X86_64 (byteView byteView_write64 byteView_read64)
open Crypto.Kzg.G1Fft (wordAt)
variable {s t o u : Cpu} {c : Pad} {i j k off : Nat}

open Crypto.Baseline (Region)
open EthLib.Cryptography.Kzg (TrustedSetup)
namespace Session
variable {w : Session} {b b' : Bool} {es fs : Events} {e : Nat}
open Crypto.Kzg.BatchInverse (Outside Stack)
variable {op : Site} {v : Cpu}

open Crypto.BlsFp12Mul.ARM64 (restrict_byte_read restrict_byte_write)
open Crypto.BlsFp6Mul.RISCV64 (restrictMem restricted_read64)
open Crypto.ARM64.Imported (caller_region_contains_offset)
variable {st st' : TrustedSetup} {rom : Region → Prop} {m n : Arm64.Memory}

open Crypto.Kzg.G1Fft (pointSlot)
open Crypto.Baseline (Address)
open Crypto.Kzg.BatchInverse (Scratch)

end Session
namespace Origin
open Session
variable {c d : Origin} {st st' : TrustedSetup} {es fs : Events} {rom : Region → Prop}

structure Continued (c : Origin) (st : TrustedSetup) (s : Cpu) : Prop where
  saved : Saved c.entry s
  fixed : Fixed c.req (view c.entry) (view s)
  next : c.world.Resume c.side st s
  link : s.mem.readSize .q (c.entry.regs.get .rsp) =
    c.entry.mem.readSize .q (c.entry.regs.get .rsp)

theorem Continued.answer (a : c.Continued st s) (l : Link c)
    (p : c.world.Body c.side st s t es) : Answer c st t := by
  have atEnd := p.done.here
  refine ⟨atEnd.ready,atEnd.mark.live,?_,atEnd.mark.pc,?_,?_,?_⟩
  · rw [c.frame_eq];exact atEnd.mark.stack
  · intro ptr hp
    exact (p.keep.saved ptr (by rw [← c.frame_eq];exact hp)).trans (a.saved ptr hp)
  · have result : c.req.Result st (view s) (view t) := p.done.result
    rw [Request.Result,a.fixed.coefficients c.layout.valid] at result
    exact result

  · refine Eq.trans ?_ a.link
    rw [Crypto.X86_64.byteView_read64,Crypto.X86_64.byteView_read64]
    apply Crypto.HMACSHA256.ARM64.read64_eq_of_cells
    intro i
    have no := l.frozen i.val i.isLt
    exact p.keep.frame _ (fun hp => no (a.next.ready.write _ (.inr hp)).2)
      (fun hp => no (a.next.ready.write _ (.inl hp)).2)

structure Suffix (c : Origin) (st : TrustedSetup) (s t : Cpu) (es : Events) : Prop where
  path : c.world.Walk c.side s es t
  result : Result c st t
  bound : es.length ≤ bodyBound + 16

theorem Continued.close (a : c.Continued st s) (l : Link c)
    (p : c.world.Body c.side st s t es) (bound : es.length ≤ bodyBound)
    (last : (parentTrace leave t).length ≤ 16) :
    c.Suffix st s (exitState t) (es ++ parentTrace leave t) :=
  ⟨.append p.path (.main ((a.answer l p).exit_path l)),(a.answer l p).result l,
    by rw [List.length_append];exact Nat.add_le_add bound last⟩

theorem Continued.pair (a : c.Continued st s) (g : d.Continued st' t)
    (l : Link c) (r : Link d) (joint : c.world = d.world)
    (left : Images rom c.world c.side (view s)) (right : Images rom d.world d.side (view t))
    (same : c.req.coefficients (view c.entry) = d.req.coefficients (view d.entry))
     :
    ∃ x y es, c.Suffix st s x es ∧ d.Suffix st' t y es := by
  have xs := (a.fixed.coefficients c.layout.valid).trans
    (same.trans (g.fixed.coefficients d.layout.valid).symm)
  have other := g.next
  unfold req at xs
  rw [← joint] at right other xs
  obtain ⟨x,y,h,p,q,bound⟩ := a.next.body_pair other left right xs
  rw [joint] at q
  have base : c.base = d.base := congrArg Session.base joint
  have stack : c.frame = d.frame := c.frame_eq.trans ((congrArg Session.frame joint).trans d.frame_eq.symm)
  obtain ⟨eq,last⟩ := exit_public base stack (a.answer l p) (g.answer r q)
  have fin := g.close r q bound (by rw [← eq];exact last)
  rw [← eq] at fin
  exact ⟨_,_,_,a.close l p bound last,fin⟩

#print axioms Continued.pair
end Origin

end Crypto.Kzg.Fk20.X86_64
