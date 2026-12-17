import Proofs.KzgFk20.ARMEndFrame
import Proofs.KzgFk20.ARMCompressLoop
import Proofs.KzgFk20.ARMBody
import Proofs.KzgFk20.PadSpec

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3800000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.Fk20.ARM64
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.Kzg.G1Fft (wordAt)
variable {s t o u : State} {c : Pad} {i j k off : Nat}

open Crypto.Baseline (Region)
open EthLib.Cryptography.Kzg (TrustedSetup)
namespace Session
variable {w : Session} {b b' : Bool} {es fs : Events} {e : Nat}
open Crypto.Kzg.BatchInverse (Outside Stack)
variable {op : Site} {v : State}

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

structure Continued (c : Origin) (st : TrustedSetup) (s : State) : Prop where
  saved : Saved c.entry s
  fixed : Fixed c.req (view c.entry) (view s)
  next : c.world.Resume c.side st s

theorem Continued.answer (a : c.Continued st s) (l : Link c)
    (p : c.world.Body c.side st s t es) : Answer c st t := by
  have atEnd := p.done.here
  refine ⟨atEnd.ready,atEnd.mark.live,?_,atEnd.mark.pc,?_,?_⟩
  · rw [c.frame_eq];exact atEnd.mark.stack
  · intro ptr hp
    exact (p.keep.saved ptr (by rw [← c.frame_eq];exact hp)).trans (a.saved ptr hp)
  · have result : c.req.Result st (view s) (view t) := p.done.result
    rw [Request.Result,a.fixed.coefficients c.layout.valid] at result
    exact result

structure Suffix (c : Origin) (st : TrustedSetup) (s t : State) (es : Events) : Prop where
  path : c.world.Walk c.side s es t
  result : Result c st t
  bound : es.length ≤ bodyBound + 16

theorem Continued.close (a : c.Continued st s) (l : Link c)
    (p : c.world.Body c.side st s t es) (bound : es.length ≤ bodyBound)
    (last : (decodedEvents leave t).length ≤ 16) :
    c.Suffix st s (exitState t) (es ++ decodedEvents leave t) :=
  ⟨.append p.path (.main ((a.answer l p).exit_path l)),(a.answer l p).result l,
    by rw [List.length_append];exact Nat.add_le_add bound last⟩

theorem Continued.pair (a : c.Continued st s) (g : d.Continued st' t)
    (l : Link c) (r : Link d) (joint : c.world = d.world)
    (left : Images rom c.world c.side (view s)) (right : Images rom d.world d.side (view t))
    (same : c.req.coefficients (view c.entry) = d.req.coefficients (view d.entry))
    (back : c.entry.readReg64 .lr = d.entry.readReg64 .lr) :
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
  obtain ⟨eq,last⟩ := exit_public base stack (a.answer l p) (g.answer r q) l r back
  have fin := g.close r q bound (by rw [← eq];exact last)
  rw [← eq] at fin
  exact ⟨_,_,_,a.close l p bound last,fin⟩

#print axioms Continued.pair
end Origin

end Crypto.Kzg.Fk20.ARM64
