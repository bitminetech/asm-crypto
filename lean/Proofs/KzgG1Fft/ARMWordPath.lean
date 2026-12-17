import Proofs.KzgG1Fft.ARMTransition

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.G1Fft.ARM64
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchInverse (Stack)
open Cursor (word)
open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded InstructionObservation)
open Crypto.HMACSHA256.ARM64 (decodedEvents)

variable {s t : State} {r : Request} {f : Stack} {base : Address} {c : Cursor} {d m j : Nat}

namespace Session
variable {w : Session} {b b' : Bool} {i : Nat}
open Crypto.ARM64.Imported (caller_region_read caller_region_write caller_region_contains_offset)

theorem begin_transfer (h : w.At b s (.copy c)) :
    w.Parent b s (decodedEvents copyStart s) (runDecoded copyStart s) ∧
    w.Copying b (runDecoded copyStart s) c 0 ∧ view (runDecoded copyStart s) = view s := by
  obtain ⟨z,m⟩ := copy_begin h.mark w.space
  have a := h.active.ready
  have path := a.path fragments.copyStartOK h.mark.pc z.regs.live
  exact ⟨path,⟨h.active.same path m,z⟩,by unfold view;rw [m]⟩

theorem Copying.allowed (h : w.Copying b s c i) (hc : c.Valid w.req.k) (hi : i < 18) :
    s.mem.canRead (wordAt (buffer w.frame).base i) 8 = true ∧
    s.mem.canWrite (wordAt (loSlot w.req c).base i) 8 = true := by
  have a := w.layout.work
  have z := w.layout.data hc.lo
  constructor
  · exact caller_region_read _ _ a.valid (fun p hp => h.active.ready.read p (a.readable p hp))
      (8 * i) 8 (by rw [a.width];omega)
  · exact caller_region_write _ _ z.valid (fun p hp => h.active.ready.write p (z.writable p hp))
      (8 * i) 8 (by rw [z.width];omega)

theorem Copying.advance (h : w.Copying b s c i) (hc : c.Valid w.req.k) (hi : i < 18) :
    w.Parent b s (decodedEvents copy s) (runDecoded copy s) ∧
    w.Copying b (runDecoded copy s) c (i+1) ∧
    view (runDecoded copy s) = transferWord (buffer w.frame) (loSlot w.req c) (view s) i := by
  have g := h.allowed hc hi
  have site := h.mark.position hi
  have a := h.active.ready
  obtain ⟨z,m⟩ := h.mark.next hi g.1 g.2
  have path := a.path fragments.copyOK site z.regs.live
  exact ⟨path,⟨h.active.step (a.keep path) (.copy w.layout hc hi m
    (local_perm (w := w) (b := b) path)),z⟩,m⟩

theorem Copying.public (h : w.Copying b s c i) (k : w.Copying b' t c i)
    (hc : c.Valid w.req.k) (hi : i < 18) :
    decodedEvents copy s = decodedEvents copy t ∧ (decodedEvents copy s).length = 5 := by
  have u := h.mark
  have v := k.mark
  have pc := u.pc.trans v.pc.symm
  have x := h.allowed hc hi
  have y := k.allowed hc hi
  exact copy_public pc (u.regs.stack.trans v.regs.stack.symm) (u.src.trans v.src.symm)
    (u.count.trans v.count.symm) (u.dst.trans v.dst.symm)
    (by rw [u.source];exact x.1) (by rw [u.target];exact x.2)
    (by rw [v.source];exact y.1) (by rw [v.target];exact y.2)

#print axioms Copying.advance
end Session

end Crypto.Kzg.G1Fft.ARM64
