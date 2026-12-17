import Proofs.KzgG1Fft.RISCVTransition

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.G1Fft.RISCV64
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchInverse (Stack)
open Cursor (word)
open Crypto.RISCV64 (CPU Access)
open Crypto.X25519.Invert.RISCV64 (execute observations)

variable {s t : CPU} {r : Request} {f : Stack} {base : Address} {c : Cursor} {d m j : Nat}

namespace Session
variable {w : Session} {b b' : Bool} {i : Nat}
open Crypto.ARM64.Imported (caller_region_read caller_region_write caller_region_contains_offset)

theorem begin_transfer (h : w.At b s (.copy c)) :
    w.Parent b s (observations copyStart s) (execute copyStart s) ∧
    w.Copying b (execute copyStart s) c 0 ∧ view (execute copyStart s) = view s := by
  obtain ⟨z,m⟩ := copy_begin h.mark
  have a := h.active.ready
  have path := a.path fragments.copyStartOK h.mark.pc copyStart_grants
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
    w.Parent b s (observations copy s) (execute copy s) ∧
    w.Copying b (execute copy s) c (i+1) ∧
    view (execute copy s) = transferWord (buffer w.frame) (loSlot w.req c) (view s) i := by
  have g := h.allowed hc hi
  have site := h.mark.position hi
  have a := h.active.ready
  have granted : Crypto.X25519.Invert.RISCV64.DataGrants copy s := by
    apply copy_grants
    · rw [h.mark.src];exact g.1
    · rw [h.mark.src];exact word_aligned w.layout.work.aligned i
    · rw [h.mark.dst];exact g.2
    · rw [h.mark.dst];exact word_aligned (w.layout.data hc.lo).aligned i
  obtain ⟨z,m⟩ := h.mark.next hi w.layout.limit
  have path := a.path fragments.copyOK site granted
  exact ⟨path,⟨h.active.step (a.keep path) (.copy w.layout hc hi m
    (local_perm (w := w) (b := b) path)),z⟩,m⟩

theorem Copying.public (h : w.Copying b s c i) (k : w.Copying b' t c i)
    (hc : c.Valid w.req.k) (hi : i < 18) :
    observations copy s = observations copy t ∧ (observations copy s).length = 5 := by
  have u := h.mark
  have v := k.mark
  have pc := u.pc.trans v.pc.symm
  exact copy_public pc (u.src.trans v.src.symm) (u.dst.trans v.dst.symm)

#print axioms Copying.advance
end Session

end Crypto.Kzg.G1Fft.RISCV64
