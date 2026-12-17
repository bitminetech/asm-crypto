import Proofs.KzgG1Fft.X86Transition

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.G1Fft.X86_64
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchInverse (Stack)
open Cursor (word)
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace)

variable {s t : Cpu} {r : Request} {f : Stack} {base : Address} {c : Cursor} {d m j : Nat}

namespace Session
variable {w : Session} {b b' : Bool} {i : Nat}
open Crypto.ARM64.Imported (caller_region_read caller_region_write caller_region_contains_offset)

theorem begin_transfer (h : w.At b s (.copy c)) :
    w.Parent b s (parentTrace copyStart s) (execute copyStart s) ∧
    w.Copying b (execute copyStart s) c 0 ∧ view (execute copyStart s) = view s := by
  obtain ⟨z,m⟩ := copy_begin h.mark
  have a := h.active.ready
  have grant := (a.pointers h.mark.regs (i := 0) (by decide)).1
  simp only [word,show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero] at grant
  have path := a.path (fragments w.adx).copyStartOK h.mark.pc (copyStart_grants h.mark.regs.live grant) z.regs.live
  exact ⟨path,⟨h.active.same path m,z⟩,by unfold view;rw [m]⟩

theorem Copying.allowed (h : w.Copying b s c i) (hc : c.Valid w.req.k) (hi : i < 18) :
    Crypto.Poly1305.X86_64.DataGrants (w.auth b) copy s := by
  apply copy_grants h.mark.regs.live
  · rw [h.mark.source]
    have z := w.layout.work
    obtain ⟨v,inside⟩ := word_valid z.valid z.width hi
    rintro _ ⟨j,hj,rfl⟩
    exact h.active.ready.read _ (z.readable _ (inside _ (caller_region_contains_offset _ v j hj)))
  · rw [h.mark.target]
    have z := w.layout.data hc.lo
    obtain ⟨v,inside⟩ := word_valid z.valid z.width hi
    rintro _ ⟨j,hj,rfl⟩
    exact h.active.ready.write _ (z.writable _ (inside _ (caller_region_contains_offset _ v j hj)))

theorem Copying.advance (h : w.Copying b s c i) (hc : c.Valid w.req.k) (hi : i < 18) :
    w.Parent b s (parentTrace copy s) (execute copy s) ∧
    w.Copying b (execute copy s) c (i+1) ∧
    view (execute copy s) = transferWord (buffer w.frame) (loSlot w.req c) (view s) i := by
  have g := h.allowed hc hi
  have site := h.mark.position hi
  have a := h.active.ready
  obtain ⟨z,m⟩ := h.mark.next hi (by rw [site];exact a.canonicalAt (i := 227) (by decide))
  have path := a.path (fragments w.adx).copyOK site g z.regs.live
  exact ⟨path,⟨h.active.step (a.keep path) (.copy w.layout hc hi m
    (local_perm (w := w) (b := b) path)),z⟩,m⟩

theorem Copying.public (h : w.Copying b s c i) (k : w.Copying b' t c i)
    (hc : c.Valid w.req.k) (hi : i < 18) :
    parentTrace copy s = parentTrace copy t ∧ (parentTrace copy s).length = 5 := by
  have u := h.mark
  have v := k.mark
  have pc := u.pc.trans v.pc.symm
  exact copy_public pc (u.regs.stack.trans v.regs.stack.symm) u.regs.live v.regs.live
    (u.count.trans v.count.symm) (u.dst.trans v.dst.symm)

#print axioms Copying.advance
end Session

end Crypto.Kzg.G1Fft.X86_64
