import Proofs.KzgFk20.ARMPadState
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

theorem AtWord.write (h : AtWord o c s i j off) (rights : c.Rights) (he : i+j+1 < 18) :
    s.mem.canWrite (s.readReg64 .x12) 8 = true ∧
    s.mem.canWrite (s.readReg64 .x12 + 8#64) 8 = true := by
  rw [h.mem,h.dst,c.dst_next]
  exact ⟨rights.afterWrite _ _ (by omega),rights.afterWrite _ _ he⟩

theorem AtWord.copy (h : AtWord o c s i j off) (rights : c.Rights)
    (axis : i = 0 ∨ i = 6) (hj : j+1 < 6) :
    AtWord o c (runDecoded copyPair s) i (j+2) (off+8) := by
  have src := h.src (by omega)
  have wr := h.write rights (by omega)
  obtain ⟨⟨st,sp,d,a,b,e,f,g,k,l⟩,pc,x,y,mem⟩ := copyPair_effect s
    (by rw [h.mem,src];exact rights.afterRead _ _ (by omega))
    (by rw [h.mem,src,c.src_next];exact rights.afterRead _ _ hj) wr.1 wr.2
  refine ⟨h.kept.trans ⟨sp,st,a,b,e,f,g,k,l⟩,?_,?_,d.trans h.dest,?_,?_⟩
  · rw [mem,h.mem,h.dst,src,c.copyPair i j axis hj]
  · rw [pc,h.pc,word,word,BitVec.ofNat_add,BitVec.add_assoc]
  · intro _
    rw [x,src,show 16#64 = 8#64 + 8#64 by decide,← BitVec.add_assoc,c.src_next,c.src_next]
  · rw [y,h.dst,show 16#64 = 8#64 + 8#64 by decide,← BitVec.add_assoc,c.dst_next,c.dst_next,Nat.add_assoc,Nat.add_assoc]

theorem AtWord.zeros (h : AtWord o c s 12 j off) (rights : c.Rights) (hj : j+1 < 6) :
    AtWord o c (runDecoded zeroPair s) 12 (j+2) (off+4) := by
  have wr := h.write rights (by omega)
  obtain ⟨⟨st,sp,d,a,b,e,f,g,k,l⟩,pc,x,y,mem⟩ := zeroPair_effect s wr.1 wr.2
  refine ⟨h.kept.trans ⟨sp,st,a,b,e,f,g,k,l⟩,?_,?_,d.trans h.dest,by intro bad;omega,?_⟩
  · rw [mem,h.mem,h.dst,c.clearPair j]
  · rw [pc,h.pc,word,word,BitVec.ofNat_add,BitVec.add_assoc]
  · rw [y,h.dst,show 16#64 = 8#64 + 8#64 by decide,← BitVec.add_assoc,c.dst_next,c.dst_next,Nat.add_assoc,Nat.add_assoc]

end Crypto.Kzg.Fk20.ARM64
