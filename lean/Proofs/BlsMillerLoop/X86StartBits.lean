import Proofs.BlsMillerLoop.X86FirstBit

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsMillerLoop.X86_64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.BlsMillerLoop.Image
open X86
open Crypto.BlsFp12Conjugate.X86_64 (src dst)
open Crypto.ChaCha20.X86_64 (fromReg execute)
open Crypto.BlsFp12CyclotomicPow.X86_64 (clear)
open Crypto.BlsFp12CyclotomicPow.X86_64 (copyOneWord zeroWord observations Grants)
open Crypto.Baseline (Authority)
open Crypto.BlsFp12Conjugate (copyWords copiedRegion)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_canWrite)
open Crypto.BlsMiller (Allows)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsG2Double.X86_64 (FeatureProfile)

open Crypto.Keccak256 (byteLength)
open Crypto.BlsFp12CyclotomicPow.X86_64 (observed)
open Crypto.X86_64 (Event)
open Crypto.ARM64.Imported (read8_of_cell)

variable {start : Cpu} {auth : Authority} {s t : X86.Cpu} {es : List Event} {b : Buffers} {k : Stack}
  {phase : Sweep} {i : Nat} {xs : List Pair}

def bits (s : X86.Cpu) := execute setupBits s
def bitEvents (s : X86.Cpu) := observations setupBits s

theorem bit_length (s : X86.Cpu) : (bitEvents s).length = 1 := rfl

theorem bit_events (s : Cpu) : bitEvents s = [(s.rip,⟨.mov .d (.reg .r14) (.imm 62#64),6⟩,[])] := rfl

variable [FeatureProfile]

theorem Initialized.begin (g : Initialized start auth b k xs s) :
    Path start auth s (bitEvents s) (bits s) ∧ FirstBit start.rip s (bits s) ∧
    Active start auth b k (bits s) ∧ Holds b (memory (bits s)) (BlsMillerLoop.start xs) := by
  have h := g.active
  have f := first_bit start.rip s g.pos h.live
  have path : Path start auth s (bitEvents s) (bits s) :=
    .wrapper (scalar_observations bits_checked g.pos ⟨⟨[],rfl,by simp⟩,trivial⟩ f.live h.placed)
  have mem : memory (bits s) = memory s := congrArg Crypto.X86_64.byteView f.mem
  refine ⟨path,f,h.advance path f.sp f.live (by rw [mem];exact Preserves.refl _ _ _),?_⟩
  rw [mem]
  exact g.value

#print axioms bit_length
#print axioms bit_events
#print axioms Initialized.begin

end Crypto.BlsMillerLoop.X86_64
