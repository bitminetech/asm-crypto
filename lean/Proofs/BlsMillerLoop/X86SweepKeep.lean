import Proofs.BlsMillerLoop.X86SweepEffect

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

structure InPass (s t : X86.Cpu) : Prop where
  rbx : t.regs.get .rbx = s.regs.get .rbx
  r13 : t.regs.get .r13 = s.regs.get .r13
  rbp : t.regs.get .rbp = s.regs.get .rbp
  r12 : t.regs.get .r12 = s.regs.get .r12
  r14 : t.regs.get .r14 = s.regs.get .r14

variable {s t u : X86.Cpu} {b : Buffers} {base : Word} {i : Nat}

theorem Carried.pass (h : Carried s t) : InPass s t :=
  ⟨h.rbx,h.r13,h.rbp,h.r12,h.r14⟩

theorem InPass.trans (a : InPass s t) (b : InPass t u) : InPass s u :=
  ⟨b.rbx.trans a.rbx,b.r13.trans a.r13,b.rbp.trans a.rbp,b.r12.trans a.r12,b.r14.trans a.r14⟩

theorem bump_saved (s : X86.Cpu) (live : s.ms = none) : InPass s (execute bump s) := by
  have h := (bumped s live).2.2.2.2.2.2
  constructor <;> apply h <;> decide

def SweepMemory (s : X86.Cpu) := Crypto.X86_64.byteView (s.mem.writeSize .q (s.regs.get .rsp) (counter s - 1#64))

structure Advanced (phase : Sweep) (base : Word) (b : Buffers) (i : Nat) (s t : X86.Cpu) : Prop where
  kept : InPass s t
  stack : t.regs.get .rsp = s.regs.get .rsp
  row : t.regs.get .r15 = b.row (i+1)
  count : counter t = BitVec.ofNat 64 (b.count - (i+1))
  pc : t.rip = base + BitVec.ofNat 64 (phase.next i b.count)
  mem : memory t = SweepMemory s
  live : t.ms = none

theorem Sweep.advanced (phase : Sweep) (v : b.Valid) (hi : i < b.count)
    (pos : s.rip = base + BitVec.ofNat 64 phase.bumpAt)
    (row : s.regs.get .r15 = b.row i) (left : counter s = BitVec.ofNat 64 (b.count - i)) (live : s.ms = none)
    (safe : canonical (base + BitVec.ofNat 64 phase.repeatAt) = true) :
    Advanced phase base b i s (phase.advance s) := by
  obtain ⟨a,b',_⟩ := next_row v hi row left live
  obtain ⟨_,m,_,_,sp,l,_⟩ := bumped s live
  rw [phase.effect v hi pos row left live safe]
  have h := bump_saved s live
  exact ⟨⟨h.rbx,h.r13,h.rbp,h.r12,h.r14⟩,sp,a,b',rfl,congrArg Crypto.X86_64.byteView m,l⟩

#print axioms Carried.pass
#print axioms InPass.trans
#print axioms bump_saved
#print axioms Sweep.advanced

end Crypto.BlsMillerLoop.X86_64
