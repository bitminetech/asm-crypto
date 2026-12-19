import Proofs.BlsMillerLoop.X86Initialize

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


structure Fixed (s t : X86.Cpu) : Prop where
  rbx : t.regs.get .rbx = s.regs.get .rbx
  r13 : t.regs.get .r13 = s.regs.get .r13
  rbp : t.regs.get .rbp = s.regs.get .rbp
  r12 : t.regs.get .r12 = s.regs.get .r12

structure Arguments (b : Buffers) (s : X86.Cpu) : Prop extends Pointers b s where
  pairs : s.regs.get .rbp = b.pairs
  size : s.regs.get .r12 = BitVec.ofNat 64 b.count

structure Index (i : Nat) (s : X86.Cpu) : Prop where
  idx : s.regs.get .r14 = BitVec.ofNat 64 i


variable {s t u : X86.Cpu} {i : Nat} {b : Buffers}

theorem Fixed.refl (s : X86.Cpu) : Fixed s s := by constructor <;> rfl

theorem InPass.fixed (h : InPass s t) : Fixed s t :=
  ⟨h.rbx,h.r13,h.rbp,h.r12⟩

theorem Fixed.trans (h : Fixed s t) (g : Fixed t u) : Fixed s u :=
  ⟨g.rbx.trans h.rbx,g.r13.trans h.r13,g.rbp.trans h.rbp,g.r12.trans h.r12⟩

theorem Arguments.keep (a : Arguments b s) (h : Fixed s t) : Arguments b t :=
  ⟨⟨h.rbx.trans a.acc,h.r13.trans a.work⟩,h.rbp.trans a.pairs,h.r12.trans a.size⟩

theorem Index.keep (h : Index i s) (p : InPass s t) : Index i t :=
  ⟨p.r14.trans h.idx⟩

def xAddr (base : Word) := base + BitVec.ofInt 64 x86XDelta

def setupBits : List Instr :=
  [⟨.mov .d (.reg .r14) (.imm 62#64),6⟩]

theorem bits_checked : scalarCheck (seedEnd true) setupBits = true := by decide +kernel

structure FirstBit (base : Word) (s t : X86.Cpu) : Prop where
  fixed : Fixed s t
  index : Index 62 t
  pc : t.rip = base + 1038#64
  sp : t.regs.get .rsp = s.regs.get .rsp
  mem : t.mem = s.mem
  live : t.ms = none

theorem first_bit (base : Word) (s : X86.Cpu) (pc : s.rip = base + 1032#64) (live : s.ms = none) :
    FirstBit base s (execute setupBits s) := by
  simp only [setupBits,execute,List.foldl_cons,List.foldl_nil]
  rw [step_mov_reg_imm .d .r14 _ live]
  refine ⟨by constructor <;> rfl,⟨rfl⟩,?_,rfl,rfl,live⟩
  rw [pc,BitVec.add_assoc]
  rfl

#print axioms Fixed.refl
#print axioms InPass.fixed
#print axioms Fixed.trans
#print axioms Arguments.keep
#print axioms Index.keep
#print axioms bits_checked
#print axioms first_bit

end Crypto.BlsMillerLoop.X86_64
