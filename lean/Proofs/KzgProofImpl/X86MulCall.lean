import Proofs.KzgProofImpl.Frozen
import Proofs.KzgG1Lincomb.Protect
import Proofs.KzgProofImpl.Triple
import Proofs.KzgBatchInverse.X86Mul

namespace Crypto.Kzg.ProofImpl.X86_64.Multiply
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchInverse (Stack Scratch FieldCall residue disjoint_part)
open Crypto.Kzg.BatchInverse.X86_64.Multiply (stack_effect effect)
open Crypto.Kzg.FrMul.X86_64
open Crypto.Kzg.FrMul (negInverse)
open Crypto.Kzg.FrSub (modulus)
open Crypto.Kzg.FrInverse (encodeValue encoded_canonical)
open EthLib.Cryptography.Bls (Fr)
open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (byteView)
open Crypto.Kzg.FrMul (pack)
open Crypto.ChaCha20.X86_64 (execute)

set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
variable {r : Request} {f : Stack} {base : Address} {s : Cpu} {auth : Authority}

structure Support (r : Request) (f : Stack) (base : Address) (auth : Authority) (s : Cpu) : Prop where
  layout : Layout r f
  pc : s.rip = base
  stack : s.regs.get .rsp = f.low - 8#64
  room : 48 ≤ f.child
  live : s.ms = none
  link : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true
  code : Crypto.Kzg.FrMul.X86_64.loaded base s
  extent : (codeRegion base).Valid
  exec : ∀ p, (codeRegion base).Contains p → canonical p = true ∧ auth.executable p
  ro : ∀ p, auth.executable p → ¬auth.writable p
  codeAway : f.area.Disjoint (codeRegion base)
  poolAway : f.area.Disjoint (poolRegion base)
  pool : Readable (poolRegion base) auth
  poolAligned : (poolRegion base).base.toNat % 8 = 0
  constants : pack (correctionConstants s base) = modulus
  inverse : constantWord s base 32 = BitVec.ofNat 64 negInverse
  read : ∀ p, available r f p → canonical p = true ∧ auth.readable p
  codeFrozen : Frozen r (codeRegion base)
  poolFrozen : Frozen r (poolRegion base)
  write : ∀ p, f.area.Contains p ∨ r.writable p → canonical p = true ∧ auth.writable p

abbrev ArgsAt (r : Request) (f : Stack) (s : Cpu) :=
  Triple r f (leftRegion s) (rightRegion s) (resultRegion s)

variable (u : Support r f base auth s) (p : ArgsAt r f s)

theorem Support.scratch (h : Support r f base auth s) : Scratch f (scratchRegion s) := by
  unfold scratchRegion savedBase
  rw [h.stack]
  exact h.layout.good.below (n := 40) h.room

theorem Support.frame (h : Support r f base auth s) : Scratch f (stackRegion s) := by
  unfold stackRegion savedBase
  rw [h.stack,BitVec.sub_sub]
  exact h.layout.good.slice (below := 48) (Nat.le_refl _) h.room

theorem Support.returnSlot (h : Support r f base auth s) : Scratch f (linkRegion s) := by
  unfold linkRegion
  rw [h.stack]
  exact h.layout.good.link (by have := h.room; omega)

def call (u : Support r f base auth s) (p : ArgsAt r f s) (y : Fr)
    (hy : residue (byteView s.mem) (rightRegion s).base = encodeValue y) : Invocation base := by
  have bound : residue (byteView s.mem) (rightRegion s).base < modulus := hy.symm ▸ encoded_canonical y
  have k := u.scratch
  have w := u.returnSlot
  refine ⟨s,auth,u.pc,u.live,u.code,by rw [u.stack];exact u.layout.link_aligned,
    p.x.aligned,p.y.aligned,p.z.aligned,u.poolAligned,u.extent,u.exec,u.ro,
    ⟨p.x.valid,fun q h => u.read q (p.x.readable q h)⟩,⟨p.y.valid,fun q h => u.read q (p.y.readable q h)⟩,
    u.pool,u.frame.valid,p.z.avoid u.frame,⟨k.valid,fun q h => u.read q (.inr (u.layout.child q (k.inside q h)))⟩,
    fun q h => u.write q (.inl (u.layout.child q (k.inside q h))),p.x.avoid k,p.y.avoid k,disjoint_part u.poolAway (fun q h => u.layout.child q (k.inside q h)),
    ⟨w.valid,fun q h => u.read q (.inr (u.layout.child q (w.inside q h)))⟩,p.z.valid,
    fun q h => u.write q (p.z.writable q h).symm,?_,u.link,u.constants,u.inverse,bound⟩
  intro q h shared
  rcases shared with code | pool | link | left | right
  · exact u.codeFrozen.output u.codeAway p.z q ⟨h,code⟩
  · exact u.poolFrozen.output u.poolAway p.z q ⟨h,pool⟩
  · exact p.z.avoid w q ⟨link,h⟩
  · exact p.first q ⟨h,left⟩
  · exact p.second q ⟨h,right⟩

include u p in
theorem writes (x y : Fr) (hx : residue (byteView s.mem) (leftRegion s).base = encodeValue x)
    (hy : residue (byteView s.mem) (rightRegion s).base = encodeValue y) :
    FieldCall f (resultRegion s) (byteView s.mem) (byteView (execute program s).mem) (x*y) :=
  FieldCall.build ((stack_effect (call u p y hy)).widen u.scratch.inside) (effect (call u p y hy) x y hx hy)

end Crypto.Kzg.ProofImpl.X86_64.Multiply
