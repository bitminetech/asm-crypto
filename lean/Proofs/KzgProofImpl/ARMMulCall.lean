import Proofs.KzgProofImpl.Frozen
import Proofs.KzgG1Lincomb.Protect
import Proofs.KzgProofImpl.Triple
import Proofs.KzgBatchInverse.ARMMul

namespace Crypto.Kzg.ProofImpl.ARM64.Multiply
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchInverse (Stack Scratch FieldCall residue disjoint_part)
open Crypto.Kzg.BatchInverse.ARM64.Multiply (effect)
open Crypto.Kzg.FrMul.ARM64
open Crypto.Kzg.FrMul (negInverse)
open Crypto.Kzg.FrSub (modulus modulusWords)
open Crypto.Kzg.FrInverse (encodeValue encoded_canonical)
open EthLib.Cryptography.Bls (Fr)
open Arm64 (State)
open Crypto.P256.ModAdd.ARM64 (readLimbs)

set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
variable {r : Request} {f : Stack} {base : Address} {s : State}

structure Support (r : Request) (f : Stack) (base : Address) (s : State) : Prop where
  layout : Layout r f
  pc : s.pc = base
  stack : s.sp = f.low
  live : s.status = .Running
  align : s.spAligned = true
  link : (s.readReg64 .lr).toNat % 4 = 0
  code : (Crypto.Kzg.FrMul.ARM64.program base).CodeLoaded s.mem
  extent : (programRegion base).Valid
  codeAway : f.area.Disjoint (programRegion base)
  poolAway : f.area.Disjoint (modulusRegion base)
  pool : Readable (modulusRegion base) s.mem
  poolAligned : (modulusRegion base).base.toNat % 8 = 0
  constants : readLimbs s.mem (modulusRegion base).base = modulusWords
  inverse : s.mem.read64 ((modulusRegion base).base + 32#64) = BitVec.ofNat 64 negInverse
  read : ∀ p, available r f p → s.mem.canRead p 1 = true
  codeFrozen : Frozen r (programRegion base)
  poolFrozen : Frozen r (modulusRegion base)
  write : ∀ p, f.area.Contains p ∨ r.writable p → s.mem.canWrite p 1 = true

abbrev ArgsAt (r : Request) (f : Stack) (s : State) :=
  Triple r f (leftRegion s) (rightRegion s) (resultRegion s)

variable (u : Support r f base s) (p : ArgsAt r f s)

def call (u : Support r f base s) (p : ArgsAt r f s) (y : Fr)
    (hy : residue s.mem (rightRegion s).base = encodeValue y) : Invocation base := by
  have bound : residue s.mem (rightRegion s).base < modulus := hy.symm ▸ encoded_canonical y
  exact ⟨s,u.pc,u.live,u.code,u.extent,u.align,u.link,p.z.aligned,p.x.aligned,p.y.aligned,u.poolAligned,
    ⟨p.x.valid,fun q h => u.read q (p.x.readable q h)⟩,⟨p.y.valid,fun q h => u.read q (p.y.readable q h)⟩,
    u.pool,u.constants,u.inverse,p.z.valid,u.codeFrozen.output u.codeAway p.z,u.poolFrozen.output u.poolAway p.z,
    fun q h => u.write q (p.z.writable q h).symm,p.first,p.second,bound⟩

include u p in
theorem writes (x y : Fr) (hx : residue s.mem (leftRegion s).base = encodeValue x)
    (hy : residue s.mem (rightRegion s).base = encodeValue y) :
    FieldCall f (resultRegion s) s.mem (execute s).mem (x*y) :=
  FieldCall.build (.refl _ _) (effect (call u p y hy) x y hx hy)

end Crypto.Kzg.ProofImpl.ARM64.Multiply
