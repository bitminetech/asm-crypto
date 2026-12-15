import Proofs.KzgBatchInverse.Scratch
import Proofs.KzgBatchInverse.RISCVInverse

namespace Crypto.Kzg.BatchInverse.RISCV64.Inversion
open Crypto.Kzg.FrPow.RISCV64
open Crypto.Kzg.FrInverse (encodeValue encoded_canonical)
open EthLib.Cryptography.Bls (Fr)
open Crypto.Baseline
open Crypto.Kzg.FrInverse (oneWords)
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Keccak256 (byteLength)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.Kzg.FrSub (modulus modulusWords)
open Crypto.Kzg.FrMul (negInverse)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.Poly1305.RISCV64 (CodeGrants)


set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

structure PowerSupport (r : Request) (f : Stack) (base : Address) (cpu : CPU) : Prop where
  layout : Layout r f
  room : 288 ≤ f.child
  sp : cpu.reg 2#5 = f.low
  src : sourceArea cpu = f.product
  dst : resultArea cpu = f.inverse
  pc : cpu.pc = base
  code : LinkedCodeLoaded base cpu.mem
  codeValid : ∀ r : Routine, (codeArea base r).Valid
  exec : ∀ r : Routine, cpu.mem.canExec (codeArea base r).base (codeArea base r).bytes = true
  codeAlignment : ∀ r : Routine, (r.address base).toNat % 2 = 0
  returnAligned : (cpu.reg 1#5).toNat % 2 = 0
  exponentExtent : (exponentInput cpu).Valid
  exponentAligned : (exponentInput cpu).base.toNat % 8 = 0
  exponentRead : ∀ p, (exponentInput cpu).Contains p → cpu.mem.canRead p 1 = true
  oneExtent : (linkedOne base).Valid
  oneAligned : (linkedOne base).base.toNat % 8 = 0
  oneRead : ∀ p, (linkedOne base).Contains p → cpu.mem.canRead p 1 = true
  oneMatch : readLimbs cpu.mem (linkedOne base).base = oneWords
  poolExtent : (modulusArea base).Valid
  poolAligned : (modulusArea base).base.toNat % 8 = 0
  poolRead : ∀ p, (modulusArea base).Contains p → cpu.mem.canRead p 1 = true
  modulusMatch : readLimbs cpu.mem (modulusArea base).base = modulusWords
  inverseMatch : cpu.mem.read64 ((modulusArea base).base + 32#64) = BitVec.ofNat 64 negInverse
  read : ∀ p, f.area.Contains p → cpu.mem.canRead p 1 = true
  write : ∀ p, f.area.Contains p → cpu.mem.canWrite p 1 = true
  codeAway : ∀ i, f.area.Disjoint (codeArea base i)
  poolAway : f.area.Disjoint (modulusArea base)
  oneAway : f.area.Disjoint (linkedOne base)
  expAway : f.area.Disjoint (exponentInput cpu)

variable {r : Request} {f : Stack} {base : Address} {cpu : CPU}

theorem PowerSupport.scratch (u : PowerSupport r f base cpu) : Scratch f (totalStack cpu) := by
  unfold totalStack
  rw [u.sp]
  exact Scratch.slice u.layout.good (below := 288) (Nat.le_refl _) u.room

def powerCall (u : PowerSupport r f base cpu) (x : Fr)
    (hx : residue cpu.mem f.product.base = encodeValue x) : Invocation base := by
  have g := u.layout.good
  have k := u.scratch
  have a : Block r f (sourceArea cpu) := u.src.symm ▸ u.layout.product
  have b : Block r f (resultArea cpu) := u.dst.symm ▸ u.layout.inverse
  have apart : (sourceArea cpu).Disjoint (resultArea cpu) := by rw [u.src,u.dst]; exact g.blocks.2.2.1
  have first : ∀ p, (sourceArea cpu).Contains p → f.area.Contains p := by rw [u.src]; exact g.blocks.2.2.2.1
  have last : ∀ p, (resultArea cpu).Contains p → f.area.Contains p := by rw [u.dst]; exact g.blocks.2.2.2.2.1
  have canonicalInput : residue cpu.mem (sourceArea cpu).base < modulus := by
    rw [u.src,hx]
    exact encoded_canonical x
  refine {
    cpu := cpu
    pc := u.pc
    code := u.code
    codeValid := u.codeValid
    exec := u.exec
    codeAlignment := u.codeAlignment
    stackAvailable := by rw [u.sp];exact u.room.trans g.low_room
    stackAligned := by rw [u.sp];exact u.layout.stack
    returnAligned := u.returnAligned
    sourceExtent := a.valid
    resultExtent := b.valid
    sourceAligned := a.aligned
    resultAligned := b.aligned
    sourceRead := fun q h => u.read q (first q h)
    resultWrite := fun q h => u.write q (last q h)
    stackRead := fun q h => u.read q (k.area g q h)
    stackWrite := fun q h => u.write q (k.area g q h)
    stackSource := k.away a
    stackResult := k.away b
    exponentExtent := u.exponentExtent
    exponentAligned := u.exponentAligned
    exponentRead := u.exponentRead
    stackExponent := disjoint_part u.expAway (k.area g)
    oneExtent := u.oneExtent
    oneAligned := u.oneAligned
    oneRead := u.oneRead
    oneMatch := u.oneMatch
    stackOne := disjoint_part u.oneAway (k.area g)
    poolExtent := u.poolExtent
    poolAligned := u.poolAligned
    poolRead := u.poolRead
    modulusMatch := u.modulusMatch
    inverseMatch := u.inverseMatch
    stackPool := disjoint_part u.poolAway (k.area g)
    canonical := canonicalInput
    sourceResult := apart
    exponentResult := flip_disjoint (disjoint_part u.expAway last)
    stackCode := fun i => disjoint_part (u.codeAway i) (k.area g)
    resultCode := fun i => disjoint_part (u.codeAway i) last
    resultOne := disjoint_part u.oneAway last
    resultPool := disjoint_part u.poolAway last
  }

end Crypto.Kzg.BatchInverse.RISCV64.Inversion
