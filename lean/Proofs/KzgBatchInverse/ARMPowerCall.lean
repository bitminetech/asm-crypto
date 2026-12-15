import Proofs.KzgBatchInverse.Scratch
import Proofs.KzgBatchInverse.ARMInverse

namespace Crypto.Kzg.BatchInverse.ARM64.Inversion
open Crypto.Kzg.FrPow.ARM64
open Crypto.Kzg.FrInverse (encodeValue encoded_canonical)
open EthLib.Cryptography.Bls (Fr)
open Arm64 (State)
open Crypto.Baseline
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside disjoint_subsets stackRegion stackRegion_valid)
open Crypto.HMACSHA256.ARM64 (frameMem savedRegister writeWords_canRead writeWords_canWrite)
open Crypto.Kzg.FrInverse (oneWords)
open Crypto.Kzg.FrInverse.ARM64 (read_block write_block write_other_word write_other_words)
open Crypto.Kzg.FrSub (modulus modulusWords)
open Crypto.Kzg.FrMul (negInverse)
open Crypto.P256.ModAdd.ARM64 (readLimbs writeLimbs wordAt)


set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

structure PowerSupport (r : Request) (f : Stack) (base : Address) (cpu : State) : Prop where
  layout : Layout r f
  room : 192 ≤ f.child
  sp : cpu.sp = f.low
  src : baseRegion cpu = f.product
  dst : resultRegion cpu = f.inverse
  ready : cpu.status = .Running
  pc : cpu.pc = base
  code : (imageAt base .power).CodeLoaded cpu.mem
  multiply : (imageAt base .product).CodeLoaded cpu.mem
  stackAligned : cpu.spAligned = true
  savedAligned : (cpu.sp - 96#64) &&& 15#64 = 0#64
  returnAligned : (cpu.readReg64 .lr).toNat % 4 = 0
  exponentAligned : (exponentRegion cpu).base.toNat % 8 = 0
  codeValid : (codeRegion base).Valid
  multiplyValid : (multiplyRegion base).Valid
  constantsValid : (constantsRegion base).Valid
  constantsAligned : (constantsRegion base).base.toNat % 8 = 0
  oneValid : (oneRegion base).Valid
  exponentValid : (exponentRegion cpu).Valid
  readExponent : ∀ p, (exponentRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  readOne : ∀ p, (oneRegion base).Contains p → cpu.mem.canRead p 1 = true
  readConstants : ∀ p, (constantsRegion base).Contains p → cpu.mem.canRead p 1 = true
  oneValue : readLimbs cpu.mem (oneRegion base).base = oneWords
  constantsValue : readLimbs cpu.mem (constantsRegion base).base = modulusWords
  inverseValue : cpu.mem.read64 ((constantsRegion base).base + 32#64) = BitVec.ofNat 64 negInverse
  read : ∀ p, f.area.Contains p → cpu.mem.canRead p 1 = true
  write : ∀ p, f.area.Contains p → cpu.mem.canWrite p 1 = true
  codeAway : f.area.Disjoint (codeRegion base)
  mulAway : f.area.Disjoint (multiplyRegion base)
  poolAway : f.area.Disjoint (constantsRegion base)
  oneAway : f.area.Disjoint (oneRegion base)
  expAway : f.area.Disjoint (exponentRegion cpu)

variable {r : Request} {f : Stack} {base : Address} {cpu : State}

theorem PowerSupport.scratch (u : PowerSupport r f base cpu) : Scratch f (scratchRegion cpu) := by
  unfold scratchRegion
  rw [u.sp]
  exact Scratch.slice u.layout.good (below := 192) (Nat.le_refl _) u.room

def powerCall (u : PowerSupport r f base cpu) (x : Fr)
    (hx : residue cpu.mem f.product.base = encodeValue x) : Invocation base := by
  have g := u.layout.good
  have k := u.scratch
  have a : Block r f (baseRegion cpu) := u.src.symm ▸ u.layout.product
  have b : Block r f (resultRegion cpu) := u.dst.symm ▸ u.layout.inverse
  have apart : (baseRegion cpu).Disjoint (resultRegion cpu) := by rw [u.src,u.dst]; exact g.blocks.2.2.1
  have first : ∀ p, (baseRegion cpu).Contains p → f.area.Contains p := by rw [u.src]; exact g.blocks.2.2.2.1
  have last : ∀ p, (resultRegion cpu).Contains p → f.area.Contains p := by rw [u.dst]; exact g.blocks.2.2.2.2.1
  have canonicalInput : residue cpu.mem (baseRegion cpu).base < modulus := by
    rw [u.src,hx]
    exact encoded_canonical x
  refine {
    cpu := cpu
    ready := u.ready
    pc := u.pc
    code := u.code
    multiply := u.multiply
    stackAvailable := by rw [u.sp];exact u.room.trans g.low_room
    stackAligned := u.stackAligned
    savedAligned := u.savedAligned
    returnAligned := u.returnAligned
    inputAligned := a.aligned
    exponentAligned := u.exponentAligned
    resultAligned := b.aligned
    codeValid := u.codeValid
    multiplyValid := u.multiplyValid
    constantsValid := u.constantsValid
    constantsAligned := u.constantsAligned
    oneValid := u.oneValid
    inputValid := a.valid
    exponentValid := u.exponentValid
    resultValid := b.valid
    stackShared := ?_
    resultShared := ?_
    stackResult := k.away b
    readInput := fun q h => u.read q (first q h)
    readExponent := u.readExponent
    readOne := u.readOne
    readConstants := u.readConstants
    readStack := fun q h => u.read q (k.area g q h)
    writeStack := fun q h => u.write q (k.area g q h)
    writeResult := fun q h => u.write q (last q h)
    canonical := canonicalInput
    oneValue := u.oneValue
    constantsValue := u.constantsValue
    inverseValue := u.inverseValue
  }
  · intro p h shared
    have inside := k.area g p h
    rcases shared with code | mul | pool | one | src | exp
    · exact u.codeAway p ⟨inside,code⟩
    · exact u.mulAway p ⟨inside,mul⟩
    · exact u.poolAway p ⟨inside,pool⟩
    · exact u.oneAway p ⟨inside,one⟩
    · exact k.away a p ⟨h,src⟩
    · exact u.expAway p ⟨inside,exp⟩
  · intro p h shared
    have inside := last p h
    rcases shared with code | mul | pool | one | src | exp
    · exact u.codeAway p ⟨inside,code⟩
    · exact u.mulAway p ⟨inside,mul⟩
    · exact u.poolAway p ⟨inside,pool⟩
    · exact u.oneAway p ⟨inside,one⟩
    · exact apart p ⟨src,h⟩
    · exact u.expAway p ⟨inside,exp⟩

end Crypto.Kzg.BatchInverse.ARM64.Inversion
