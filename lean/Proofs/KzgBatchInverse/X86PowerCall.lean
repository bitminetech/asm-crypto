import Proofs.KzgBatchInverse.Scratch
import Proofs.KzgBatchInverse.X86Inverse

namespace Crypto.Kzg.BatchInverse.X86_64.Inversion
open Crypto.Kzg.FrPow.X86_64
open Crypto.Kzg.FrInverse (encodeValue encoded_canonical)
open EthLib.Cryptography.Bls (Fr)
open X86 Crypto.Baseline
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.FrMul (pack negInverse)
open Crypto.Kzg.FrMul.X86_64 (poolRegion correctionConstants constantWord)
open Crypto.Kzg.FrSub (modulus)
open Crypto.Kzg.FrInverse (oneWords)
open Crypto.P256.ModAdd.X86_64 (readLimbs)
open Crypto.Poly1305.X86_64 (CodeAuthority loaded)

open Crypto.X86_64 (byteView)

set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

structure PowerSupport (r : Request) (f : Stack) (base : Address) (authority : Authority) (cpu : Cpu) : Prop where
  layout : Layout r f
  room : 208 ≤ f.child
  sp : cpu.regs.get .rsp = f.low - 8#64
  src : inputArea cpu = f.product
  dst : outputArea cpu = f.inverse
  pc : cpu.rip = base
  live : cpu.ms = none
  code : ∀ w : Wrapper, loaded w.bytes (w.address base) cpu
  codeExtent : ∀ w : Wrapper, (codeArea w base).Valid
  codeAccess : ∀ (w : Wrapper) i, i < byteLength w.bytes →
    canonical (w.address base + BitVec.ofNat 64 i) = true ∧ authority.executable (w.address base + BitVec.ofNat 64 i)
  product : Crypto.Kzg.FrMul.X86_64.loaded (multiplyAddress base) cpu
  productExtent : (multiplyArea base).Valid
  productAccess : ∀ i, i < byteLength mulInstructions →
    canonical (multiplyAddress base + BitVec.ofNat 64 i) = true ∧ authority.executable (multiplyAddress base + BitVec.ofNat 64 i)
  returnTarget : canonical (cpu.mem.readSize .q (cpu.regs.get .rsp)) = true
  oneExtent : (linkedOne base).Valid
  oneRead : ∀ p, (linkedOne base).Contains p → canonical p = true ∧ authority.readable p
  oneMatch : readLimbs cpu.mem (linkedOne base).base = oneWords
  expExtent : (exponentInput cpu).Valid
  expRead : ∀ p, (exponentInput cpu).Contains p → canonical p = true ∧ authority.readable p
  poolExtent : (poolRegion (multiplyAddress base)).Valid
  poolRead : ∀ p, (poolRegion (multiplyAddress base)).Contains p → canonical p = true ∧ authority.readable p
  modulusMatches : pack (correctionConstants cpu (multiplyAddress base)) = modulus
  inverseMatches : constantWord cpu (multiplyAddress base) 32 = BitVec.ofNat 64 negInverse
  read : ∀ p, f.area.Contains p → canonical p = true ∧ authority.readable p
  write : ∀ p, f.area.Contains p → canonical p = true ∧ authority.writable p
  codeAway : ∀ w, f.area.Disjoint (codeArea w base)
  mulAway : f.area.Disjoint (multiplyArea base)
  poolAway : f.area.Disjoint (poolRegion (multiplyAddress base))
  oneAway : f.area.Disjoint (linkedOne base)
  expAway : f.area.Disjoint (exponentInput cpu)

variable {r : Request} {f : Stack} {base : Address} {cpu : Cpu} {authority : Authority}

theorem PowerSupport.scratch (u : PowerSupport r f base authority cpu) : Scratch f (totalStack cpu) := by
  unfold totalStack
  rw [u.sp]
  exact Scratch.below u.layout.good u.room

def powerCall (u : PowerSupport r f base authority cpu) (x : Fr)
    (hx : residue (byteView cpu.mem) f.product.base = encodeValue x) : Invocation base := by
  have g := u.layout.good
  have k := u.scratch
  have a : Block r f (inputArea cpu) := u.src.symm ▸ u.layout.product
  have b : Block r f (outputArea cpu) := u.dst.symm ▸ u.layout.inverse
  have apart : (inputArea cpu).Disjoint (outputArea cpu) := by rw [u.src,u.dst]; exact g.blocks.2.2.1
  have first : ∀ p, (inputArea cpu).Contains p → f.area.Contains p := by rw [u.src]; exact g.blocks.2.2.2.1
  have last : ∀ p, (outputArea cpu).Contains p → f.area.Contains p := by rw [u.dst]; exact g.blocks.2.2.2.2.1
  have canonicalInput : residue (byteView cpu.mem) (inputArea cpu).base < modulus := by
    rw [u.src,hx]
    exact encoded_canonical x
  have link : Scratch f (linkedReturn cpu) := by
    unfold linkedReturn
    rw [u.sp]
    exact Scratch.link g (by have := u.room;omega)
  have separated : (totalStack cpu).Disjoint (linkedReturn cpu) := by
    unfold totalStack linkedReturn
    rw [u.sp]
    exact Scratch.split g u.room
  refine {
    cpu := cpu
    authority := authority
    pc := u.pc
    live := u.live
    code := u.code
    codeExtent := u.codeExtent
    codeAccess := u.codeAccess
    product := u.product
    productExtent := u.productExtent
    productAccess := u.productAccess
    stackAvailable := by rw [u.sp];exact u.layout.link_room u.room
    stackAligned := by rw [u.sp];exact u.layout.link_aligned
    stackRead := fun q h => u.read q (k.area g q h)
    stackWrite := fun q h => u.write q (k.area g q h)
    returnExtent := link.valid
    returnRead := fun q h => u.read q (link.area g q h)
    returnTarget := u.returnTarget
    returnSeparate := separated
    outputReturn := flip_disjoint (link.away b)
    inputExtent := a.valid
    inputRead := fun q h => u.read q (first q h)
    outputExtent := b.valid
    outputWrite := fun q h => u.write q (last q h)
    stackInput := k.away a
    stackOutput := k.away b
    oneExtent := u.oneExtent
    oneRead := u.oneRead
    oneMatch := u.oneMatch
    stackOne := disjoint_part u.oneAway (k.area g)
    expExtent := u.expExtent
    expRead := u.expRead
    stackExp := disjoint_part u.expAway (k.area g)
    poolExtent := u.poolExtent
    poolRead := u.poolRead
    modulusMatches := u.modulusMatches
    inverseMatches := u.inverseMatches
    stackPool := disjoint_part u.poolAway (k.area g)
    canonicalInput := canonicalInput
    partition := ?_
  }
  intro p h shared
  have inside := h.elim (k.area g p) (last p)
  rcases shared with ⟨w,code⟩ | mul | ret | one | exp | pool | src
  · exact u.codeAway w p ⟨inside,code⟩
  · exact u.mulAway p ⟨inside,mul⟩
  · exact h.elim (fun atStack => separated p ⟨atStack,ret⟩) (fun dst => link.away b p ⟨ret,dst⟩)
  · exact u.oneAway p ⟨inside,one⟩
  · exact u.expAway p ⟨inside,exp⟩
  · exact u.poolAway p ⟨inside,pool⟩
  · exact h.elim (fun atStack => k.away a p ⟨atStack,src⟩) (fun dst => apart p ⟨src,dst⟩)

end Crypto.Kzg.BatchInverse.X86_64.Inversion
