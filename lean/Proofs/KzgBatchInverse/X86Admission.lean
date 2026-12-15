import Proofs.KzgBatchInverse.X86Constants
import Proofs.KzgBatchInverse.X86MulCall
import Proofs.KzgBatchInverse.X86Mul

namespace Crypto.Kzg.BatchInverse.X86_64.Multiply
open Crypto.Baseline (Address Region)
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
open Inversion (powerAt Constants)
open Crypto.Keccak256 (byteLength)

def address (base : Address) := Crypto.Kzg.FrPow.X86_64.productBase (powerAt base)

structure Parameters (r : Request) (f : Stack) (base : Address) (auth : Authority) (s : Cpu) : Prop where
  layout : Layout r f
  pc : s.rip = (address base)
  stack : s.regs.get .rsp = f.low - 8#64
  room : 48 ≤ f.child
  live : s.ms = none
  link : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true
  ro : ∀ p, auth.executable p → ¬auth.writable p
  poolAligned : (poolRegion (address base)).base.toNat % 8 = 0
  read : ∀ p, available r f p → canonical p = true ∧ auth.readable p
  write : ∀ p, f.area.Contains p → canonical p = true ∧ auth.writable p

variable {r : Request} {f : Stack} {base : Address} {auth : Authority} {s : Cpu}

theorem admit (c : Constants f base auth s) (h : Parameters r f base auth s) :
    Support r f (address base) auth s := by
  refine ⟨h.layout,h.pc,h.stack,h.room,h.live,h.link,c.product,c.productExtent,?_,h.ro,
    c.mulAway,c.poolAway,⟨c.poolExtent,c.poolRead⟩,h.poolAligned,c.modulusMatches,c.inverseMatches,
    h.read,h.write⟩
  intro p hp
  have hit : (address base).toNat ≤ p.toNat ∧
      p.toNat < (address base).toNat + byteLength Crypto.Kzg.FrMul.x86Instructions := hp
  have bound : (p - address base).toNat < byteLength Crypto.Kzg.FrMul.x86Instructions := by
    rw [BitVec.toNat_sub]
    have := p.isLt
    omega
  have ok := c.productAccess _ bound
  change canonical (address base + BitVec.ofNat 64 (p - address base).toNat) = true ∧
    auth.executable (address base + BitVec.ofNat 64 (p - address base).toNat) at ok
  rw [Crypto.ARM64.Imported.address_reconstruct] at ok
  exact ok

end Crypto.Kzg.BatchInverse.X86_64.Multiply
