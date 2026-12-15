import Proofs.KzgBatchInverse.RISCVPowerCall

namespace Crypto.Kzg.BatchInverse.RISCV64.Inversion
open Crypto.Baseline
open Crypto.Kzg.FrPow.RISCV64
open Crypto.Kzg.FrInverse (inverseExponent encodeValue)
open EthLib.Cryptography.Bls (Fr)
open Crypto.RISCV64 (CPU)

set_option maxRecDepth 20000
set_option maxHeartbeats 1500000

structure Support (r : Request) (f : Stack) (base : Address) (s : CPU) : Prop where
  pc : s.pc = base
  code : Crypto.Keccak256.CodeLoaded (readCode s.mem) base Crypto.Kzg.FrInverse.Qualified.riscvPrefix
  align : base.toNat % 2 = 0
  extent : (Inverse.prefixRegion base).Valid
  away : f.area.Disjoint (Inverse.prefixRegion base)
  src : s.reg 10#5 = f.product.base
  dst : s.reg 11#5 = f.inverse.base
  power : PowerSupport r f (Crypto.Kzg.FrInverse.Qualified.RISCV64.powerBase base) (Crypto.Kzg.FrInverse.Qualified.RISCV64.entered s)
  exponent : (exponentAt (Crypto.Kzg.FrInverse.Qualified.RISCV64.entered s)).value = inverseExponent

variable {r : Request} {f : Stack} {base : Address} {s : CPU}

def call (u : Support r f base s) (x : Fr) (hx : residue s.mem f.product.base = encodeValue x) :
    Call base := by
  have g := u.power.layout.good
  have stackAway := disjoint_part u.away (u.power.scratch.area g)
  have destAway : (resultArea (Crypto.Kzg.FrInverse.Qualified.RISCV64.entered s)).Disjoint (Inverse.prefixRegion base) := by
    rw [u.power.dst]
    exact disjoint_part u.away g.blocks.2.2.2.2.1
  have source : residue (Crypto.Kzg.FrInverse.Qualified.RISCV64.entered s).mem f.product.base = encodeValue x := by
    rw [Crypto.Kzg.FrInverse.Qualified.RISCV64.entered_mem]
    exact hx
  exact ⟨s,u.pc,u.code,u.extent,u.align,powerCall u.power x source,rfl,u.exponent,stackAway,destAway⟩

theorem writes (u : Support r f base s) (x : Fr)
    (hx : residue s.mem f.product.base = encodeValue x) :
    FieldCall f f.inverse s.mem (result (call u x hx)).mem x.inverse := by
  have input : residue s.mem (s.reg 10#5) = encodeValue x := by rw [u.src,hx]
  refine ⟨?_,?_⟩
  · rw [← u.dst]
    exact value (call u x hx) x input
  · intro p outside other
    apply frame (call u x hx) p
    · exact fun h => outside (u.power.scratch.inside p h)
    · change ¬ Region.Contains ⟨s.reg 11#5,32⟩ p
      rw [u.dst]
      exact other

end Crypto.Kzg.BatchInverse.RISCV64.Inversion
