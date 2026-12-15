import Proofs.KzgBatchInverse.ARMPowerCall

namespace Crypto.Kzg.BatchInverse.ARM64.Inversion
open Crypto.Baseline
open Crypto.Kzg.FrPow.ARM64
open Crypto.Kzg.FrInverse (inverseExponent encodeValue)
open EthLib.Cryptography.Bls (Fr)
open Arm64 (State)

set_option maxRecDepth 20000
set_option maxHeartbeats 1500000

structure Support (r : Request) (f : Stack) (base : Address) (s : State) : Prop where
  pc : s.pc = base
  code : (Crypto.Kzg.FrInverse.Qualified.ARM64.inverseImage base).CodeLoaded s.mem
  extent : (Crypto.Kzg.FrInverse.Qualified.ARM64.codeRegion base).Valid
  away : f.area.Disjoint (Crypto.Kzg.FrInverse.Qualified.ARM64.codeRegion base)
  src : s.readReg64 .x0 = f.product.base
  dst : s.readReg64 .x1 = f.inverse.base
  power : PowerSupport r f (Crypto.Kzg.FrInverse.Qualified.ARM64.power base) (Crypto.Kzg.FrInverse.Qualified.ARM64.entered s)
  exponent : (exponentAt (Crypto.Kzg.FrInverse.Qualified.ARM64.entered s)).value = inverseExponent

variable {r : Request} {f : Stack} {base : Address} {s : State}

def call (u : Support r f base s) (x : Fr) (hx : residue s.mem f.product.base = encodeValue x) :
    Call base := by
  have g := u.power.layout.good
  have stackAway := disjoint_part u.away (u.power.scratch.area g)
  have destAway : (resultRegion (Crypto.Kzg.FrInverse.Qualified.ARM64.entered s)).Disjoint (Crypto.Kzg.FrInverse.Qualified.ARM64.codeRegion base) := by
    rw [u.power.dst]
    exact disjoint_part u.away g.blocks.2.2.2.2.1
  exact ⟨s,u.pc,u.code,u.extent,powerCall u.power x hx,rfl,u.exponent,flip_disjoint stackAway,flip_disjoint destAway⟩

theorem writes (u : Support r f base s) (x : Fr)
    (hx : residue s.mem f.product.base = encodeValue x) :
    FieldCall f f.inverse s.mem (result (call u x hx)).mem x.inverse := by
  have input : residue s.mem (s.readReg64 .x0) = encodeValue x := by rw [u.src,hx]
  refine ⟨?_,?_⟩
  · rw [← u.dst]
    exact value (call u x hx) x input
  · intro p outside other
    apply frame (call u x hx) p
    · exact fun h => outside (u.power.scratch.inside p h)
    · change ¬ Region.Contains ⟨s.readReg64 .x1,32⟩ p
      rw [u.dst]
      exact other

end Crypto.Kzg.BatchInverse.ARM64.Inversion
