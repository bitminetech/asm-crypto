import Proofs.KzgBatchInverse.X86PowerCall

namespace Crypto.Kzg.BatchInverse.X86_64.Inversion
open Crypto.Baseline
open Crypto.Kzg.FrPow.X86_64
open Crypto.Kzg.FrInverse (inverseExponent encodeValue)
open EthLib.Cryptography.Bls (Fr)
open X86
open Crypto.X86_64 (byteView)

set_option maxRecDepth 20000
set_option maxHeartbeats 1500000

structure Support (r : Request) (f : Stack) (base : Address) (auth : Authority) (s : Cpu) : Prop where
  pc : s.rip = base
  code : Crypto.Poly1305.X86_64.loaded Crypto.Kzg.FrInverse.Qualified.x86Prefix base s
  exec : ∀ i < 15, canonical (base + BitVec.ofNat 64 i) = true ∧ auth.executable (base + BitVec.ofNat 64 i)
  extent : (Inverse.codeArea base).Valid
  away : f.area.Disjoint (Inverse.codeArea base)
  src : s.regs.get .rdi = f.product.base
  dst : s.regs.get .rsi = f.inverse.base
  power : PowerSupport r f (Inverse.powerBase base) auth (Inverse.entered base s)
  exponent : (exponentAt (Inverse.entered base s)).value = inverseExponent

variable {r : Request} {f : Stack} {base : Address} {auth : Authority} {s : Cpu}

def call (u : Support r f base auth s) (x : Fr) (hx : residue (byteView s.mem) f.product.base = encodeValue x) :
    Call base := by
  have g := u.power.layout.good
  have stackAway := disjoint_part u.away (u.power.scratch.area g)
  have destAway : (outputArea (Inverse.entered base s)).Disjoint (Inverse.codeArea base) := by
    rw [u.power.dst]
    exact disjoint_part u.away g.blocks.2.2.2.2.1
  exact ⟨s,u.pc,powerCall u.power x hx,rfl,u.code,u.extent,u.exec,
    flip_disjoint stackAway,flip_disjoint destAway,u.exponent⟩

theorem writes (u : Support r f base auth s) (x : Fr)
    (hx : residue (byteView s.mem) f.product.base = encodeValue x) :
    FieldCall f f.inverse (byteView s.mem) (byteView (result (call u x hx)).mem) x.inverse := by
  have input : residue (byteView s.mem) (s.regs.get .rdi) = encodeValue x := by rw [u.src,hx]
  refine ⟨?_,?_⟩
  · rw [← u.dst]
    exact value (call u x hx) x input
  · intro p outside other
    apply frame (call u x hx) p
    · exact fun h => outside (u.power.scratch.inside p h)
    · change ¬ Region.Contains ⟨s.regs.get .rsi,32⟩ p
      rw [u.dst]
      exact other

end Crypto.Kzg.BatchInverse.X86_64.Inversion
