import Proofs.KzgRootsOfUnity.X86LoopArgs
import Proofs.KzgFrInverse.X86ProductTrace

set_option autoImplicit false

namespace Crypto.Kzg.RootsOfUnity.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.P256.ModAdd.X86_64 (readLimbs)
open Crypto.Kzg.FrInverse (encodeValue)
open Crypto.Kzg.FrInverse.X86_64 (ProductAreas product_value)
open Crypto.Kzg.FrMul.X86_64 (Inputs CallGrants program stackRegion resultRegion leftRegion rightRegion
  scratchRegion loaded native_result observe image_checked call_grants)
open EthLib.Cryptography.Bls (Fr)

structure ProductData (base : Val) (authority : Authority) (s : Cpu) : Prop where
  footprint : ProductAreas s
  stack : (stackRegion s).Valid
  separate : (stackRegion s).Disjoint (resultRegion s)
  inputs : Inputs s (multiplyBase base)
  code : loaded (multiplyBase base) s
  executeCode : CodeAuthority Crypto.Kzg.FrMul.x86Instructions (multiplyBase base) authority
  data : CallGrants authority (multiplyBase base) s
  link : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true

def productOutput (s : Cpu) := execute program s

structure ProductResult (base : Val) (authority : Authority) (s t : Cpu) (a b : Fr) : Prop where
  path : LinkedReplay base authority s (observe program s) t
  pc : t.rip = s.mem.readSize .q (s.regs.get .rsp)
  live : t.ms = none
  stack : t.regs.get .rsp = s.regs.get .rsp + 8#64
  rbx : t.regs.get .rbx = s.regs.get .rbx
  rbp : t.regs.get .rbp = s.regs.get .rbp
  r12 : t.regs.get .r12 = s.regs.get .r12
  value : (readLimbs t.mem (resultRegion s).base).value = encodeValue (a * b)

set_option maxRecDepth 12000 in
theorem ProductData.execute {base : Val} {authority : Authority} {s : Cpu}
    (c : ProductData base authority s) (a b : Fr)
    (left : (readLimbs s.mem (leftRegion s).base).value = encodeValue a)
    (right : (readLimbs s.mem (rightRegion s).base).value = encodeValue b) :
    ProductResult base authority s (productOutput s) a b := by
  have native := native_result s (multiplyBase base) c.inputs c.stack c.footprint.output c.separate c.link
  have pc : s.rip = multiplyBase base + BitVec.ofNat 64 0 := by simpa using c.inputs.entry
  obtain ⟨events, path⟩ := Crypto.Kzg.FrMul.X86_64.fragment_replay image_checked pc c.code c.executeCode
    (call_grants c.inputs c.data) native.live
  have lifted : LinkedReplay base authority s events (productOutput s) := of_multiply path
  rw [path.observes] at lifted
  exact ⟨lifted, native.returns, native.live, native.stack, native.rbx, native.rbp, native.r12,
    product_value c.footprint native a b left right⟩

end Crypto.Kzg.RootsOfUnity.X86_64
