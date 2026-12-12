import Proofs.KzgFrPow.X86ProductRun
import Proofs.HMACSHA256.RegionSlice

set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

namespace Crypto.Kzg.FrPow.X86_64

open X86 Crypto.Baseline
open Crypto.Poly1305.X86_64 (CodeAuthority loaded)
open Crypto.P256.ModAdd.X86_64 (readLimbs)
open Crypto.Kzg.FrMul.X86_64 (Inputs CallGrants NativeResult scratchRegion stackRegion resultRegion leftRegion rightRegion)
open EthLib.Cryptography.Bls (Fr)

def accumulator (s : Cpu) := s.regs.get .rsp
def copyAddress (s : Cpu) := s.regs.get .rsp + 32#64

structure RoundProductReady (site : ProductSite) (base : Val) (authority : Authority) (s : Cpu) : Prop where
  pc : s.rip = base + BitVec.ofNat 64 site.offset
  alive : s.ms = none
  code : loaded Wrapper.power.bytes (Wrapper.power.address base) s
  powerExec : CodeAuthority Wrapper.power.bytes (Wrapper.power.address base) authority
  productCode : Crypto.Kzg.FrMul.X86_64.loaded (multiplyAddress base) s
  productExec : CodeAuthority mulInstructions (multiplyAddress base) authority
  enterGrants : PowGrants authority site.callCode s
  target : canonical (productBase base) = true
  continuation : canonical (site.return base) = true
  inputs : Inputs (site.callee s) (productBase base)
  operandGrants : CallGrants authority (productBase base) (site.callee s)
  productAreas : ProductAreas (site.callee s)
  stackRegionValid : (stackRegion (site.callee s)).Valid
  noAlias : (stackRegion (site.callee s)).Disjoint (resultRegion (site.callee s))

structure ProductRegisters (site : ProductSite) (base : Val) (s t : Cpu) : Prop where
  pc : t.rip = site.return base
  alive : t.ms = none
  stack : t.regs.get .rsp = s.regs.get .rsp
  destination : t.regs.get .rbx = s.regs.get .rbx
  exponent : t.regs.get .rbp = s.regs.get .rbp
  counter : t.regs.get .r12 = s.regs.get .r12

theorem ProductSite.entry_keeps (site : ProductSite) {base : Val} {s : Cpu}
    (pc : s.rip = base + BitVec.ofNat 64 site.offset) (live : s.ms = none)
    (target : canonical (productBase base) = true) :
    (site.callee s).regs.get .rbx = s.regs.get .rbx ∧ (site.callee s).regs.get .rbp = s.regs.get .rbp ∧
      (site.callee s).regs.get .r12 = s.regs.get .r12 := by
  have c := site.callee_effect s pc live target
  cases site <;>
    simp (config := {decide := true}) [c, ProductSite.prepare, ProductSite.preparation, ProductSite.right, ProductSite.left, ProductSite.output, stackPointer,
      Crypto.ChaCha20.X86_64.execute, Crypto.HMACSHA256.X86_64.lea_stack, live,
      Regs.get_set_ne, Regs.get_set_same]

theorem RoundProductReady.retire_registers {site : ProductSite} {base : Val} {authority : Authority}
    {s : Cpu} (ready : RoundProductReady site base authority s) :
    NativeResult (site.callee s) (site.result s) (site.answer s) ∧ ProductRegisters site base s (site.result s) := by
  have entered := site.enter ready.pc ready.alive ready.target
  obtain ⟨native, atReturn, stack⟩ :=
    site.run entered ready.inputs ready.stackRegionValid ready.productAreas.output ready.noAlias ready.continuation
  obtain ⟨dest, exponent, counter⟩ := site.entry_keeps ready.pc ready.alive ready.target
  exact ⟨native, ⟨atReturn, native.live, stack, native.rbx.trans dest, native.rbp.trans exponent, native.r12.trans counter⟩⟩

theorem RoundProductReady.linked {site : ProductSite} {base : Val} {authority : Authority} {s : Cpu}
    (ready : RoundProductReady site base authority s) :
    LinkedReplay base authority s (site.events s) (site.result s) :=
  site.linked_product_trace ready.pc ready.code ready.powerExec ready.productCode ready.productExec ready.enterGrants
    (site.enter ready.pc ready.alive ready.target).pc (site.enter ready.pc ready.alive ready.target).live ready.inputs ready.operandGrants ready.retire_registers.2.alive

end Crypto.Kzg.FrPow.X86_64
