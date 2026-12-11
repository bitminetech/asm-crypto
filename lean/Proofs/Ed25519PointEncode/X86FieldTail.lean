import Proofs.Ed25519PointEncode.X86TailReplay
import Proofs.Ed25519PointEncode.X86PowerCaller

namespace Crypto.Ed25519.PointEncode.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.HMACSHA256.X86_64 (direct_call store64_outside)
open Crypto.Ed25519.PublicKey.X86_64 (fragment_keepsOtherText)
open Crypto.ARM64.Imported (address_reconstruct caller_region_contains_offset caller_outside_delta)
open Crypto.Ed25519.PointEncode.ARM64 (slice slice_valid slice_inside)
open Crypto.Keccak256 (byteLength)

structure FieldTail {base : Val} (c : Invocation base) (stage : FieldStage) (s : Cpu) : Prop where
  pc : s.rip = base + BitVec.ofNat 64 stage.offset
  encoder : loaded encodeImage base s
  multiply : loaded Crypto.Ed25519.FePow.X86_64.childInstructions (multiplyBase base) s
  freeze : loaded Crypto.Ed25519.Freeze.x86Instructions (freezeBase base) s
  live : s.ms = none
  stack : s.regs.get .rsp = c.cpu.regs.get .rsp - 152#64
  point : s.regs.get .rbp = (inputRegion c.cpu).base
  destination : s.regs.get .rbx = (outputRegion c.cpu).base

set_option maxRecDepth 12000 in
theorem FieldTail.targetCanonical {base : Val} {c : Invocation base} {stage : FieldStage} {s : Cpu}
    (_ : FieldTail c stage s) : canonical (base + BitVec.ofNat 64 stage.targetOffset) = true := by
  have mul : 0 < byteLength Crypto.Ed25519.FePow.X86_64.childInstructions := by decide +kernel
  have freeze : 0 < byteLength Crypto.Ed25519.Freeze.x86Instructions := by decide +kernel
  have mulBase : canonical (multiplyBase base) = true := by
    simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] using (c.multiplierCode.code 0 mul).1
  have freezeBaseCanonical : canonical (freezeBase base) = true := by
    simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] using (c.freezeCode.code 0 freeze).1
  cases stage
  · exact mulBase
  · exact mulBase
  · exact freezeBaseCanonical
  · exact freezeBaseCanonical

theorem FieldTail.calledView {base : Val} {c : Invocation base} {stage : FieldStage} {s : Cpu}
    (tail : FieldTail c stage s) : FieldCallState stage base s (stage.called s) :=
  stage.calledEffect c tail.pc tail.encoder tail.live tail.stack tail.targetCanonical

theorem FieldTail.callMemory {base : Val} {c : Invocation base} {stage : FieldStage} {s : Cpu}
    (tail : FieldTail c stage s) :
    (stage.called s).mem =
      s.mem.writeSize .q ((slice (stackRegion c.cpu) 232 8).base)
        (base + BitVec.ofNat 64 (stage.callOffset + 5)) := by
  let ready := run stage.arguments s
  have args := stage.argumentEffect s tail.live
  have call : stage.called s = (ready.push .q (ready.rip + 5#64)).setRip
      (ready.rip + 5#64 + stage.displacement) :=
    direct_call _ _ args.live ((stage.callTarget tail.pc tail.live).symm ▸ tail.targetCanonical)
  rw [call]
  change ready.mem.writeSize .q (ready.regs.get .rsp - 8#64) (ready.rip + 5#64) = _
  rw [args.memory, args.stack, tail.stack, stage.callSite tail.pc tail.live, BitVec.add_assoc]
  have link : c.cpu.regs.get .rsp - 152#64 - 8#64 = (slice (stackRegion c.cpu) 232 8).base := by
    change c.cpu.regs.get .rsp - 152#64 - 8#64 = c.cpu.regs.get .rsp - 392#64 + 232#64
    bv_omega
  rw [link, ← show BitVec.ofNat 64 5 = 5#64 from rfl, ← BitVec.ofNat_add]

theorem FieldTail.callKeepsOutside {base : Val} {c : Invocation base} {stage : FieldStage} {s : Cpu}
    (tail : FieldTail c stage s) (p : Val) (away : ¬(stackRegion c.cpu).Contains p) :
    (stage.called s).mem.read p = s.mem.read p := by
  rw [tail.callMemory]
  apply store64_outside
  have valid : (slice (stackRegion c.cpu) 232 8).Valid := slice_valid c.stackValid (by simp [stackRegion]) (by decide)
  exact caller_outside_delta _ valid p (fun h =>
    away (slice_inside c.stackValid (by simp [stackRegion]) (by decide) p h))

theorem FieldTail.callKeepsCode {base pc : Val} {c : Invocation base} {stage : FieldStage} {s : Cpu}
    (tail : FieldTail c stage s) {image : List (Array UInt8)} {region : Region}
    (valid : region.Valid) (start : region.base = pc) (size : region.bytes = byteLength image)
    (held : ∀ p, region.Contains p → readFootprint base c.cpu p)
    (text : loaded image pc s) : loaded image pc (stage.called s) := by
  intro i hi
  have inCode := caller_region_contains_offset _ valid i (size.symm ▸ hi)
  rw [start] at inCode
  have kept := tail.callKeepsOutside _ (fun stack => c.stackShared _ stack (held _ inCode))
  exact (congrArg UInt8.ofBitVec kept).trans (text i hi)

theorem FieldTail.returnCanonical {base : Val} {c : Invocation base} {stage : FieldStage} {s : Cpu}
    (tail : FieldTail c stage s) :
    canonical ((stage.called s).mem.readSize .q ((stage.called s).regs.get .rsp)) = true := by
  rw [tail.calledView.returnWord]
  have inside : stage.callOffset + 5 < byteLength encodeImage := by cases stage <;> decide +kernel
  exact (c.encodingCode.code _ inside).1

end Crypto.Ed25519.PointEncode.X86_64
