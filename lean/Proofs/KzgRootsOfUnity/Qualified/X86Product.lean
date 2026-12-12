import Proofs.KzgRootsOfUnity.Qualified.X86LoopArgs
import Proofs.KzgFrMul.X86Call
import Proofs.KzgFrInverse.Scalar

set_option autoImplicit false

namespace Crypto.Kzg.RootsOfUnity.Qualified.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.P256.ModAdd.X86_64 (readLimbs)
open Crypto.Kzg.FrInverse (encodeValue encode_mul)
open Crypto.Kzg.FrMul (referenceValue pack)
open Crypto.Kzg.FrMul.X86_64 (NativeResult pushed wordsAt outputWord pack_words pushed_words)
open Crypto.P256.ModAdd (Words)
open Crypto.X86_64 (byteView_read64)
open Crypto.HMACSHA256.ARM64 (writeWords_word)
open Crypto.Kzg.FrMul.X86_64 (Inputs CallGrants program stackRegion resultRegion leftRegion rightRegion
  scratchRegion loaded native_result observe image_checked call_grants)
open EthLib.Cryptography.Bls (Fr)

private theorem output_words {s u : Cpu} {answer : Words} (result : NativeResult s u answer)
    (valid : (resultRegion s).Valid) :
    readLimbs u.mem (resultRegion s).base = answer := by
  have word (i : Fin 4) :
      u.mem.readSize .q ((resultRegion s).base + BitVec.ofNat 64 (8 * i.val)) = outputWord answer i.val := by
    rw [byteView_read64, result.memory]
    exact writeWords_word _ _ _ _ _ i.isLt (by decide)
  have a := word 0
  have b := word 1
  have d := word 2
  have e := word 3
  cases answer
  simp [readLimbs, outputWord, byteView_read64] at a b d e ⊢
  exact ⟨a, b, d, e⟩

structure ProductAreas (s : Cpu) : Prop where
  scratch : (scratchRegion s).Valid
  left : (leftRegion s).Valid
  right : (rightRegion s).Valid
  output : (resultRegion s).Valid
  leftSeparate : (scratchRegion s).Disjoint (leftRegion s)
  rightSeparate : (scratchRegion s).Disjoint (rightRegion s)

theorem product_value {s u : Cpu} {answer : Words} (areas : ProductAreas s)
    (native : NativeResult s u answer) (a b : Fr)
    (left : (readLimbs s.mem (leftRegion s).base).value = encodeValue a)
    (right : (readLimbs s.mem (rightRegion s).base).value = encodeValue b) :
    (readLimbs u.mem (resultRegion s).base).value = encodeValue (a * b) := by
  have originalL := pushed_words areas.left areas.scratch areas.leftSeparate (by change 32 ≤ 32; decide)
  have originalR := pushed_words areas.right areas.scratch areas.rightSeparate (by change 32 ≤ 32; decide)
  have numeric := native.value
  change answer.value = referenceValue (pack (wordsAt (pushed s).mem (leftRegion s).base))
    (pack (wordsAt (pushed s).mem (rightRegion s).base)) at numeric
  rw [originalL, originalR, pack_words, pack_words, left, right, encode_mul] at numeric
  rw [output_words native areas.output, numeric]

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
  frame : ∀ p, ¬(scratchRegion s).Contains p → ¬(resultRegion s).Contains p →
    t.mem.read p = s.mem.read p

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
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
  refine ⟨lifted, native.returns, native.live, native.stack, native.rbx, native.rbp, native.r12,
    product_value c.footprint native a b left right, ?_⟩
  intro p scratch dest
  have outside := Crypto.ARM64.Imported.caller_outside_delta _ c.footprint.output p dest
  have stable := Crypto.ARM64.Imported.caller_outside_delta _ c.footprint.scratch p scratch
  have cells := congrArg (fun m : Arm64.Memory => m.cells p) native.memory
  change (Crypto.X86_64.byteView (productOutput s).mem).read8 p = (Crypto.X86_64.byteView s.mem).read8 p
  apply Crypto.ARM64.Imported.read8_of_cell p
  exact cells.trans ((Crypto.HMACSHA256.ARM64.writeWords_outside _ _ _ 4 p outside).trans
    (Crypto.Kzg.FrMul.X86_64.pushed_byte s p stable))

end Crypto.Kzg.RootsOfUnity.Qualified.X86_64
