import Proofs.KzgFrPow.X86Fragments
import Proofs.KzgFrInverse.Scalar

set_option maxRecDepth 16000

namespace Crypto.Kzg.FrPow.X86_64

open X86 Crypto.Baseline
open Crypto.Kzg.FrInverse (encodeValue encode_mul)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Kzg.FrMul (referenceValue pack)
open Crypto.Kzg.FrMul.X86_64
  (Inputs NativeResult CallGrants scratchRegion resultRegion leftRegion rightRegion
   pushed wordsAt outputWord pack_words pushed_words fragment_replay image_checked call_grants)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModAdd.X86_64 (readLimbs)
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.HMACSHA256.ARM64 (writeWords_word)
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

theorem multiply_replays {base : Val} {authority : Authority} (s : Cpu)
    (pc : s.rip = multiplyAddress base)
    (code : Crypto.Kzg.FrMul.X86_64.loaded (multiplyAddress base) s)
    (exec : Crypto.Poly1305.X86_64.CodeAuthority mulInstructions (multiplyAddress base) authority)
    (inputs : Inputs s (multiplyAddress base)) (grants : CallGrants authority (multiplyAddress base) s)
    (alive : (execute Crypto.Kzg.FrMul.X86_64.program s).ms = none) :
    LinkedReplay base authority s (Crypto.Kzg.FrMul.X86_64.observe Crypto.Kzg.FrMul.X86_64.program s)
      (execute Crypto.Kzg.FrMul.X86_64.program s) := by
  have atEntry : s.rip = multiplyAddress base + BitVec.ofNat 64 0 := by simpa using pc
  obtain ⟨events, path⟩ := Crypto.Kzg.FrMul.X86_64.fragment_replay image_checked atEntry code exec (call_grants inputs grants) alive
  exact path.observes ▸ of_multiply path


open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (CodeAuthority localAccesses loaded execute_append)

open Crypto.Kzg.FrMul.X86_64 (Inputs CallGrants program)

def ProductSite.result (site : ProductSite) (s : Cpu) := execute program (site.callee s)

def ProductSite.callCode (site : ProductSite) := site.preparation ++ [site.instruction]

theorem ProductSite.call_checked (site : ProductSite) :
    Wrapper.power.checkFragment site.offset site.callCode = true := by cases site <;> decide +kernel

theorem ProductSite.entry_replay (site : ProductSite) {base : Val} {auth : Authority} {s : Cpu}
    (pc : s.rip = base + BitVec.ofNat 64 site.offset)
    (code : loaded Wrapper.power.bytes (Wrapper.power.address base) s)
    (exec : CodeAuthority Wrapper.power.bytes (Wrapper.power.address base) auth)
    (data : PowGrants auth site.callCode s)
    (alive : (site.callee s).ms = none) :
    LinkedReplay base auth s (powEvents site.callCode s) (site.callee s) := by
  have enters : execute site.callCode s = site.callee s := by
    rw [ProductSite.callCode, execute_append]
    rfl
  have running : (execute site.callCode s).ms = none := by rw [enters]; exact alive
  have first := fragment_replay site.call_checked pc code exec data running
  rwa [enters] at first

def ProductSite.events (site : ProductSite) (s : Cpu) :=
  powEvents site.callCode s ++ Crypto.Kzg.FrMul.X86_64.observe program (site.callee s)

theorem ProductSite.linked_product_trace (site : ProductSite) {base : Val} {authority : Authority} {s : Cpu}
    (pc : s.rip = base + BitVec.ofNat 64 site.offset)
    (code : loaded Wrapper.power.bytes (Wrapper.power.address base) s)
    (powerExec : CodeAuthority Wrapper.power.bytes (Wrapper.power.address base) authority)
    (product : Crypto.Kzg.FrMul.X86_64.loaded (multiplyAddress base) s)
    (productExec : CodeAuthority mulInstructions (multiplyAddress base) authority)
    (entryGrants : PowGrants authority site.callCode s)
    (enteredPC : (site.callee s).rip = multiplyAddress base)
    (enteredLive : (site.callee s).ms = none)
    (inputs : Inputs (site.callee s) (multiplyAddress base))
    (grants : CallGrants authority (multiplyAddress base) (site.callee s))
    (alive : (site.result s).ms = none) :
    LinkedReplay base authority s (site.events s) (site.result s) := by
  have first := site.entry_replay pc code powerExec entryGrants enteredLive
  have body := first.keeps_code productExec product
  have inner := multiply_replays (site.callee s) enteredPC body productExec inputs grants alive
  exact first.append inner

theorem ProductSite.linked_product (site : ProductSite) {base : Val} {authority : Authority} {s : Cpu}
    (pc : s.rip = base + BitVec.ofNat 64 site.offset)
    (code : loaded Wrapper.power.bytes (Wrapper.power.address base) s)
    (powerExec : CodeAuthority Wrapper.power.bytes (Wrapper.power.address base) authority)
    (product : Crypto.Kzg.FrMul.X86_64.loaded (multiplyAddress base) s)
    (productExec : CodeAuthority mulInstructions (multiplyAddress base) authority)
    (entryGrants : PowGrants authority site.callCode s)
    (enteredPC : (site.callee s).rip = multiplyAddress base)
    (enteredLive : (site.callee s).ms = none)
    (inputs : Inputs (site.callee s) (multiplyAddress base))
    (grants : CallGrants authority (multiplyAddress base) (site.callee s))
    (alive : (site.result s).ms = none) :
    ∃ events, LinkedReplay base authority s events (site.result s) ∧ events.length = 4 + program.length := by
  have count : ∀ (ops : List Instr) (s : Cpu), (Crypto.Kzg.FrMul.X86_64.observe ops s).length = ops.length := by
    intro ops s
    induction ops generalizing s with
    | nil => rfl
    | cons op tail ih =>
      simp only [Crypto.Kzg.FrMul.X86_64.observe, List.length_cons, ih]
  have size : (powEvents site.callCode s).length = 4 := by cases site <;> rfl
  exact ⟨_, site.linked_product_trace pc code powerExec product productExec entryGrants enteredPC enteredLive inputs grants alive,
    by rw [ProductSite.events, List.length_append, size, count]⟩

end Crypto.Kzg.FrPow.X86_64
