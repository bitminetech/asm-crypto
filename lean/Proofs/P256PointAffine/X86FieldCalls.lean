import Proofs.P256PointAffine.X86CallEntry
import Proofs.P256PointLoad.X86FieldEffect

namespace Crypto.P256.PointAffine.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64.LocalReplay (Replay loaded DataGrants fragment_replay observe)
open PointAffineImage.X86_64 (instructions)
open Crypto.P256.PointLoad.X86_64 (FieldEffect fieldCode fieldRead fieldRun field_checked
  Image MulFootprints mul_field_effect)

set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

abbrev fieldImage := (Image.field .mul).bytes

structure MultiplyInputs (s : Cpu) : Prop where
  footprint : MulFootprints s
  right : (fieldRead s .rdx).value < (fieldRead s .rcx).value
  modulus : Crypto.P256.ModMul.Modulus (fieldRead s .rcx).value
    (s.mem.readSize .q (s.regs.get .rcx + 32#64)).toNat

def performed (i : ProductIndex) (s : Cpu) : Cpu := fieldRun .mul (entered i s)

/-- Bind the branch to its real fetched bytes, establish where it enters,
    and replay the checked x86-64 arithmetic leaf at that address. -/
theorem linked_field_call {base : Val} {s : Cpu} {authority : Authority} (i : ProductIndex)
    (site : s.rip = base + BitVec.ofNat 64 (argumentOffset i)) (live : s.ms = none)
    (canonicalEntry : canonical (base + BitVec.ofNat 64 multiplyOffset) = true)
    (returnCanonical : canonical (base + BitVec.ofNat 64 (linkOffset i)) = true)
    (parent : Crypto.X86_64.FieldReplay.loaded instructions base s)
    (child : loaded fieldImage (base + BitVec.ofNat 64 multiplyOffset) (entered i s))
    (childExec : CodeAuthority fieldImage (base + BitVec.ofNat 64 multiplyOffset) authority)
    (grants : DataGrants authority (fieldCode .mul) (entered i s))
    (inputs : MultiplyInputs (entered i s)) :
    Crypto.X86_64.FieldReplay.fetch Crypto.P256.PointLoad.X86_64.decodeChunk instructions base
      (execute (arguments (product i)) s) = some (jump i) ∧
    ∃ events words,
      Replay fieldImage (base + BitVec.ofNat 64 multiplyOffset)
        authority (entered i s) (fieldCode .mul) events (performed i s) ∧
      FieldEffect .mul (entered i s) (performed i s) words ∧
      (performed i s).rip = base + BitVec.ofNat 64 (linkOffset i) := by
  let args := execute (arguments (product i)) s
  have prep : Prepared (product i) s args := prepare _ _ live
  have branchPC : args.rip = base + BitVec.ofNat 64 (callOffset i) := by
    rw [prep.pc, site, BitVec.add_assoc, ← BitVec.ofNat_add]
    have advance : ∀ j : ProductIndex,
        argumentOffset j + (((arguments (product j)).map Instr.len).sum) = callOffset j := by decide +kernel
    rw [advance]
  have parentArgs : Crypto.X86_64.FieldReplay.loaded instructions base args := by
    intro offset inside
    have byte := parent offset inside
    change UInt8.ofBitVec (args.mem.read _) = _
    rw [prep.memory]
    exact byte
  refine ⟨jump_fetch i branchPC parentArgs, ?_⟩
  have effect := entered_effect base i s live site canonicalEntry
  have returns : canonical ((entered i s).mem.readSize .q ((entered i s).regs.get .rsp)) = true := by
    rw [effect.link]
    exact returnCanonical
  obtain ⟨words, result⟩ := mul_field_effect (entered i s) inputs.footprint effect.live returns inputs.modulus inputs.right
  have childPC : (entered i s).rip =
      base + BitVec.ofNat 64 multiplyOffset + BitVec.ofNat 64 0 := by
    simp only [effect.pc, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
  obtain ⟨events, execution⟩ := fragment_replay (field_checked .mul) childPC child childExec grants result.live
  exact ⟨events, words, execution, result, result.pc.trans effect.link⟩

end Crypto.P256.PointAffine.X86_64
