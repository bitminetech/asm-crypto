import Proofs.P256PointDouble.X86CallEntry
import Proofs.P256PointLoad.X86FieldEffect

namespace Crypto.P256.PointDouble.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64.LocalReplay (Replay loaded DataGrants fragment_replay observe)
open Crypto.P256.PointLoad.ARM64 (FieldOp)
open PointDoubleImage.X86_64 (instructions)
open Crypto.P256.PointLoad.X86_64 (FieldEffect fieldCode fieldRead fieldRun field_checked
  Image LeafOperands MulFootprints add_field_effect sub_field_effect mul_field_effect)

set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

abbrev fieldImage (kind : FieldOp) := (Image.field kind).bytes

def fieldInputs (kind : FieldOp) (s : Cpu) : Prop :=
  match kind with
  | .mul => MulFootprints s ∧ (fieldRead s .rdx).value < (fieldRead s .rcx).value ∧
      Crypto.P256.ModMul.Modulus (fieldRead s .rcx).value
        (s.mem.readSize .q (s.regs.get .rcx + 32#64)).toNat
  | .add | .sub => LeafOperands s

def performed (i : CallIndex) (s : Cpu) : Cpu := fieldRun (operation i).kind (entered i s)

private theorem code_checked (kind : FieldOp) :
    Crypto.X86_64.LocalReplay.checkFragment (fieldImage kind) 0 (fieldCode kind) = true := by
  exact field_checked kind

theorem field_effect (kind : FieldOp) (s : Cpu) (inputs : fieldInputs kind s)
    (live : s.ms = none) (returns : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true) :
    ∃ words, FieldEffect kind s (fieldRun kind s) words := by
  cases kind with
  | add => exact add_field_effect s inputs
  | sub => exact sub_field_effect s inputs
  | mul => exact mul_field_effect s inputs.1 live returns inputs.2.2 inputs.2.1

/-- Bind the branch to its real fetched bytes, establish where it enters,
    and replay the checked x86-64 arithmetic leaf at that address. -/
theorem linked_field_call {base : Val} {s : Cpu} {authority : Authority} (i : CallIndex)
    (site : s.rip = base + BitVec.ofNat 64 (argumentOffset i)) (live : s.ms = none)
    (canonicalEntry : canonical (base + BitVec.ofInt 64 (target (operation i).kind)) = true)
    (returnCanonical : canonical (base + BitVec.ofNat 64 (linkOffset i)) = true)
    (parent : Crypto.X86_64.FieldReplay.loaded instructions base s)
    (child : loaded (fieldImage (operation i).kind) (base + BitVec.ofInt 64 (target (operation i).kind)) (entered i s))
    (childExec : CodeAuthority (fieldImage (operation i).kind) (base + BitVec.ofInt 64 (target (operation i).kind)) authority)
    (grants : DataGrants authority (fieldCode (operation i).kind) (entered i s))
    (inputs : fieldInputs (operation i).kind (entered i s)) :
    Crypto.X86_64.FieldReplay.fetch Crypto.P256.PointLoad.X86_64.decodeChunk instructions base
      (execute (arguments (operation i)) s) = some (jump i) ∧
    ∃ events words,
      Replay (fieldImage (operation i).kind) (base + BitVec.ofInt 64 (target (operation i).kind))
        authority (entered i s) (fieldCode (operation i).kind) events (performed i s) ∧
      FieldEffect (operation i).kind (entered i s) (performed i s) words ∧
      (performed i s).rip = base + BitVec.ofNat 64 (linkOffset i) := by
  let args := execute (arguments (operation i)) s
  have prep : Prepared (operation i) s args := prepare _ _ live
  have branchPC : args.rip = base + BitVec.ofNat 64 (callOffset i) := by
    rw [prep.pc, site, BitVec.add_assoc, ← BitVec.ofNat_add]
    have advance : ∀ j : CallIndex,
        argumentOffset j + (((arguments (operation j)).map Instr.len).sum) = callOffset j := by decide +kernel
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
  obtain ⟨words, result⟩ := field_effect (operation i).kind (entered i s) inputs effect.live returns
  have childPC : (entered i s).rip =
      base + BitVec.ofInt 64 (target (operation i).kind) + BitVec.ofNat 64 0 := by
    simp only [effect.pc, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
  obtain ⟨events, execution⟩ := fragment_replay (code_checked (operation i).kind) childPC child childExec grants result.live
  exact ⟨events, words, execution, result, result.pc.trans effect.link⟩

end Crypto.P256.PointDouble.X86_64
