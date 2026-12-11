import Proofs.BlsG1InSubgroup.X86FieldNumeric
import Proofs.BlsG1InSubgroup.X86ScalarPhase

namespace Crypto.BlsG1InSubgroup.X86_64

open X86 Crypto.Baseline
open Crypto.Keccak256 (byteLength)
open Crypto.X86_64 (Event)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsG1Compress.X86_64 (wrapperEvents)
open Crypto.ChaCha20.X86_64 (execute)

set_option maxRecDepth 16000

def fieldSetupEvents (adx : Bool) (site : Fin 10) (s : Cpu) : List Event :=
  wrapperEvents (fieldSetup site) s ++
    [wrapperCallEvent adx (fieldCallSite site) (execute (fieldSetup site) s)]

structure AtField {adx : Bool} {base : Val} (c : Invocation adx base) (site : Fin 10) (s : Cpu) : Prop where
  pc : s.rip = base + BitVec.ofNat 64 (fieldSetupOffset site)
  live : s.ms = none
  stack : s.regs.get .rsp = c.cpu.regs.get .rsp - 392#64
  point : s.regs.get .rbx = c.cpu.regs.get .rdi

theorem Invocation.field_pc {adx : Bool} {base : Val} (c : Invocation adx base) (site : Fin 10) :
    canonical (fieldBase base site) = true := by
  by_cases add : site = 9
  · have bound : 0 < byteLength ((linkedFamily adx base).bytes .add) := by
      change 0 < byteLength Crypto.BlsFpAdd.StandardImage.x86Instructions
      decide +kernel
    have start := ((c.code_rights .add).code 0 bound).1
    change canonical (addBase base + 0#64) = true at start
    simpa only [fieldBase, if_pos add, BitVec.add_zero] using start
  · have start : canonical (mulBase base + 0#64) = true := by
      cases adx
      · have bound : 0 < byteLength ((linkedFamily false base).bytes .mulStandard) := by
          change 0 < byteLength Crypto.BlsFpMul.Standard.x86Instructions
          decide +kernel
        exact ((c.code_rights .mulStandard).code 0 bound).1
      · have bound : 0 < byteLength ((linkedFamily true base).bytes .mulADX) := by
          change 0 < byteLength Crypto.BlsFpMul.Standard.x86ADXInstructions
          decide +kernel
        exact ((c.code_rights .mulADX).code 0 bound).1
    simpa only [fieldBase, if_neg add, BitVec.add_zero] using start

theorem field_setup {adx : Bool} {base : Val} (c : Invocation adx base)
    {site : Fin 10} {s : Cpu} (stage : AtField c site s)
    (mapped : loaded (wrapperBytes adx) base s) (beta : (betaRegion base).Valid) :
    LinkedReplay (linkedFamily adx base) c.clipped s (fieldSetupEvents adx site s) (fieldEntry adx site s) ∧
      FieldEntry adx site base s (fieldEntry adx site s) ∧ FieldPlacement c.clipped (fieldEntry adx site s) := by
  have atCall := field_entry adx site base s stage.live stage.pc (c.field_pc site)
  exact ⟨field_setup_and_call adx site stage.pc stage.live mapped (c.code_rights .wrapper)
    (field_arguments_data site s c.clipped) (c.nested_write stage.stack),
    atCall, field_placement c atCall stage.stack stage.point beta⟩

theorem field_setup_public {adx : Bool} {base : Val} {a b : Invocation adx base}
    {site : Fin 10} {s t : Cpu} (left : AtField a site s) (right : AtField b site t)
    (stack : s.regs.get .rsp = t.regs.get .rsp) :
    fieldSetupEvents adx site s = fieldSetupEvents adx site t := by
  obtain ⟨_,_,_,sa,pa,_,_⟩ := field_arguments adx site base s left.live left.pc
  obtain ⟨_,_,_,sb,pb,_,_⟩ := field_arguments adx site base t right.live right.pc
  unfold fieldSetupEvents wrapperCallEvent
  rw [field_arguments_public site (left.pc.trans right.pc.symm) left.live right.live,sa,sb,pa,pb,stack]

theorem field_input_public {adx : Bool} {base : Val} {site : Fin 10} {s t x y : Cpu}
    (left : FieldEntry adx site base s x) (right : FieldEntry adx site base t y)
    (stack : s.regs.get .rsp = t.regs.get .rsp) (point : s.regs.get .rbx = t.regs.get .rbx) :
    Crypto.BlsFpAdd.X86_64.Standard.EntryPublic x y := by
  have equal (arg : FieldAddress) : arg.value base s = arg.value base t := by
    cases arg <;> simp [FieldAddress.value,stack,point]
  exact ⟨left.pc.trans right.pc.symm, left.left.trans ((equal _).trans right.left.symm),
    left.right.trans ((equal _).trans right.right.symm), left.result.trans ((equal _).trans right.result.symm),
    left.stack.trans ((congrArg (· - 8#64) stack).trans right.stack.symm)⟩

#print axioms field_setup
#print axioms field_input_public

end Crypto.BlsG1InSubgroup.X86_64
