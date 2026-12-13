import Proofs.ChaCha20.X86BlockPath
import Proofs.ChaCha20.XorMemory

namespace Crypto.ChaCha20.X86_64

open X86
open Crypto.X86_64 (AccessForm)
open Crypto.ARM64.Imported (DataAccess)

/-- The memory operands of the linked SIMD instructions and of the
wrapper's direct call, in architectural order. -/
def accessForms (i : Instr) : Option (List AccessForm) :=
  match i.op with
  | .vload .dqu _ address => some [⟨false, address, 16⟩]
  | .vstore .dqu address _ => some [⟨true, address, 16⟩]
  | .vmovgld .q _ address => some [⟨false, address, 8⟩]
  | .vmovgld .d _ address => some [⟨false, address, 4⟩]
  | .vmovg .. | .vmov .. | .vbin .. | .vshifti .. | .vshiftdq .. | .vshuf .. => some []
  | .call (.rel _) => some [⟨true, {base := some .rsp, disp := -8#64}, 8⟩]
  | _ => Crypto.X86_64.accessForms i

def accessed (i : Instr) (s : Cpu) : Option (List DataAccess) :=
  (accessForms i).map (List.map (AccessForm.eval s (s.rip + BitVec.ofNat 64 i.len)))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 22000000 in
theorem operands_classified :
    (blockCode.map (fun sites => sites.all fun site => (accessForms site.2).isSome)).getD false = true ∧
    (xorCode.map (fun sites => sites.all fun site => (accessForms site.2).isSome)).getD false = true := by
  decide +kernel

def publicBlockOperand (a : AccessForm) : Bool :=
  decide (a.ea.base = none ∨ a.ea.base = some .rdi ∨ a.ea.base = some .rsi ∨ a.ea.base = some .rdx ∨ a.ea.base = some .rcx ∨
    a.ea.base = some .rsp) && decide (a.ea.index = none ∧ a.ea.seg = none)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 22000000 in
theorem block_address_sources :
    (blockCode.map (fun sites => sites.all fun site =>
      ((accessForms site.2).map (List.all · publicBlockOperand)).getD false)).getD false = true := by
  decide +kernel

private theorem eval_public (s t : Cpu) (a : AccessForm) (known : publicBlockOperand a = true)
    (pc : s.rip = t.rip) (key : s.regs.get .rdi = t.regs.get .rdi)
    (counter : s.regs.get .rsi = t.regs.get .rsi)
    (nonce : s.regs.get .rdx = t.regs.get .rdx) (out : s.regs.get .rcx = t.regs.get .rcx)
    (stack : s.regs.get .rsp = t.regs.get .rsp) (width : Nat) :
    a.eval s (s.rip + BitVec.ofNat 64 width) = a.eval t (t.rip + BitVec.ofNat 64 width) := by
  simp only [publicBlockOperand, Bool.and_eq_true, decide_eq_true_eq] at known
  obtain ⟨base, index, seg⟩ := known
  rcases base with base | base | base | base | base | base <;>
    simp [AccessForm.eval, Ea.addr, Ea.offset, index, seg, base, pc, key, counter, nonce, out, stack]

set_option maxRecDepth 8192 in
theorem block_public_operands {off : Nat} {i : Instr} (decoded : decodeAt off = some i)
    (s t : Cpu) (pc : s.rip = t.rip)
    (key : s.regs.get .rdi = t.regs.get .rdi) (counter : s.regs.get .rsi = t.regs.get .rsi)
    (nonce : s.regs.get .rdx = t.regs.get .rdx)
    (out : s.regs.get .rcx = t.regs.get .rcx) (stack : s.regs.get .rsp = t.regs.get .rsp) :
    accessed i s = accessed i t := by
  unfold decodeAt Crypto.Keccak256.instructionAt at decoded
  obtain ⟨sites, code, picked⟩ := Option.bind_eq_some_iff.mp decoded
  obtain ⟨site, found, resolved⟩ := Option.bind_eq_some_iff.mp picked
  have actual : site.2 = i := Option.some.inj resolved
  have checked := block_address_sources
  rw [code] at checked
  have operand := List.all_eq_true.mp checked site (List.mem_of_find?_eq_some found)
  change ((accessForms site.2).map (List.all · publicBlockOperand)).getD false = true at operand
  rw [actual] at operand
  cases form : accessForms i with
  | none => simp only [accessed, form, Option.map_none]
  | some forms =>
    rw [form] at operand
    simp only [Option.map_some, Option.getD_some] at operand
    simp only [accessed, form, Option.map_some]
    apply congrArg some
    apply List.map_congr_left
    intro a member
    exact eval_public s t a (List.all_eq_true.mp operand a member) pc key counter nonce out stack i.len

end Crypto.ChaCha20.X86_64
