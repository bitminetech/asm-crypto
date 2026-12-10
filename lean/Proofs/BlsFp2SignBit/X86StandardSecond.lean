import Proofs.BlsFp2SignBit.X86StandardStart

namespace Crypto.BlsFp2SignBit.X86_64.StandardCall

open X86
open Crypto.ARM64.Imported (DataAccess)
open Crypto.BlsFpCanonical.X86_64.StandardCall (window)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside)
open Crypto.HMACSHA256.X86_64 (staticEvents rangeAddresses)
open Crypto.X86_64 (DataByte Event savedReg)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.ChaCha20.X86_64 (execute)

variable {base : Val} {c : Invocation base}

structure AfterFirst (c : Invocation base) (s : Cpu) : Prop where
  live : s.ms = none
  ip : s.rip = firstLink base
  sp : stack s = (localSign c.cpu).base
  destination : s.regs.get .rbx = c.cpu.regs.get .rsi
  input : s.regs.get .rbp = c.cpu.regs.get .rdi

set_option maxRecDepth 15000 in
theorem first_returns {g : ChildPoint c false (calledFirst c)} {s : Cpu}
    (result : ComponentResult g s) : AfterFirst c s := by
  refine ⟨result.live, result.returns.trans (first_return_slot c), ?_, ?_, ?_⟩
  · have address : stack (calledFirst c) + 8#64 = (localSign c.cpu).base := by
      rw [g.sp, local_sign_address, BitVec.sub_eq_add_neg, BitVec.add_assoc,
        show -(64#64) + 8#64 = -(56#64) by decide +kernel]
      exact (BitVec.sub_eq_add_neg _ _).symm
    exact result.stack.trans address
  · exact (result.saved (0 : Fin 6)).trans (first_output_pointer c)
  · exact (result.saved (1 : Fin 6)).trans (first_input_pointer c)

private theorem mid_grants {s : Cpu} (f : AfterFirst c s) {e : Event}
    (seen : e ∈ observations beforeSecond s) {a : DataAccess} (member : a ∈ e.2.2)
    (p : Val) (inside : DataByte a p) : canonical p = true ∧
      if a.write then c.authority.writable p else c.authority.readable p := by
  change e ∈ Crypto.HMACSHA256.X86_64.rangeEvents beforeSecond s at seen
  rw [second_observations s f.live] at seen
  simp only [staticEvents, rangeAddresses, beforeSecond, List.zip_cons_cons, List.zip_nil_left,
    List.mem_cons, List.not_mem_nil, or_false] at seen
  rcases seen with rfl | rfl | rfl
  · simp only [List.mem_singleton] at member
    subst a
    change canonical p = true ∧ c.authority.readable p
    have address : (wideStack c.cpu).base + 288#64 = stack s := f.sp.symm
    have grant := window false c.stackValid c.readStack 288 8 (by change 288 + 8 ≤ 352; decide)
    rw [← address] at inside
    exact grant p inside
  all_goals cases member

def calledSecond (_ : Invocation base) (s : Cpu) := transfer (secondArgs s) (signBase base) (secondLink base)

theorem second_stack {s : Cpu} (f : AfterFirst c s) : stack (secondArgs s) = stack c.cpu - 56#64 := by
  have eq : stack (secondArgs s) = stack s := by
    simp (config := {decide := true}) [stack, secondArgs, Regs.get_set_ne]
  rw [eq, f.sp, local_sign_address]

private theorem second_pc {s : Cpu} (f : AfterFirst c s) : (secondArgs s).rip = base + 45#64 := by
  rw [secondArgs, f.ip, firstLink, BitVec.add_assoc]
  rfl

private theorem second_live {s : Cpu} (f : AfterFirst c s) : (secondArgs s).ms = none := f.live

theorem second_output_pointer {s : Cpu} (f : AfterFirst c s) :
    (calledSecond c s).regs.get .rbx = c.cpu.regs.get .rsi := by
  rw [calledSecond, transfer_reg _ _ _ _ (by decide)]
  simpa (config := {decide := true}) [secondArgs, Regs.get_set_ne] using f.destination

theorem second_input_pointer {s : Cpu} (f : AfterFirst c s) :
    (calledSecond c s).regs.get .rbp = c.cpu.regs.get .rdi := by
  rw [calledSecond, transfer_reg _ _ _ _ (by decide)]
  simpa (config := {decide := true}) [secondArgs, Regs.get_set_ne] using f.input

theorem second_low_word {s : Cpu} (f : AfterFirst c s) :
    (calledSecond c s).regs.get .r12 = s.mem.readSize .q (localSign c.cpu).base := by
  rw [calledSecond, transfer_reg _ _ _ _ (by decide)]
  simpa (config := {decide := true}) [secondArgs, Regs.get_set_ne, Regs.get_set_same, stack] using
    congrArg (s.mem.readSize .q) f.sp

theorem second_return_slot (c : Invocation base) (s : Cpu) :
    (calledSecond c s).mem.readSize .q (stack (calledSecond c s)) = secondLink base :=
  transfer_return _ _ _

private theorem shape_second {s : Cpu} (f : AfterFirst c s) : CallRegisters c true (calledSecond c s) := by
  refine ⟨rfl, f.live, ?_, ?_, ?_, ?_⟩
  · rw [calledSecond, transfer_stack, second_stack f, BitVec.sub_sub]
    rfl
  · rw [calledSecond, transfer_reg _ _ _ _ (by decide)]
    simpa (config := {decide := true}) [secondArgs, Regs.get_set_same, coefficient, regionSlice, inputRegion] using
      congrArg (· + 48#64) f.input
  · rw [calledSecond, transfer_reg _ _ _ _ (by decide)]
    simpa (config := {decide := true}) [secondArgs, Regs.get_set_ne, Regs.get_set_same, stack] using f.sp
  · rw [second_return_slot]
    exact c.second_link_canonical

theorem second_native {s : Cpu} {prior : List Event}
    (before : LinkedReplay (family base) c.authority c.cpu prior s) (f : AfterFirst c s) :
    ∃ seen, LinkedReplay (family base) c.authority s seen (calledSecond c s) ∧
      ChildPoint c true (calledSecond c s) ∧
      seen = observations beforeSecond s ++ [callEvent (secondArgs s) secondCall] := by
  have code := c.code_authority .wrapper
  have atStart := before.keeps_code code (c.images .wrapper)
  have mid := fragment_replay second_checked (by simpa [firstLink] using f.ip) atStart code
    (fun _ seen _ access p byte => mid_grants f seen access p byte)
    (by rw [second_entry _ f.live]; exact second_live f)
  rw [second_entry _ f.live] at mid
  have edge := second_native_edge (second_pc f) (second_live f) (mid.keeps_code code atStart) code
    (c.link_writable _ (second_stack f))
  rw [second_edge _ (second_pc f) (second_live f) c.sign_canonical] at edge
  change LinkedReplay (family base) c.authority (secondArgs s) _ (calledSecond c s) at edge
  have path := mid.append edge
  exact ⟨_, path, component_ready (before.append path) (shape_second f), rfl⟩

end Crypto.BlsFp2SignBit.X86_64.StandardCall
