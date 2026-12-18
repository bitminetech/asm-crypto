import Proofs.BlsFp2Sgn0.X86ADXStart
import Proofs.BlsFp2Sgn0.X86ADXMiddleTrace
import Proofs.BlsFp2Sgn0.X86ADXComponentRun

namespace Crypto.BlsFp2Sgn0.X86_64.ADX

open X86
open Crypto.ARM64.Imported (DataAccess)
open Crypto.BlsFpCanonical.X86_64.ADX (window)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside)
open Crypto.HMACSHA256.X86_64 (staticEvents rangeAddresses)
open Crypto.X86_64 (DataByte Event savedReg)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsFp2SignBit.X86_64.StandardCall (transfer transfer_reg)
open Crypto.BlsFpMul.X86_64 (readLimbs)

variable {base : Val} {c : Invocation base}

structure AfterFirst (c : Invocation base) (s : Cpu) : Prop where
  live : s.ms = none
  ip : s.rip = firstLink base
  sp : stack s = (scratch c.cpu).base
  destination : s.regs.get .rbx = c.cpu.regs.get .rsi
  input : s.regs.get .rbp = c.cpu.regs.get .rdi

set_option maxRecDepth 15000 in
theorem first_returns {g : ChildPoint c false (calledFirst c)} {s : Cpu}
    (result : ComponentResult g s) : AfterFirst c s := by
  refine ⟨result.live, result.returns.trans (first_return_slot c), ?_, ?_, ?_⟩
  · have address : stack (calledFirst c) + 8#64 = (scratch c.cpu).base := by
      rw [g.sp, scratch_address, BitVec.sub_eq_add_neg, BitVec.add_assoc,
        show -(112#64) + 8#64 = -(104#64) by decide +kernel]
      exact (BitVec.sub_eq_add_neg _ _).symm
    exact result.stack.trans address
  · exact (result.saved (0 : Fin 6)).trans (first_output_pointer c)
  · exact (result.saved (1 : Fin 6)).trans (first_input_pointer c)

private theorem observed_read {s : Cpu} (f : AfterFirst c s) {e : Event}
    (seen : e ∈ observations beforeSecond s) {a : DataAccess} (member : a ∈ e.2.2) :
    a ∈ ([0, 8, 16, 24, 32, 40] : List Nat).map (fun j => ⟨false, stack s + BitVec.ofNat 64 j, 8⟩) := by
  rw [second_observations s f.live] at seen
  simp only [middleEvents, beginEvents, scanEvents, argsEvents, startRead, foldWord, testCode, arguments,
    staticEvents, rangeAddresses, List.zip_cons_cons, List.zip_nil_left, List.cons_append, List.nil_append,
    List.mem_cons, List.not_mem_nil, or_false, BitVec.add_assoc, BitVec.reduceAdd] at seen
  rcases seen with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [stack] at member ⊢ <;> first | contradiction | (subst a; simp [stack])

private theorem mid_grants {s : Cpu} (f : AfterFirst c s) {e : Event}
    (seen : e ∈ observations beforeSecond s) {a : DataAccess} (member : a ∈ e.2.2)
    (p : Val) (inside : DataByte a p) : canonical p = true ∧
      if a.write then c.authority.writable p else c.authority.readable p := by
  obtain ⟨j, fit, rfl⟩ := List.mem_map.mp (observed_read f seen member)
  change canonical p = true ∧ c.authority.readable p
  have address : (wideStack c.cpu).base + 176#64 = stack s := f.sp.symm
  rw [← address, BitVec.add_assoc, ← BitVec.ofNat_add] at inside
  have small : j ≤ 40 := by simp at fit; omega
  exact window false c.stackValid c.readStack (176 + j) 8 (by change 176 + j + 8 ≤ 288; omega) p inside

def calledSecond (_ : Invocation base) (s : Cpu) := transfer (prepared s) (canonicalBase base) (secondLink base)

theorem second_stack {s : Cpu} (f : AfterFirst c s) : stack (prepared s) = stack c.cpu - 104#64 := by
  change (prepared s).regs.get .rsp = _
  rw [(prepare_effect s f.live).stack, show s.regs.get .rsp = _ from f.sp, scratch_address]

private theorem second_pc {s : Cpu} (f : AfterFirst c s) : (prepared s).rip = base + 107#64 := by
  rw [(prepare_effect s f.live).pc, f.ip, firstLink, BitVec.add_assoc]
  rfl

private theorem second_live {s : Cpu} (f : AfterFirst c s) : (prepared s).ms = none := (prepare_effect s f.live).live

theorem second_output_pointer {s : Cpu} (f : AfterFirst c s) :
    (calledSecond c s).regs.get .rbx = c.cpu.regs.get .rsi := by
  rw [calledSecond, transfer_reg _ _ _ _ (by decide), (prepare_effect s f.live).output, f.destination]

theorem second_low_parity {s : Cpu} (f : AfterFirst c s) :
    (calledSecond c s).regs.get .r12 = parityBit (readLimbs s.mem (scratch c.cpu).base) := by
  rw [calledSecond, transfer_reg _ _ _ _ (by decide), (prepare_effect s f.live).parity, show s.regs.get .rsp = _ from f.sp]

theorem second_low_zero {s : Cpu} (f : AfterFirst c s) :
    (calledSecond c s).regs.get .r13 = zeroBit (readLimbs s.mem (scratch c.cpu).base) := by
  rw [calledSecond, transfer_reg _ _ _ _ (by decide), (prepare_effect s f.live).zero, show s.regs.get .rsp = _ from f.sp]

theorem second_return_slot (c : Invocation base) (s : Cpu) :
    (calledSecond c s).mem.readSize .q (stack (calledSecond c s)) = secondLink base :=
  transfer_return _ _ _

private theorem shape_second {s : Cpu} (f : AfterFirst c s) : CallRegisters c true (calledSecond c s) := by
  refine ⟨rfl, second_live f, ?_, ?_, ?_, ?_⟩
  · rw [calledSecond, transfer_stack, second_stack f, BitVec.sub_sub]
    rfl
  · rw [calledSecond, transfer_reg _ _ _ _ (by decide)]
    rw [(prepare_effect s f.live).source, f.input]
    rfl
  · rw [calledSecond, transfer_reg _ _ _ _ (by decide)]
    exact (prepare_effect s f.live).scratch.trans f.sp
  · rw [second_return_slot]
    exact c.second_link_canonical

theorem second_native {s : Cpu} {prior : List Event}
    (before : LinkedReplay (family base) c.authority c.cpu prior s) (f : AfterFirst c s) :
    ∃ seen, LinkedReplay (family base) c.authority s seen (calledSecond c s) ∧
      ChildPoint c true (calledSecond c s) ∧
      seen = observations beforeSecond s ++ [callEvent (prepared s) secondCall] := by
  have code := c.code_authority .wrapper
  have atStart := before.keeps_code code (c.images .wrapper)
  have mid := fragment_replay second_checked (by simpa [firstLink] using f.ip) atStart code
    (fun _ seen _ access p byte => mid_grants f seen access p byte)
    (second_live f)
  have edge := second_native_edge (second_pc f) (second_live f) (mid.keeps_code code atStart) code
    (c.link_writable _ (second_stack f))
  rw [second_edge _ (second_pc f) (second_live f) c.child_canonical] at edge
  change LinkedReplay (family base) c.authority (prepared s) _ (calledSecond c s) at edge
  have path := mid.append edge
  exact ⟨_, path, component_ready (before.append path) (shape_second f), rfl⟩

end Crypto.BlsFp2Sgn0.X86_64.ADX
