import Proofs.BlsFp6MulV.X86Linked

namespace Crypto.BlsFp6MulV.X86_64

open X86
open Crypto.Baseline (Region Authority)
open Crypto.X86_64 (byteView byteView_write64 savedReg)
open Crypto.HMACSHA256.X86_64 (pushedMemory frame_saved_memory frame_saved_outside savedBase)
open Crypto.BlsFp6Neg (fullRegion fp2Region readFp2 readFp6 fp2_bytes_agree)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint words_agree)
open Crypto.ARM64.Imported (caller_outside_delta write64_cells_outside)

set_option maxRecDepth 22000
set_option maxHeartbeats 5000000
attribute [local irreducible] arguments

theorem pushes_outside (s : Cpu) (b : Boundary s) (addr : Val) (away : ¬(frame s).Contains addr) :
    (byteView (pushedMemory s 6)).cells addr = (byteView s.mem).cells addr := by
  have valid := slice_valid (stack s) 224 48 b.stackValid (by change 224+48 ≤ 272; decide) (by decide)
  have dist := caller_outside_delta _ valid addr away
  change 48 ≤ (addr - (frame s).base).toNat at dist
  rw [frame_base] at dist
  have bytes := frame_saved_outside .entry s addr dist
  rw [frame_saved_memory] at bytes
  exact congrArg (fun value => some (none,value)) bytes

theorem child_memory (s : Cpu) (p : Prepared s (arguments s)) :
    byteView (child s).mem = (byteView (pushedMemory s 6)).write64 (innerLink s).base (resume s.rip) := by
  unfold child entered
  change byteView ((arguments s).mem.writeSize .q ((arguments s).regs.get .rsp - 8#64) (resume s.rip)) = _
  rw [byteView_write64, p.mem, p.rsp, link_base]

theorem before_child_outside (s : Cpu) (b : Boundary s) (p : Prepared s (arguments s)) (addr : Val)
    (away : ¬(stack s).Contains addr) : (byteView (child s).mem).cells addr = (byteView s.mem).cells addr := by
  have slot := slice_valid (stack s) 112 8 b.stackValid (by change 112+8 ≤ 272; decide) (by decide)
  have distance := caller_outside_delta _ slot addr (fun hit => away (slice_inside _ 112 8 b.stackValid
    (by change 112+8 ≤ 272; decide) (by decide) _ hit))
  rw [child_memory s p]
  exact (write64_cells_outside _ _ _ _ distance).trans (pushes_outside s b addr
    (fun hit => away (slice_inside _ 224 48 b.stackValid (by change 224+48 ≤ 272; decide) (by decide) _ hit)))

theorem child_inputs (s : Cpu) (b : Boundary s) (p : Prepared s (arguments s)) :
    Crypto.BlsFp2MulNr.X86_64.readCoefficients (byteView (child s).mem) (Crypto.BlsFp2MulNr.X86_64.input (child s)) =
      (readFp6 (byteView s.mem) (input s)).c2 := by
  have address := congrArg Region.base (child_input s p)
  change (child s).regs.get .rsi = input s + 192#64 at address
  change readFp2 (byteView (child s).mem) ((child s).regs.get .rsi) = readFp2 (byteView s.mem) (input s + 192#64)
  rw [address]
  apply fp2_bytes_agree _ _ (slice_valid (fullRegion (input s)) 192 96 b.inputValid
    (by change 192+96 ≤ 288; decide) (by decide))
  intro addr hit
  exact before_child_outside s b p addr (fun entered => b.stackInput addr
    ⟨entered,slice_inside _ 192 96 b.inputValid (by change 192+96 ≤ 288; decide) (by decide) _ hit⟩)

theorem nested_boundary (s : Cpu) (b : Boundary s) (p : Prepared s (arguments s)) :
    Crypto.BlsFp2MulNr.X86_64.Boundary (child s) := by
  have inner (addr : Val) := slice_inside (stack s) 0 112 b.stackValid (by change 0+112 ≤ 272; decide) (by decide) addr
  have out (addr : Val) := slice_inside (stack s) 120 96 b.stackValid (by change 120+96 ≤ 272; decide) (by decide) addr
  have src (addr : Val) := slice_inside (fullRegion (input s)) 192 96 b.inputValid
    (by change 192+96 ≤ 288; decide) (by decide) addr
  constructor
  · exact p.live
  · rw [child_input s p]; exact slice_valid _ 192 96 b.inputValid (by change 192+96 ≤ 288; decide) (by decide)
  · rw [child_output s p]; exact slice_valid _ 120 96 b.stackValid (by change 120+96 ≤ 272; decide) (by decide)
  · rw [child_stack s p]; exact slice_valid _ 0 112 b.stackValid (by change 0+112 ≤ 272; decide) (by decide)
  · rw [child_pool]; exact b.poolValid
  · rw [child_link s p]; exact slice_valid _ 112 8 b.stackValid (by change 112+8 ≤ 272; decide) (by decide)
  · right
    rw [child_input s p, child_output s p]
    exact fun addr h => b.stackInput addr ⟨out addr h.1, src addr h.2⟩
  · rw [child_input s p, child_stack s p]
    exact fun addr h => b.stackInput addr ⟨inner addr h.1, src addr h.2⟩
  · rw [child_stack s p, child_output s p]
    exact slices_disjoint (stack s) 0 112 120 96 b.stackValid (by decide)
      (by change 120+96 ≤ 272; decide) (by decide) (by decide)
  · rw [child_stack s p, child_pool]
    exact fun addr h => b.stackPool addr ⟨inner addr h.1,h.2⟩
  · rw [child_stack s p, child_link s p]
    exact slices_disjoint (stack s) 0 112 112 8 b.stackValid (by decide)
      (by change 112+8 ≤ 272; decide) (by decide) (by decide)
  · rw [child_output s p, child_pool]
    exact fun addr h => b.stackPool addr ⟨out addr h.1,h.2⟩
  · rw [child_output s p, child_link s p]
    exact fun addr h => slices_disjoint (stack s) 112 8 120 96 b.stackValid (by decide)
      (by change 120+96 ≤ 272; decide) (by decide) (by decide) addr ⟨h.2,h.1⟩
  · rw [child_inputs s b p]; exact b.canonicalInput.2.2
  · rw [child_pool]
    apply Eq.trans (b := readWords (byteView s.mem) (pool s).base) _ b.modulus
    apply words_agree _ _ b.poolValid
    intro addr h
    exact before_child_outside s b p addr (fun hit => b.stackPool addr ⟨hit,h⟩)
  · exact b.nestedTargets
  · exact b.nestedReturns
  · exact (called_return s).symm ▸ b.childReturn

structure ChildExecution (s : Cpu) (a : Authority) (trace : Crypto.BlsFp2MulNr.X86_64.Trace) : Prop where
  route : Crypto.BlsFp2MulNr.X86_64.Route (child s) a trace
  path : Path s a (child s) trace.events (afterChild s)
  result : readFp2 (byteView (afterChild s).mem) (temporary s) =
    Crypto.BlsFp2MulNr.multiplyNonresidue (readFp6 (byteView s.mem) (input s)).c2
  returns : (afterChild s).rip = resume s.rip
  stack : (afterChild s).regs.get .rsp = temporary s
  live : (afterChild s).ms = none
  dst : (afterChild s).regs.get .rbx = output s
  src : (afterChild s).regs.get .rbp = input s
  outside : ∀ addr, ¬(innerStack s).Contains addr → ¬(scratch s).Contains addr →
    (byteView (afterChild s).mem).cells addr = (byteView (child s).mem).cells addr

theorem child_effect (s : Cpu) (b : Boundary s) (p : Prepared s (arguments s)) {a : Authority}
    (placed : Placed s (child s) a) (allowed : Grants s a) : ∃ trace, ChildExecution s a trace := by
  let t := child s
  have ready := nested_boundary s b p
  have inner : Crypto.BlsFp2MulNr.X86_64.Placed t t a :=
    ⟨fun image => placed.image (.inner image), fun image => placed.code (.inner image)⟩
  obtain ⟨trace, route, replay⟩ := Crypto.BlsFp2MulNr.X86_64.run t ready (child_grants s b p a allowed) inner
  have addition := Crypto.BlsFp2MulNr.X86_64.add_effect t ready (Crypto.BlsFp2MulNr.X86_64.subtract_effect t ready)
  have copied := Crypto.BlsFp2MulNr.X86_64.copy_effect t ready (Crypto.BlsFp2MulNr.X86_64.ready_copy t addition)
  have abi := Crypto.BlsFp2MulNr.X86_64.serial_abi t ready addition copied
  have dst : Crypto.BlsFp2MulNr.X86_64.output t = temporary s :=
    (called_register s .rdi (by decide)).trans p.target
  refine ⟨trace, route, ?_, ?_, abi.pc.trans (called_return s), ?_, abi.live, ?_, ?_, ?_⟩
  · rw [afterChild]; exact lift_child replay
  · rw [afterChild, abi.memory, ← dst]
    exact (Crypto.BlsFp2MulNr.X86_64.result_words t ready addition copied).trans
      (congrArg Crypto.BlsFp2MulNr.multiplyNonresidue (child_inputs s b p))
  · have sp : (child s).regs.get .rsp = temporary s - 8#64 := by
      change (entered s.rip (arguments s)).regs.get .rsp = _
      rw [entered, Regs.get_set_same, p.rsp]
    exact abi.stack.trans (by rw [sp, BitVec.sub_add_cancel])
  · exact (abi.saved 0).trans ((called_register s .rbx (by decide)).trans p.savedDst)
  · exact (abi.saved 1).trans ((called_register s .rbp (by decide)).trans p.savedSrc)
  · intro addr awayStack awayResult
    rw [afterChild, abi.memory]
    exact Crypto.BlsFp2MulNr.X86_64.outside t ready addition copied addr
      (fun h => awayStack (child_stack s p ▸ h)) (fun h => awayResult (child_output s p ▸ h))

end Crypto.BlsFp6MulV.X86_64
