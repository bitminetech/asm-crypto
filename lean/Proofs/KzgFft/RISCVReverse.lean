import Proofs.KzgBitReversal.RISCV64Baseline
import Proofs.KzgFft.Iteration

namespace Crypto.KzgBitReversal.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU Reg Access MemorySchedule BorrowAgreement memoryEvent)
open Crypto.Poly1305.RISCV64 (Op execute Replay ScheduledExecution CodeGrants loaded PublicFlow decodeChunk observations observations_append)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions within_scope)
open Crypto.ARM64.Imported (caller_region_read caller_region_write caller_region_contains_offset read8_of_cell)

open Crypto.BlsFp6Mul.RISCV64 (view restrictMem restricted_scope restricted_read8 restricted_read64
  restricted_read restricted_exec poly_restore_replay)
open Crypto.X25519.Add.RISCV64 (execute_append)

private abbrev Invocation.borrow {base : Addr} (c : Invocation base) := scope base c.array c.cpu

private theorem input_held {base : Addr} (c : Invocation base) (r : Reg) (which : r ∈ [11#5, 12#5])
    (p : Addr) (inside : (inputRegion (c.cpu.reg r)).Contains p) : c.borrow.protected p := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at which
  rcases which with rfl | rfl
  · exact .inl (.inr (.inl inside))
  · exact .inl (.inr (.inr inside))

private theorem input_grant {base : Addr} (c : Invocation base) (r : Reg) (which : r ∈ [11#5, 12#5]) :
    (restrictMem c.borrow c.cpu.mem).canRead (c.cpu.reg r) 8 = true := by
  have valid := c.inputValid r which
  have held (j : Nat) (fits : j < 8) : c.borrow.protected (c.cpu.reg r + BitVec.ofNat 64 j) := input_held c r which _
    (caller_region_contains_offset _ valid j fits)
  rw [restricted_read held]
  simpa [inputRegion] using caller_region_read _ _ valid (c.inputRead r which) 0 8 (by simp [inputRegion])


structure NativeResult {base : Addr} (call : Invocation base) (out : CPU) : Prop where
  entriesEq : entries (bits := call.bits) (stride := call.stride) (call.cpu.reg 10#5) out.mem.read8 =
    reference (entries (call.cpu.reg 10#5) call.cpu.mem.read8)
  outside : Crypto.Kzg.BatchInverse.Outside call.array call.cpu.mem out.mem
  returns : out.pc = call.cpu.reg 1#5
  saved : ∀ r ∈ savedRegs, out.reg r = call.cpu.reg r

theorem reversal_result {base : Addr} (call : Invocation base) :
    ∃ serial events, Replay riscvInstructions base call.cpu (callCode call.bits call.stride) events serial ∧
      events.length ≤ 2 + stepBound call.bits call.stride ∧ NativeResult call serial := by
  let s := view call.borrow call.cpu
  let start := entered s
  have image : loaded riscvInstructions base s := by
    intro j fits
    change UInt8.ofBitVec ((restrictMem call.borrow call.cpu.mem).read8 _) = _
    rw [restricted_read8]
    exact call.image j fits
  have exec : CodeGrants riscvInstructions base s := by
    refine ⟨call.executable.align, ?_⟩
    exact (restricted_exec (fun j fits => code_held call j (by omega))).trans call.executable.executable
  have nAlign : (s.reg 11#5).toNat % 8 = 0 := call.inputAlign _ (by simp)
  have dAlign : (s.reg 12#5).toNat % 8 = 0 := call.inputAlign _ (by simp)
  obtain ⟨first, enterPath⟩ := enter_replay s call.pc image exec nAlign dAlign
    (input_grant call _ (by simp)) (input_grant call _ (by simp))
  obtain ⟨mem, pc, reg, order, size⟩ := entered_state s
  have data : start.reg 10#5 = call.cpu.reg 10#5 := reg _ (by decide) (by decide)
  have lengthArg : start.reg 11#5 = BitVec.ofNat 64 (2 ^ call.bits) :=
    order.trans ((restricted_read64 _ _ _).trans call.lengthArg)
  have sizeArg : start.reg 12#5 = BitVec.ofNat 64 call.stride :=
    size.trans ((restricted_read64 _ _ _).trans call.sizeArg)
  have ready : start.pc = base + 4#64 := pc.trans (congrArg (· + 4#64) call.pc)
  have readOne (p : Addr) (h : call.array.Contains p) : start.mem.canRead p 1 = true := by
    rw [mem]
    exact Crypto.BlsFp12Mul.ARM64.restrict_byte_read (.inr h) (call.readable p h)
  have writeOne (p : Addr) (h : call.array.Contains p) : start.mem.canWrite p 1 = true := by
    rw [mem]
    exact Crypto.BlsFp12Mul.ARM64.restrict_byte_write h (call.writable p h)
  have grants : ArenaGrants (start.reg 10#5) call.bits call.stride start.mem := by
    rw [data]
    intro i j inside
    obtain ⟨align, _, _⟩ := call.grants i j inside
    let off := i.val * call.stride + 8 * j
    have fits : off + 8 ≤ call.array.bytes := by
      have next := Nat.mul_le_mul_right call.stride (show i.val + 1 ≤ 2 ^ call.bits from i.isLt)
      rw [Nat.add_mul, Nat.one_mul] at next
      change off + 8 ≤ 2 ^ call.bits * call.stride
      dsimp [off]
      omega
    exact ⟨align, caller_region_read _ _ call.extent readOne _ _ fits,
      caller_region_write _ _ call.extent writeOne _ _ fits⟩
  obtain ⟨enteredImage, enteredExec⟩ := enterPath.keeps_code image exec
  obtain ⟨body, bodyPath⟩ := invocation_replay call.bits call.stride start ready enteredImage enteredExec
    call.bitsFit call.stride_fits call.multiple call.extent_fits sizeArg lengthArg grants
  let replay := enterPath.append bodyPath
  have owned := replay.borrowed_accesses (restricted_scope call.borrow call.cpu.mem)
  obtain ⟨serial, physical, viewFinal, frame⟩ := poly_restore_replay replay call.cpu rfl

  have register (r : Reg) : serial.reg r = (execute (invocationCode call.bits call.stride) start).reg r :=
    (congrArg (fun t : CPU => t.reg r) viewFinal).symm
  have effect := serial_call call.bits call.stride start call.bitsFit call.stride_fits call.multiple
    call.extent_fits sizeArg lengthArg
  refine ⟨serial,first ++ body,physical,?_,?_,frame,?_,?_⟩
  · rw [physical.event_count]
    simpa only [callCode, List.length_append, show prepareInputs.length = 2 from rfl] using
      Nat.add_le_add_left (invocation_bound call.bits call.stride) 2
  · have value := effect.values
    rw [data] at value
    have eq : entries (bits := call.bits) (stride := call.stride) (call.cpu.reg 10#5) serial.mem.read8 =
        entries (call.cpu.reg 10#5) (execute (invocationCode call.bits call.stride) start).mem.read8 := by
      funext i j
      let p := address (call.cpu.reg 10#5) i j
      exact ((congrArg (fun t : CPU => t.mem.read8 p) viewFinal).trans (restricted_read8 _ _ _)).symm
    rw [eq, value]
    have input : start.mem.read8 = call.cpu.mem.read8 := by
      rw [mem]
      funext p
      exact restricted_read8 _ _ _
    rw [input]
  · have link : start.reg 1#5 = call.cpu.reg 1#5 := reg _ (by decide) (by decide)
    exact (congrArg CPU.pc viewFinal).symm.trans
      (effect.returns.trans (by rw [link]; exact Crypto.Poly1305.RISCV64.align_link _ call.link))
  · intro r saved
    have first : r ≠ 11#5 := by intro eq; subst r; simp [savedRegs] at saved
    have second : r ≠ 12#5 := by intro eq; subst r; simp [savedRegs] at saved
    exact (register _).trans ((invocation_registers _ _ start r saved).trans (reg _ first second))

theorem reversal_pair {base : Addr} (a b : Invocation base)
    (same : a.cpu.reg 1#5 = b.cpu.reg 1#5 ∧ a.cpu.reg 10#5 = b.cpu.reg 10#5 ∧
      a.bits = b.bits ∧ a.stride = b.stride ∧ a.cpu.reg 11#5 = b.cpu.reg 11#5 ∧ a.cpu.reg 12#5 = b.cpu.reg 12#5) :
    ∃ s t events, Replay riscvInstructions base a.cpu (callCode a.bits a.stride) events s ∧
      Replay riscvInstructions base b.cpu (callCode b.bits b.stride) events t ∧
      events.length ≤ 2 + stepBound a.bits a.stride ∧ NativeResult a s ∧ NativeResult b t := by
  obtain ⟨s,eventsA,runA,bound,first⟩ := reversal_result a
  obtain ⟨t,eventsB,runB,_,second⟩ := reversal_result b
  have initial : PublicFlow entryPublic (entered a.cpu) (entered b.cpu) := by
    obtain ⟨_, pcA, regA, nA, dA⟩ := entered_state a.cpu
    obtain ⟨_, pcB, regB, nB, dB⟩ := entered_state b.cpu
    refine ⟨?_, ?_⟩
    · rw [pcA, pcB, a.pc, b.pc]
    intro r member
    simp only [entryPublic, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl
    · exact (Crypto.RISCV64.reg_zero (entered a.cpu)).trans (Crypto.RISCV64.reg_zero (entered b.cpu)).symm
    · rw [regA _ (by decide) (by decide), regB _ (by decide) (by decide)]
      exact same.1
    · rw [regA _ (by decide) (by decide), regB _ (by decide) (by decide)]
      exact same.2.1
    · rw [nA, nB, a.lengthArg, b.lengthArg, same.2.2.1]
    · rw [dA, dB, a.sizeArg, b.sizeArg, same.2.2.2.1]
  have trace : eventsA = eventsB := by
    rw [runA.observations_eq, runB.observations_eq, ← same.2.2.1, ← same.2.2.2.1]
    rw [callCode, observations_append, observations_append, enter_trace, enter_trace,
      a.pc, b.pc, same.2.2.2.2.1, same.2.2.2.2.2]
    exact congrArg (_ ++ ·) (invocation_trace a.bits a.stride initial)
  rw [← trace] at runB
  exact ⟨s,t,_,runA,runB,bound,first,second⟩

#print axioms reversal_result
#print axioms reversal_pair
end Crypto.KzgBitReversal.RISCV64
