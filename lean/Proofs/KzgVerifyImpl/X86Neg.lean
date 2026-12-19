import Proofs.KzgVerifyImpl.Negative
import Proofs.KzgFrNeg.X86Equal

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 2700000

namespace Crypto.Kzg.VerifyImpl.X86_64.Neg

open Crypto.KzgFrNeg
open Crypto.KzgFrNeg.X86_64
open X86 Crypto.Baseline
open Crypto.X25519.Add (Word)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta read8_of_cell)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords_word writeWords_outside)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.X86_64 (byteView byteView_read byteView_read64 platformState savedReg Environment Event ReportedAccess)
open Crypto.ChaCha20.X86_64 (execute returnInstr return_effect)
open Crypto.Keccak256 (byteLength)

private theorem grants {base : Val} (c : Invocation base) : Grants base c.authority c.cpu := by
  have size : byteLength x86Instructions = 94 := by decide +kernel
  refine ⟨fun i hi => c.codeAccess _ (caller_region_contains_offset _ c.codeExtent _ (by simpa [size] using hi)),
    fun i hi => c.inputAccess _ (caller_region_contains_offset _ c.inputExtent _ hi),
    fun i hi => c.constantAccess _ (caller_region_contains_offset _ c.constantExtent _ hi),
    fun i hi => c.writable _ (caller_region_contains_offset _ c.resultExtent _ hi),
    fun i hi => c.linkAccess _ (caller_region_contains_offset _ c.linkExtent _ hi)⟩

private theorem linkOutside {base : Val} (c : Invocation base) (j : Fin 8) :
    32 ≤ (stackAddr c.cpu + BitVec.ofNat 64 j.val - resultAddr c.cpu).toNat := by
  let p := stackAddr c.cpu + BitVec.ofNat 64 j.val
  have inLink : (stackRegion c.cpu).Contains p :=
    caller_region_contains_offset _ c.linkExtent _ j.isLt
  exact caller_outside_delta _ c.resultExtent p (fun hit => c.separatesLink p ⟨hit, inLink⟩)

private theorem body_frame (instructions : List Instr) (s : Cpu) (live : s.ms = none)
    (within : ∀ i ∈ instructions, i ∈ body) (r : GPR) (kept : r ∉ clobbers) :
    (execute instructions s).regs.get r = s.regs.get r := by
  induction instructions generalizing s with
  | nil => rfl
  | cons i tail ih =>
    obtain ⟨after, unchanged⟩ := body_context i (within _ (by simp)) s live
    exact (ih _ after (fun i hi => within i (List.mem_cons_of_mem _ hi))).trans (unchanged r (keeps_unclobbered i (within _ (by simp)) r kept))

private theorem nativeEffect {base : Val} (c : Invocation base) :
    byteView (run c.cpu).mem = writeWords (byteView c.cpu.mem) (resultAddr c.cpu) (answer c.cpu) ∧
      (run c.cpu).rip = c.cpu.mem.readSize .q (stackAddr c.cpu) ∧
      (run c.cpu).regs.get .rsp = stackAddr c.cpu + 8#64 ∧ (run c.cpu).ms = none ∧
      (∀ r, r ∉ clobbers → r ≠ .rsp → (run c.cpu).regs.get r = c.cpu.regs.get r) ∧
      Crypto.KzgFrNeg.Result (input c.cpu).bytes (answer c.cpu).bytes ∧
      (run c.cpu).regs.get .rax = 0 := by
  let s := c.cpu
  let before := execute body s
  have kept (r : GPR) (h : r ∉ clobbers) : before.regs.get r = s.regs.get r :=
    body_frame body s c.live (fun _ h => h) r h
  have constants : memoryWords s (s.rip + BitVec.ofNat 64 x86ModulusOffset) = modulusWords := by
    rw [show s.rip = base from c.pc]
    exact c.constantMatch
  obtain ⟨memory, running, reference, status⟩ := body_serial s c.live constants c.valid
  change byteView before.mem = writeWords (byteView s.mem) (resultAddr s) (answer s) at memory
  have sp : before.regs.get .rsp = stackAddr s := kept _ (by decide)
  have pureReturn : before.mem.readSize .q (before.regs.get .rsp) = s.mem.readSize .q (stackAddr s) := by
    rw [sp, byteView_read64, byteView_read64, memory, writeWords]
    exact read64_eq_of_cells _ (fun j => writeWords_outside _ _ _ _ _ (linkOutside c j))
  have ready : before.stopped = false := by simp [Cpu.stopped, show before.ms = none from running]
  unfold Crypto.KzgFrNeg.X86_64.run
  rw [program_end s, return_effect before ready (by rw [pureReturn]; exact c.returnCanonical)]
  refine ⟨memory, pureReturn, ?_, running, ?_, reference, ?_⟩
  · rw [Regs.get_set_same, sp]
  · intro r keep away
    rw [Regs.get_set_ne _ _ _ _ (Ne.symm away)]
    exact kept r keep
  · rw [Regs.get_set_ne _ _ _ _ (by decide)]
    exact status


theorem words (s : Cpu) (p : Val) :
    memoryWords s p = Crypto.X25519.Add.ARM64.readWords (byteView s.mem) p := by
  simp only [memoryWords,Crypto.X25519.Add.ARM64.readWords,byteView_read64]

theorem completed {base : Val} (c : Invocation base) :
    Negated (byteView c.cpu.mem) (byteView (run c.cpu).mem) (inputAddr c.cpu) (resultAddr c.cpu) ∧
    (run c.cpu).rip = c.cpu.mem.readSize .q (stackAddr c.cpu) ∧
    (run c.cpu).regs.get .rsp = stackAddr c.cpu + 8#64 ∧ (run c.cpu).ms = none ∧
    (∀ r, r ∉ clobbers → r ≠ .rsp → (run c.cpu).regs.get r = c.cpu.regs.get r) := by
  obtain ⟨m,pc,sp,live,regs,spec,_⟩ := nativeEffect c
  refine ⟨Negated.of_write (w := answer c.cpu) c.resultExtent ?_ ?_,pc,sp,live,regs⟩
  · exact m
  · rw [← words]
    exact spec

theorem replay {base : Val} (c : Invocation base) :
    ∃ events, Replay x86Instructions base c.authority c.cpu program events (run c.cpu) :=
  path c.pc c.code c.live (grants c) c.executableReadOnly

#print axioms words
#print axioms completed
#print axioms replay

end Crypto.Kzg.VerifyImpl.X86_64.Neg
