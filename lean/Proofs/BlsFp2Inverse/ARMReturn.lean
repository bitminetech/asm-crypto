import Proofs.BlsFp2Inverse.ARMBody

namespace Crypto.BlsFp2Inverse.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.Poly1305.ARM64 (addImm run_append)

def released (s : State) : Address := s.sp + 96#64

def returned (s : State) : State :=
  let saved := released s
  s.writeReg64 .x0 0
    |>.writeReg64 .x19 (s.mem.read64 (saved + 16#64))
    |>.writeReg64 .x20 (s.mem.read64 (saved + 24#64))
    |>.writeReg64 .x29 (s.mem.read64 saved)
    |>.writeReg64 .lr (s.mem.read64 (saved + 8#64))
    |>.writeReg64 .sp (saved + 32#64)
    |>.setPC (s.mem.read64 (saved + 8#64))

theorem returned_saved (s : State) (i : Fin 4) :
    (returned s).readReg64 (savedReg i.val) = s.mem.read64 (released s + BitVec.ofNat 64 (8 * i.val)) := by
  fin_cases i <;>
    simp (config := {decide := true}) [returned, savedReg, State.readReg64, State.writeReg64,
      State.setPC, RegFile.read, RegFile.write, Reg.x0, Reg.x19, Reg.x20, Reg.x29, Reg.lr]

theorem returned_kept (s : State) : Kept s (returned s) := by
  refine ⟨?_, rfl, rfl, rfl⟩
  intro r h
  have kept : r.toNat = 18 ∨ 21 ≤ r.toNat ∧ r.toNat ≤ 28 := of_decide_eq_true h
  have ne (n : Fin 32) (apart : n.val ≤ 20 ∧ n.val ≠ 18 ∨ 29 ≤ n.val) :
      r ≠ BitVec.ofNat 5 n.val := by
    intro eq
    have nr : r.toNat = n.val := by
      rw [eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (n.isLt)]
    omega
  have x0 : r ≠ 0#5 := ne 0 (by decide)
  have x19 : r ≠ 19#5 := ne 19 (by decide)
  have x20 : r ≠ 20#5 := ne 20 (by decide)
  have x29 : r ≠ 29#5 := ne 29 (by decide)
  have lr : r ≠ 30#5 := ne 30 (by decide)
  have sp : r ≠ 31#5 := ne 31 (by decide)
  simp [returned, State.readReg64, State.writeReg64, State.setPC, RegFile.read, RegFile.write,
    Reg.x0, Reg.x19, Reg.x20, Reg.x29, Reg.lr, x0, x19, x20, x29, lr, sp]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4500000 in
theorem leave_effect (s : State) (aligned : released s &&& 15#64 = 0#64)
    (readable : ∀ i : Fin 4, s.mem.canRead (released s + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    runDecoded leave s = returned s := by
  have r0 : s.mem.canRead (released s) 8 = true := by simpa using readable ⟨0, by decide⟩
  have r1 : s.mem.canRead (released s + 8#64) 8 = true := readable ⟨1, by decide⟩
  have r2 : s.mem.canRead (released s + 16#64) 8 = true := readable ⟨2, by decide⟩
  have r3 : s.mem.canRead (released s + 24#64) 8 = true := readable ⟨3, by decide⟩
  unfold released at aligned r0 r1 r2 r3
  have r1' : s.mem.canRead (s.sp + 104#64) 8 = true := by simpa [BitVec.add_assoc] using r1
  have r2' : s.mem.canRead (s.sp + 112#64) 8 = true := by simpa [BitVec.add_assoc] using r2
  have r3' : s.mem.canRead (s.sp + 120#64) 8 = true := by simpa [BitVec.add_assoc] using r3
  simp (config := {decide := true, maxDischargeDepth := 64}) [leave, runDecoded, returned, released,
    execInstWithSvc, execAddSubImm, evalAddSub, execLdp, State.writeReg, execMoveWide,
    checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, MemWidth.bytes, Memory.readSized,
    State.readReg, State.readReg64, State.writeReg64, State.advancePC, State.setPC, State.spAligned,
    Reg.x19, Reg.x20, Reg.x29, Reg.lr, Reg.x0, RegFile.read, RegFile.write,
    addImm, addWithCarry64_add, BitVec.add_assoc, aligned, r0, r1', r2', r3']

theorem released_address {start current : State} (pointers : Pointers start current) :
    released current = (savedFrame start).base := by
  rw [released, pointers.stack, saved_frame_base]
  change start.sp - 128#64 + 96#64 = start.sp - 32#64
  bv_omega

theorem leave_run {base : Address} (c : Invocation base) {s : State}
    (ptr : Pointers c.cpu s) (ctx : CallContext c s)
    (pc : s.pc = base + 128#64) (live : s.status = .Running) :
    ∃ trace, LinkedExecution (imageAt base) s trace (returned s) := by
  have aligned : released s &&& 15#64 = 0#64 := by
    rw [released_address ptr, saved_frame_base]
    exact Crypto.BlsFpToBytes.ARM64.stack_aligned_sub _ _ (eq_of_beq c.alignedSP) (by decide)
  have readable (i : Fin 4) : s.mem.canRead (released s + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    rw [released_address ptr]
    exact caller_region_read _ _ (saved_frame_valid c)
      (fun p h => ctx.read p (c.readStack p (saved_frame_inside c p h))) _ _
      (by have := i.isLt; change 8 * i.val + 8 ≤ 32; omega)
  have effect := leave_effect s aligned readable
  have running : (runDecoded leave s).status = .Running := by rw [effect]; exact live
  obtain ⟨trace, _, run⟩ := wrapper_fragment leave_checked pc (ctx.loaded .wrapper) running
  rw [effect] at run
  exact ⟨trace, run⟩

end Crypto.BlsFp2Inverse.ARM64
