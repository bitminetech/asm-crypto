import Proofs.BlsFpPow.ARMSaved
import Proofs.KzgFrInverse.ARMRestoration
import Proofs.KzgFrInverse.RegionSlice

namespace Crypto.BlsFpPow.ARM64

open Arm64
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256.ARM64 (restoreCode savedRegister)
open Crypto.Kzg.FrInverse.ARM64 (Restoration restore_effect subregion_member)
open Crypto.Poly1305.ARM64 (addImm run_append)

def release (s : State) : State := (s.writeReg64 .sp (s.sp + 816#64)).advancePC

private theorem release_memory (s : State) : (release s).mem = s.mem := by
  cases s
  rfl

theorem release_sp (s : State) : (release s).sp = s.sp + 816#64 := rfl

theorem release_pc (s : State) : (release s).pc = s.pc + 4#64 := by
  simp [release, State.advancePC, State.writeReg64, State.setPC]

private theorem release_status (s : State) : (release s).status = s.status := by
  cases s
  rfl

theorem release_effect (s : State) : runDecoded [addImm .sp .sp 816] s = release s := by
  change (s.writeReg64 .sp (AddWithCarry64 s.sp 816#64 false).1).advancePC = _
  rw [addWithCarry64_add]
  rfl

theorem leave_split (s : State) : runDecoded leave s = runDecoded (restoreCode 96#64) (release s) := by
  rw [leave, run_append, release_effect]

structure Returned (entry before after : State) : Prop where
  pc : after.pc = entry.readReg64 .lr
  sp : after.sp = entry.sp
  memory : after.mem = before.mem
  status : after.status = before.status
  preserved : ∀ i : Fin 12, after.readReg64 (savedRegister i.val) = entry.readReg64 (savedRegister i.val)

structure ReturnArea {base : Word} (c : Invocation base) (s : State) : Prop where
  stack : s.sp = localBase c.cpu
  readable : ∀ i : Fin 12, s.mem.canRead ((savedArea c.cpu).base + BitVec.ofNat 64 (8 * i.val)) 8 = true
  saved : SavedIntact c s

theorem ReturnArea.restoration {base : Word} (c : Invocation base) {s : State} (f : ReturnArea c s) :
    Restoration c.cpu (release s) := by
  have savedSP : (release s).sp = c.cpu.sp - 96#64 := by
    rw [release_sp, f.stack, localBase]
    bv_omega
  have aligned : (release s).spAligned = true := by
    unfold State.spAligned
    rw [savedSP, c.save_aligned]
    rfl
  have read (i : Fin 12) : (release s).mem.canRead ((release s).sp + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    rw [release_memory, savedSP, ← saved_base]
    exact f.readable i
  have preserved (i : Fin 12) : (release s).mem.read64 ((release s).sp + BitVec.ofNat 64 (8 * i.val)) =
      c.cpu.readReg64 (savedRegister i.val) := by
    rw [release_memory, savedSP, ← saved_base]
    exact f.saved.word i
  exact ⟨savedSP, aligned, read, preserved⟩

set_option maxRecDepth 15000 in
theorem restore_saved {base : Word} (c : Invocation base) {s : State} (f : ReturnArea c s) : Returned c.cpu s (runDecoded leave s) := by
  have facts := restore_effect (f.restoration c)
  rw [leave_split]
  exact ⟨facts.1, facts.2.1, facts.2.2.1.trans (release_memory s), facts.2.2.2.1.trans (release_status s), facts.2.2.2.2⟩

theorem return_path {base : Word} (c : Invocation base) {s : State} (f : ReturnArea c s)
    (site : s.pc = base + 436#64) (live : s.status = .Running)
    (code : (imageAt base .wrapper).CodeLoaded s.mem) :
    ∃ events, LinkedExecution (imageAt base) s events (runDecoded leave s) ∧ Returned c.cpu s (runDecoded leave s) := by
  have returned := restore_saved c f
  have exactBytes : Checked 436 leave := by decide +kernel
  obtain ⟨events, _, walk⟩ := wrapper_fragment exactBytes site code (returned.status.trans live)
  exact ⟨events, walk, returned⟩

end Crypto.BlsFpPow.ARM64
