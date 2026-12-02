import Proofs.AES128CTR.X86SboxExecution
import Proofs.AES128CTR.X86BitsliceLeaf

namespace Crypto.AES128CTR.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.ARM64.Imported (region_store_delta)

attribute [local irreducible] execute runMultiplication initializeSbox runAffineLane

private theorem sbox_operation_outside (s : Cpu) (op : SboxOperation) (live : s.ms = none)
    (branch : canonical (s.rip + 29#64) = true) (p : Val)
    (outside : 320 ≤ (p - s.regs.get .rsp).toNat) :
    (runSboxOperation s op).mem.read p = s.mem.read p := by
  cases op with
  | square =>
    obtain ⟨_, _, memory, _⟩ := square_effect s live
    change (execute squareCode s).mem.read p = _
    rw [memory]
  | store slot =>
    obtain ⟨memory, _, _, _⟩ := store_scratch_effect s (workspaceOffset slot) live
    have span : workspaceOffset slot + 64 ≤ 320 := by
      unfold workspaceOffset
      have := slot.isLt
      omega
    change (execute (storeScratchCode (workspaceOffset slot)) s).mem.read p = _
    rw [memory]
    exact lane_stores_outside _ _ _ _ _ (region_store_delta _ _ _ _ _ span outside)
  | multiply slot =>
    let before := execute multiplyPrep s
    obtain ⟨zero, count, memory, _, _, active, cursor⟩ := multiply_prep_effect s live
    have address : canonical before.rip = true := by rwa [cursor]
    obtain ⟨_, _, unchanged, _⟩ :=
      multiplication_effect before (workspaceOffset slot) count zero active address
    change (runMultiplication before (workspaceOffset slot) 8).mem.read p = _
    change before.mem = _ at memory
    rw [unchanged, memory]

private theorem sbox_fold_outside (s : Cpu) (ops : List SboxOperation) (live : s.ms = none)
    (addresses : canonicalSpan s.rip ((ops.map sboxSpan).sum + 29)) (p : Val)
    (outside : 320 ≤ (p - s.regs.get .rsp).toNat) :
    (ops.foldl runSboxOperation s).mem.read p = s.mem.read p := by
  induction ops generalizing s with
  | nil => rfl
  | cons op rest ih =>
    let next := runSboxOperation s op
    have branch : canonical (s.rip + 29#64) = true := addresses 29 (by omega)
    obtain ⟨_, frame, pc⟩ := sbox_operation_effect s op live branch
    have nextCode : canonicalSpan next.rip ((rest.map sboxSpan).sum + 29) := by
      intro n within
      rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add]
      apply addresses
      simp only [List.map_cons, List.sum_cons]
      omega
    have safe : 320 ≤ (p - next.regs.get .rsp).toNat := by rw [frame.stack]; exact outside
    exact (ih next frame.running nextCode safe).trans (sbox_operation_outside s op live branch p outside)

theorem sbox_body_outside (s : Cpu) (live : s.ms = none) (separate : SboxInputSeparation s)
    (addresses : canonicalSpan (s.rip + 110#64) ((sboxOperations.map sboxSpan).sum + 29)) (p : Val)
    (outsideStack : 320 ≤ (p - s.regs.get .rsp).toNat) (outsideOut : 64 ≤ (p - s.regs.get .rdi).toNat) :
    (executeSboxBody s).mem.read p = s.mem.read p := by
  let initialized := initializeSbox s
  let core := executeSboxCore initialized
  obtain ⟨_, _, startSP, startPtr, active⟩ := initialize_effect s live separate
  have code : canonicalSpan initialized.rip ((sboxOperations.map sboxSpan).sum + 29) := by
    rw [initialize_cursor s live]
    exact addresses
  obtain ⟨_, regs, _⟩ := sbox_fold_effect initialized sboxOperations active code
  obtain ⟨affineMem, _, _, _, _⟩ := affine_fold_effect core regs.running (List.finRange 8)
  have outer : 64 ≤ (p - core.regs.get .rdi).toNat := by
    change 64 ≤ (p - (sboxOperations.foldl runSboxOperation initialized).regs.get .rdi).toNat
    rw [regs.output, startPtr]
    exact outsideOut
  have scratch : 320 ≤ (p - initialized.regs.get .rsp).toNat := by
    rw [startSP]
    exact outsideStack
  change ((List.finRange 8).foldl runAffineLane core).mem.read p = _
  rw [affineMem]
  change (writeLanes core.mem (core.regs.get .rdi) (affine (squareOutputs core)) (List.finRange 8)).read p = _
  exact (lane_stores_outside _ _ _ _ _ outer).trans
    ((sbox_fold_outside initialized sboxOperations active code p scratch).trans
      (initialize_outside s live p (Nat.le_trans (by decide) outsideStack)))

theorem sbox_body_read_outside (s : Cpu) (live : s.ms = none) (separate : SboxInputSeparation s)
    (addresses : canonicalSpan (s.rip + 110#64) ((sboxOperations.map sboxSpan).sum + 29)) (p : Val)
    (outside : ∀ j : Fin 8, 320 ≤ ((p + BitVec.ofNat 64 j.val) - s.regs.get .rsp).toNat ∧
      64 ≤ ((p + BitVec.ofNat 64 j.val) - s.regs.get .rdi).toNat) :
    (executeSboxBody s).mem.readSize .q p = s.mem.readSize .q p := by
  apply Mem.readN_congr _ _ _ 8
  intro j valid
  have apart := outside ⟨j, valid⟩
  exact sbox_body_outside s live separate addresses _ apart.1 apart.2

end Crypto.AES128CTR.X86_64
