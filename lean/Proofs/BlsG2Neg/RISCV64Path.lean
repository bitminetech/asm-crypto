import Proofs.BlsG2Neg.RISCV64Epilogue
import Proofs.BlsG1Neg.RISCV64CodeFrame

namespace Crypto.BlsG2Neg.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU Access)
open Crypto.Poly1305.RISCV64
  (CodeGrants DataGrants Op Replay execute fragment_replay loaded)
open Crypto.BlsG1Neg.RISCV64 (replay_keeps_code)
open Crypto.ARM64.Imported (allPerm_true_iff read8_of_cell)
open Crypto.HMACSHA256.RISCV64 (allPerm_eq_of_perm)
open Crypto.Keccak256 (byteLength)

def complete (s : CPU) : CPU := execute afterCall (afterFp2 s)

structure Executed {base : Addr} (c : Invocation base) (early mid late : List (List Access)) : Prop where
  setup : Replay riscvInstructions base c.cpu (wrapperPrefix ++ [call]) early (called c.cpu)
  childPlaced : Crypto.BlsFp2NegStandard.RISCV64.Placed (called c.cpu) (called c.cpu)
  child : Crypto.BlsFp2NegStandard.RISCV64.Path (called c.cpu) (called c.cpu) mid (afterFp2 c.cpu)
  childEvents : mid = Crypto.BlsFp2NegStandard.RISCV64.observation (called c.cpu)
  suffix : Replay riscvInstructions base (afterFp2 c.cpu) afterCall late (complete c.cpu)

private theorem poly_exec_kept {bytes : List (Array UInt8)} {address keptBase : Addr} {s t : CPU}
    {code : List Op} {events : List (List Access)} (replay : Replay bytes address s code events t)
    {n : Nat} (codeExec : s.mem.canExec keptBase n = true) : t.mem.canExec keptBase n = true := by
  induction replay with
  | nil => exact codeExec
  | @step state middle op _ _ _ _ _ ih =>
    apply ih
    simp only [Arm64.Memory.canExec, allPerm_eq_of_perm (Op.permissions op state) (·.x)]
    exact codeExec

private theorem aes_segment_keeps_code {bytes protectedBytes : List (Array UInt8)} {address keptBase : Addr}
    {s t : CPU} {events : List (List Access)}
    (replay : Crypto.P256.ModAdd.RISCV64.Linked.Replay bytes address s events t)
    (image : loaded protectedBytes keptBase s) (authority : CodeGrants protectedBytes keptBase s) :
    loaded protectedBytes keptBase t ∧ CodeGrants protectedBytes keptBase t := by
  induction replay with
  | nil => exact ⟨image, authority⟩
  | @step s _ op _ _ grants _ ih =>
    have keeps : ∀ i < byteLength protectedBytes,
        (op.step s).mem.cells (keptBase + BitVec.ofNat 64 i) = s.mem.cells (keptBase + BitVec.ofNat 64 i) := by
      intro i hi
      have permission := (allPerm_true_iff _ _ _ _).mp authority.executable i hi
      exact op.protected_cell s _ grants (by simp [permission])
    apply ih
    · intro i hi
      exact (congrArg UInt8.ofBitVec (read8_of_cell _ (keeps i hi))).trans (image i hi)
    · refine ⟨authority.align, ?_⟩
      simp only [Arm64.Memory.canExec, allPerm_eq_of_perm (op.permissions s) (·.x)]
      exact authority.executable

theorem child_keeps_code {bytes : List (Array UInt8)} {address : Addr} {start s t : CPU} {events : List (List Access)}
    (replay : Crypto.BlsFp2NegStandard.RISCV64.Path start s events t)
    (image : loaded bytes address s) (authority : CodeGrants bytes address s) :
    loaded bytes address t ∧ CodeGrants bytes address t := by
  induction replay with
  | nil => exact ⟨image, authority⟩
  | segment _ first _ ih =>
    obtain ⟨mapped, grants⟩ := aes_segment_keeps_code first image authority
    exact ih mapped grants

private theorem child_placement {base : Addr} {c : Invocation base} (r : Ready c)
    {early : List (List Access)}
    (setup : Replay riscvInstructions base c.cpu (wrapperPrefix ++ [call]) early (called c.cpu)) :
    Crypto.BlsFp2NegStandard.RISCV64.Placed (called c.cpu) (called c.cpu) := by
  have image_grants (i : Image) (even : (i.address base).toNat % 2 = 0) :
      CodeGrants i.bytes (i.address base) c.cpu :=
    ⟨even, (allPerm_true_iff _ _ _ _).mpr (fun j hj =>
      (allPerm_true_iff _ _ _ _).mp (c.nativeExecutable i) j (by omega))⟩
  have neg := replay_keeps_code setup (c.nativeImage .callee) (image_grants .callee c.callee_even)
  have coefficient := replay_keeps_code setup (c.nativeImage .coefficient) (image_grants .coefficient c.leaf_even)
  have calleeExec := poly_exec_kept setup (c.nativeExecutable .callee)
  have coeffExec := poly_exec_kept setup (c.nativeExecutable .coefficient)
  constructor
  · intro image
    cases image with
    | caller =>
      change loaded Crypto.BlsFp2NegStandard.riscvInstructions (called c.cpu).pc (called c.cpu)
      rw [r.pc]
      exact neg.1
    | fpNeg =>
      change loaded Crypto.BlsFpNeg.StandardImage.riscvInstructions
        ((called c.cpu).pc + BitVec.ofInt 64 Crypto.BlsFp2NegStandard.riscvReferenceDelta) (called c.cpu)
      rw [r.pc]
      exact coefficient.1
  · intro image
    cases image with
    | caller =>
      change (called c.cpu).mem.canExec (called c.cpu).pc (byteLength Crypto.BlsFp2NegStandard.riscvInstructions + 2) = true
      rw [r.pc]
      exact calleeExec
    | fpNeg =>
      change (called c.cpu).mem.canExec ((called c.cpu).pc + BitVec.ofInt 64 Crypto.BlsFp2NegStandard.riscvReferenceDelta)
        (byteLength Crypto.BlsFpNeg.StandardImage.riscvInstructions + 2) = true
      rw [r.pc]
      exact coeffExec
  · intro image
    cases image with
    | caller =>
      change (called c.cpu).pc.toNat % 2 = 0
      rw [r.pc]
      exact c.callee_even
    | fpNeg =>
      change ((called c.cpu).pc + BitVec.ofInt 64 Crypto.BlsFp2NegStandard.riscvReferenceDelta).toNat % 2 = 0
      rw [r.pc]
      exact c.leaf_even

set_option maxRecDepth 8192 in
theorem native_path {base : Addr} (c : Invocation base) (r : Ready c) (returned : Returned c) :
    ∃ early middle late, Executed c early middle late := by
  obtain ⟨first, writes⟩ := prefix_replay c.cpu c.pc (c.nativeImage .wrapper) c.code_grants (invocation_grants c)
  obtain ⟨image, granted⟩ := writes.keeps_code (c.nativeImage .wrapper) c.code_grants
  have atCall : (prepared c.cpu).pc = base + BitVec.ofNat 64 riscvCallOffset := by
    rw [prepared_pc, c.pc]
    rfl
  obtain ⟨edge, jump⟩ := fragment_replay call_checked atCall image granted (show DataGrants [call] (prepared c.cpu) from
    ⟨rfl, True.intro⟩)
  have edgePath : Replay riscvInstructions base (prepared c.cpu) [call] edge (called c.cpu) := jump
  have entered := writes.append edgePath
  have placed := child_placement r entered
  have child := Crypto.BlsFp2NegStandard.RISCV64.run r.boundary placed r.permissions
  obtain ⟨wrapperLoaded, wrapperCode⟩ := entered.keeps_code (c.nativeImage .wrapper) c.code_grants
  obtain ⟨resumed, resumedCode⟩ := child_keeps_code child wrapperLoaded wrapperCode
  obtain ⟨late, finished⟩ := fragment_replay return_checked returned.pc resumed resumedCode (epilogue_grants c r returned)
  exact ⟨first ++ edge, _, late, ⟨entered, placed, child, rfl, finished⟩⟩

end Crypto.BlsG2Neg.RISCV64
