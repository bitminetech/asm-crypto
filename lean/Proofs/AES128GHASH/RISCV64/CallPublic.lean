import Proofs.AES128GHASH.RISCV64.CallCode
import Proofs.AES128GHASH.RISCV64.PublicFragment

namespace AES128GHASH.RV64

open Crypto.RISCV64 (CPU Reg)
open Crypto.Poly1305.RISCV64 (PublicFlow)

def entryPublicRegs : List Reg := [0, 1, 2, 10, 11, 12, 13]
def copyPublicRegs : List Reg := [0, 1, 2, 5, 10, 11, 12, 13]

private theorem public_fragment {ops : List GhashOp} {known selected : List Reg} {s t : CPU}
    (checked : (publicPath ops known).any (fun out => selected.all out.contains) = true)
    (same : PublicFlow known s t) :
    observations ops s = observations ops t ∧ PublicFlow selected (runGhash ops s) (runGhash ops t) := by
  cases answer : publicPath ops known with
  | none => simp [answer] at checked
  | some after =>
    have selectedKnown : selected.all after.contains = true := by
      simpa only [answer, Option.any_some] using checked
    obtain ⟨trace, next⟩ := public_path answer same
    exact ⟨trace, next.pc, fun r member =>
      next.regs r (List.contains_iff_mem.mp (List.all_eq_true.mp selectedKnown r member))⟩

private theorem observe_append (a b : List GhashOp) (s : CPU) :
    observations (a ++ b) s = observations a s ++ observations b (runGhash a s) := by
  induction a generalizing s with
  | nil => rfl
  | cons op rest ih => simp only [List.cons_append, observations, ih, runGhash, List.foldl_cons]

private theorem run_append (a b : List GhashOp) (s : CPU) :
    runGhash (a ++ b) s = runGhash b (runGhash a s) := by
  simp only [runGhash, List.foldl_append]

private theorem compose_public {a b : List GhashOp} {before after : List Reg}
    (first : ∀ {s t : CPU}, PublicFlow before s t →
      observations a s = observations a t ∧ PublicFlow after (runGhash a s) (runGhash a t))
    {s t : CPU} {finish : List Reg}
    (same : PublicFlow before s t)
    (second : ∀ {s t : CPU}, PublicFlow after s t →
      observations b s = observations b t ∧ PublicFlow finish (runGhash b s) (runGhash b t)) :
    observations (a ++ b) s = observations (a ++ b) t ∧
      PublicFlow finish (runGhash (a ++ b) s) (runGhash (a ++ b) t) := by
  obtain ⟨hit, ready⟩ := first same
  obtain ⟨rest, returned⟩ := second ready
  exact ⟨by rw [observe_append, observe_append, hit, rest],
    by rwa [run_append, run_append]⟩

private theorem enter_public {s t : CPU} (same : PublicFlow entryPublicRegs s t) :
    observations (enterCode.map GhashOp.aes) s = observations (enterCode.map GhashOp.aes) t ∧
      PublicFlow entryPublicRegs (runGhash (enterCode.map GhashOp.aes) s)
        (runGhash (enterCode.map GhashOp.aes) t) :=
  public_fragment (by decide +kernel) same

set_option maxRecDepth 400000 in
set_option maxHeartbeats 16000000 in
private theorem full_cycle_public {s t : CPU} (same : PublicFlow entryPublicRegs s t) :
    observations fullCycleCode s = observations fullCycleCode t ∧
      PublicFlow entryPublicRegs (runGhash fullCycleCode s) (runGhash fullCycleCode t) :=
  public_fragment (by decide +kernel) same

private theorem full_program_public (n : Nat) {s t : CPU} (same : PublicFlow entryPublicRegs s t) :
    observations (fullProgram n) s = observations (fullProgram n) t ∧
      PublicFlow entryPublicRegs (runGhash (fullProgram n) s) (runGhash (fullProgram n) t) := by
  induction n with
  | zero => exact ⟨rfl, same⟩
  | succ n ih =>
    change observations (fullProgram n ++ fullCycleCode) s = _ ∧ _
    obtain ⟨trace, next⟩ := ih
    obtain ⟨round, resulting⟩ := full_cycle_public next
    exact ⟨by rw [fullProgram, observe_append, observe_append, trace, round],
      by simpa only [fullProgram, run_append] using resulting⟩

private theorem copy_iter_public {s t : CPU} (same : PublicFlow copyPublicRegs s t) :
    observations (copyTailByte.map GhashOp.aes) s = observations (copyTailByte.map GhashOp.aes) t ∧
      PublicFlow copyPublicRegs (runGhash (copyTailByte.map GhashOp.aes) s)
        (runGhash (copyTailByte.map GhashOp.aes) t) :=
  public_fragment (by decide +kernel) same

private theorem copy_program_public (n : Nat) {s t : CPU} (same : PublicFlow copyPublicRegs s t) :
    observations (copyProgram n) s = observations (copyProgram n) t ∧
      PublicFlow copyPublicRegs (runGhash (copyProgram n) s) (runGhash (copyProgram n) t) := by
  induction n with
  | zero => exact ⟨rfl, same⟩
  | succ n ih =>
    obtain ⟨trace, next⟩ := ih
    obtain ⟨step, resulting⟩ := copy_iter_public next
    exact ⟨by rw [copyProgram, observe_append, observe_append, trace, step],
      by simpa only [copyProgram, run_append] using resulting⟩

private theorem tail_setup_public {s t : CPU} (same : PublicFlow entryPublicRegs s t) :
    observations (gatesCode ++ clearTail.map GhashOp.aes) s =
      observations (gatesCode ++ clearTail.map GhashOp.aes) t ∧
      PublicFlow copyPublicRegs (runGhash (gatesCode ++ clearTail.map GhashOp.aes) s)
        (runGhash (gatesCode ++ clearTail.map GhashOp.aes) t) :=
  public_fragment (by decide +kernel) same

set_option maxRecDepth 400000 in
set_option maxHeartbeats 16000000 in
private theorem tail_finish_public {s t : CPU} (same : PublicFlow copyPublicRegs s t) :
    observations (selectTail.map GhashOp.aes ++ blockCode) s =
      observations (selectTail.map GhashOp.aes ++ blockCode) t ∧
      PublicFlow entryPublicRegs (runGhash (selectTail.map GhashOp.aes ++ blockCode) s)
        (runGhash (selectTail.map GhashOp.aes ++ blockCode) t) :=
  public_fragment (by decide +kernel) same

private theorem tail_public (length : Nat) {s t : CPU} (same : PublicFlow entryPublicRegs s t) :
    observations (tailCode length) s = observations (tailCode length) t ∧
      PublicFlow entryPublicRegs (runGhash (tailCode length) s) (runGhash (tailCode length) t) := by
  have answer := compose_public
    (fun h => compose_public tail_setup_public h (fun mid => copy_program_public length mid)) same tail_finish_public
  simpa only [tailCode, List.append_assoc] using answer

private theorem body_public (length : Nat) {s t : CPU} (same : PublicFlow entryPublicRegs s t) :
    observations (bodyCode length) s = observations (bodyCode length) t ∧
      PublicFlow entryPublicRegs (runGhash (bodyCode length) s) (runGhash (bodyCode length) t) := by
  unfold bodyCode
  split
  · rw [List.append_nil]
    exact full_program_public _ same
  · exact compose_public (fun h => full_program_public _ h) same (fun h => tail_public _ h)

private theorem finish_public {s t : CPU} (same : PublicFlow entryPublicRegs s t) :
    observations finishCode s = observations finishCode t ∧
      PublicFlow [] (runGhash finishCode s) (runGhash finishCode t) :=
  public_fragment (by decide +kernel) same

theorem call_trace_public {s t : CPU} (same : PublicFlow entryPublicRegs s t) :
    observations (callCode (count s).toNat) s = observations (callCode (count t).toNat) t := by
  have size : (count s).toNat = (count t).toNat :=
    congrArg BitVec.toNat (same.regs 13#5 (by decide))
  rw [← size]
  have answer := compose_public enter_public same
    (fun h => compose_public (fun mid => body_public (count s).toNat mid) h finish_public)
  exact answer.1

#print axioms call_trace_public
end AES128GHASH.RV64
