import Proofs.BlsG1InSubgroup.X86ProbeReplay
import Proofs.BlsG1Add.X86StandardProbeTrace

namespace Crypto.BlsG1InSubgroup.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.P256.ModAdd.X86_64 (DataGrants data_grants_append)
open Crypto.BlsG1Compress.X86_64 (wrapperEvents wrapper_events_append)
open Crypto.BlsG1Add.Standard.X86_64 (scan_path_grants scan_repeat_public)
open Crypto.BlsFp2Neg.X86_64 (lea_reg)

set_option maxRecDepth 16000

theorem compare_data (s : Cpu) (a : Authority) (live : s.ms = none)
    (left : ∀ j < 48, canonical (s.regs.get .rsp + 288#64 + BitVec.ofNat 64 j) = true ∧
      a.readable (s.regs.get .rsp + 288#64 + BitVec.ofNat 64 j))
    (right : ∀ j < 48, canonical (s.regs.get .rsp + 240#64 + BitVec.ofNat 64 j) = true ∧
      a.readable (s.regs.get .rsp + 240#64 + BitVec.ofNat 64 j)) :
    DataGrants a compareCode s := by
  rw [compareCode, data_grants_append]
  refine ⟨⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩, ?_⟩
  apply scan_path_grants true a _ (by rw [compare_head s live]; exact live) 6 (by decide)
  · intro i j fit
    rw [compare_head s live, Regs.get_set_ne _ .rax .rcx _ (by decide),
      Regs.get_set_ne _ .rdx .rcx _ (by decide), Regs.get_set_same, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact left _ (by have := i.isLt; omega)
  · intro _ i j fit
    rw [compare_head s live, Regs.get_set_ne _ .rax .rdx _ (by decide), Regs.get_set_same,
      BitVec.add_assoc, ← BitVec.ofNat_add]
    exact right _ (by have := i.isLt; omega)

private theorem same_wrapper_events (ops : List Instr) (s : Cpu) :
    wrapperEvents ops s = Crypto.BlsG1Add.Standard.X86_64.wrapperEvents ops s := by
  induction ops generalizing s with
  | nil => rfl
  | cons i rest ih =>
    simp only [wrapperEvents, Crypto.BlsG1Add.Standard.X86_64.wrapperEvents, ih]

theorem compare_public_events {s t : Cpu} (pc : s.rip = t.rip)
    (stack : s.regs.get .rsp = t.regs.get .rsp) (ls : s.ms = none) (lt : t.ms = none) :
    wrapperEvents compareCode s = wrapperEvents compareCode t := by
  have leading (q : Cpu) (live : q.ms = none) :
      wrapperEvents compareHead q =
        [(q.rip, compareHead[0]!, []),(q.rip+8#64, compareHead[1]!, []),
         (q.rip+16#64, compareHead[2]!, [])] := by
    simp [compareHead, wrapperEvents, lea_reg, live,
      Crypto.P256.ModAdd.X86_64.dataAccesses, Crypto.X86_64.dataAccesses,
      Crypto.X86_64.operandAccess, BitVec.add_assoc]
  rw [compareCode, wrapper_events_append, wrapper_events_append, leading s ls, leading t lt, pc,
    same_wrapper_events _ (execute compareHead s), same_wrapper_events _ (execute compareHead t)]
  exact congrArg (fun tail => _ ++ tail) (scan_repeat_public true
    (by rw [compare_head s ls, compare_head t lt, pc])
    (by simp (config := {decide := true}) [compare_head s ls, compare_head t lt,
      Regs.get_set_ne, Regs.get_set_same, stack])
    (by intro _; simp (config := {decide := true}) [compare_head s ls, compare_head t lt,
      Regs.get_set_ne, Regs.get_set_same, stack])
    (by rw [compare_head s ls]; exact ls) (by rw [compare_head t lt]; exact lt) 6)

#print axioms compare_data
#print axioms compare_public_events

end Crypto.BlsG1InSubgroup.X86_64
