import Proofs.KzgFrInverse.X86CopySupport
import Proofs.KzgFrInverse.X86ReturnSupport
import Proofs.BlsFpSqrt.X86StandardPublicSquare
namespace Crypto.BlsFpSqrt.X86_64.Standard
open Crypto.BlsFpSqrt.X86_64 (compareWord compare_word xorRight accumulateWord repetitions scan compareTest reject compare_start compareStart compareSetup copySetup finish reported setStatus report copied copy_result)
open X86 Crypto.Baseline
open Crypto.Poly1305.X86_64 (lea_word_effect execute_append)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsG1Neg.X86_64 (copySequence)
open Crypto.X25519.Mul.X86_64 (publicEvents publicEvents_append pure_observe)
open Crypto.Kzg.FrInverse.X86_64 (copy_trace return_public)
open Crypto.HMACSHA256.X86_64 (returnCode)

private theorem finish_public {s t : Cpu} (n : Val) (pc : s.rip = t.rip)
    (sp : s.regs.get .rsp = t.regs.get .rsp) (left : s.ms = none) (right : t.ms = none) :
    publicEvents (finish n) s = publicEvents (finish n) t := by
  have tail := return_public 104#64 (s := reported s n) (t := reported t n)
    left right (by simp only [reported, pc])
    (by simp (config := {decide := true}) [reported, Regs.get_set_ne, sp])
  change (s.rip, setStatus n, []) :: publicEvents (returnCode 104#64 4) (step (setStatus n) s) =
    (t.rip, setStatus n, []) :: publicEvents (returnCode 104#64 4) (step (setStatus n) t)
  rw [report s n left, report t n right, pc, tail]

private theorem copy_fields (s : Cpu) (live : s.ms = none) :
    (execute copySetup s).rip = s.rip + 7#64 ∧ (execute copySetup s).ms = none ∧
    (execute copySetup s).regs.get .rcx = s.regs.get .rsp ∧ (execute copySetup s).regs.get .rdx = s.regs.get .rbx := by
  simp only [copySetup, execute, List.foldl_cons, List.foldl_nil]
  rw [lea_word_effect _ _ _ _ _ live, lea_word_effect _ _ _ _ _ (by exact live)]
  simp (config := {decide := true}) [live, Regs.get_set_ne, BitVec.add_assoc]

private theorem copy_public {s t : Cpu} (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp)
    (dst : s.regs.get .rbx = t.regs.get .rbx) (left : s.ms = none) (right : t.ms = none) :
    publicEvents (copySetup ++ copySequence 6) s = publicEvents (copySetup ++ copySequence 6) t := by
  obtain ⟨a, al, ap, ad⟩ := copy_fields s left
  obtain ⟨b, bl, bp, bd⟩ := copy_fields t right
  have setup : publicEvents copySetup s = publicEvents copySetup t := by
    apply pure_observe _ _ pc al bl
    · intro i has u
      simp only [copySetup, List.mem_cons, List.not_mem_nil, or_false] at has
      rcases has with rfl | rfl <;> rfl
    · decide +kernel
  rw [publicEvents_append, publicEvents_append, setup, copy_trace 6 _ al, copy_trace 6 _ bl,
    a, b, ap, bp, ad, bd, pc, sp, dst]

theorem tail_public {fast : Bool} {base : Val} {c d : Invocation fast base} {s t : Cpu} (same : SamePublic c d)
    (left : AtTail c s) (right : AtTail d t) :
    publicEvents (tailProgram (accepted c.cpu)) s = publicEvents (tailProgram (accepted d.cpu)) t := by
  have pc : s.rip = t.rip := by rw [left.pc, right.pc, same.status]
  have sp : s.regs.get .rsp = t.regs.get .rsp := by
    rw [left.stack, right.stack, candidate_address, candidate_address, same.stack]
  have dst : s.regs.get .rbx = t.regs.get .rbx := by rw [left.destination, right.destination, same.output]
  rw [← same.status]
  cases accepted c.cpu
  · exact finish_public 10 pc sp left.live right.live
  · unfold tailProgram
    simp only [if_true]
    rw [publicEvents_append (copySetup ++ copySequence 6) (finish 0) s,
      publicEvents_append (copySetup ++ copySequence 6) (finish 0) t]
    change _ ++ publicEvents (finish 0) (copied s) = _ ++ publicEvents (finish 0) (copied t)
    rw [copy_public pc sp dst left.live right.live]
    have a := copy_result s left.live
    have b := copy_result t right.live
    have nextSp : (copied s).regs.get .rsp = (copied t).regs.get .rsp := by
      rw [a.saved .rsp (by decide) (by decide) (by decide), b.saved .rsp (by decide) (by decide) (by decide), sp]
    rw [finish_public 0 (by rw [a.pc, b.pc, pc]) nextSp a.live b.live]

end Crypto.BlsFpSqrt.X86_64.Standard
