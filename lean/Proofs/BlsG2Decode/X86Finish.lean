import Proofs.BlsG2Decode.X86Return
import Proofs.BlsG1Uncompress.X86CallerCopyGrants
import Proofs.BlsG2Uncompress.X86OutputReplay

set_option maxRecDepth 25000
set_option maxHeartbeats 4000000

namespace Crypto.BlsG2Decode.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event DataByte byteView)
open Crypto.X86_64.FieldReplay (Replay loaded)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsG1Neg (copyRegion)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority observations)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsG2Uncompress.X86_64 (outputCopy OutputCopied copy_output output_copy_observations)
open Crypto.BlsG1Uncompress.X86_64 (copy_region_grants)

theorem copy_checked (adx : Bool) : checkFragmentIn (bytes adx) 73 outputCopy = true := by
  cases adx <;> decide +kernel

theorem replay_observations {img : List (Array UInt8)} {base : Val} {rights : Authority}
    {s t : Cpu} {ops : List Instr} {events : List Event}
    (run : Replay decodeChunk img base rights s ops events t) :
    events = observations ops s := by
  induction run with
  | nil => rfl
  | step _ _ _ seen _ _ ih =>
    rw [observations, seen, Option.getD_some, ih]

theorem finish_copy {adx : Bool} {base : Val} {rights : Authority} {s : Cpu}
    (pc : s.rip = base + 73#64)
    (image : loaded (bytes adx) base s) (code : CodeAuthority (bytes adx) base rights) (live : s.ms = none)
    (src : (copyRegion (s.regs.get .rsp) 36).Valid) (dst : (copyRegion (s.regs.get .rbp) 36).Valid)
    (apart : (copyRegion (s.regs.get .rsp) 36).Disjoint (copyRegion (s.regs.get .rbp) 36))
    (read : ∀ p, (copyRegion (s.regs.get .rsp) 36).Contains p → canonical p = true ∧ rights.readable p)
    (write : ∀ p, (copyRegion (s.regs.get .rbp) 36).Contains p → canonical p = true ∧ rights.writable p) :
    LinkedReplay (wrapperFamily adx base) rights s (observations outputCopy s) (execute outputCopy s) ∧
      OutputCopied s (execute outputCopy s) := by
  have facts := copy_output s live src dst apart
  have grants := copy_region_grants (output_copy_observations s live)
    (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl <;> rfl)
    (checked_supported (copy_checked adx)) src dst read write
  obtain ⟨events, run⟩ := wrapper_replay (copy_checked adx) pc image code grants facts.live
  exact ⟨replay_observations run ▸ wrapper_link run, facts⟩

theorem finish_return {adx : Bool} {base : Val} {rights : Authority} {s : Cpu} (ok : Bool)
    (pc : s.rip = base + BitVec.ofNat 64 (returnOffset ok))
    (image : loaded (bytes adx) base s) (code : CodeAuthority (bytes adx) base rights) (live : s.ms = none)
    (target : canonical (s.mem.readSize .q (s.regs.get .rsp + 312#64 + 48#64)) = true)
    (read : ∀ i ≤ 6, ∀ p, DataByte ⟨false, s.regs.get .rsp + 312#64 + BitVec.ofNat 64 (8 * i), 8⟩ p →
      canonical p = true ∧ rights.readable p) :
    LinkedReplay (wrapperFamily adx base) rights s (observations (ReturnLane ok) s) (execute (ReturnLane ok) s) := by
  have facts := return_effect ok s live target
  obtain ⟨events, run⟩ := wrapper_replay (return_checked adx ok) pc image code
    (return_grants adx rights ok s live read) facts.2.2.2.2
  exact replay_observations run ▸ wrapper_link run

#print axioms copy_checked
#print axioms replay_observations
#print axioms finish_copy
#print axioms finish_return

end Crypto.BlsG2Decode.X86_64
