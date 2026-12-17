import Proofs.BlsG2Uncompress.X86ReturnReplay
import Proofs.BlsG2Uncompress.X86CheckedStores
import Proofs.BlsG2Uncompress.X86OutputCopy

set_option maxRecDepth 30000
set_option maxHeartbeats 7000000

namespace Crypto.BlsG2Uncompress.X86_64

open X86 Crypto.Baseline
open Crypto.BlsG1Uncompress.X86_64 (DataGrants wrapper_replay_image wrapper_observations_length)
open Crypto.X86_64 (Event DataByte)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (leaWord lea_word_effect)
open Crypto.BlsG1Neg (copyRegion)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority observations replay_observes observations_append
  copySequence copyEventsSeries copy_sequence_events)

theorem output_copy_observations (s : Cpu) (live : s.ms = none) :
    observations outputCopy s =
      [(s.rip, leaWord .rcx .rsp 0 4, []), (s.rip + 4#64, leaWord .rdx .rbp 0 4, [])] ++
        copyEventsSeries (s.rip + 8#64) (s.regs.get .rsp) (s.regs.get .rbp) 36 := by
  rw [outputCopy, observations_append]
  have setup : execute [leaWord .rcx .rsp 0 4, leaWord .rdx .rbp 0 4] s =
      { s with
        regs := (s.regs.set .rcx (s.regs.get .rsp)).set .rdx (s.regs.get .rbp),
        rip := s.rip + 8#64 } := by
    simp only [execute, List.foldl_cons, List.foldl_nil]
    rw [lea_word_effect _ _ _ _ _ live, lea_word_effect _ _ _ _ _ (by exact live)]
    simp (config := {decide := true}) [Regs.get_set_ne, BitVec.add_assoc]
  rw [setup, copy_sequence_events _ _ (by exact live)]
  simp (config := {decide := true}) [observations, leaWord, fromReg,
    Crypto.BlsFpNeg.X86_64.localAccesses, Crypto.Poly1305.X86_64.localAccesses,
    Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses,
    step, Cpu.stopped, live, Cpu.setReg, Cpu.setRip,
    Ea.offset, Regs.get_set_ne, Regs.get_set_same]

theorem profile_output_copy_paired (fast : Bool) {base : Val} {rightsA rightsB : Authority} (a b : Cpu)
    (pcA : a.rip = base + 0x38a#64) (pcB : b.rip = base + 0x38a#64)
    (imageA : loaded (instructions fast) base a) (imageB : loaded (instructions fast) base b)
    (entryA : CodeAuthority (instructions fast) base rightsA)
    (entryB : CodeAuthority (instructions fast) base rightsB)
    (liveA : a.ms = none) (liveB : b.ms = none)
    (sameStack : a.regs.get .rsp = b.regs.get .rsp) (sameOut : a.regs.get .rbp = b.regs.get .rbp)
    (readableA : (copyRegion (a.regs.get .rsp) 36).Valid) (readableB : (copyRegion (b.regs.get .rsp) 36).Valid)
    (writableA : (copyRegion (a.regs.get .rbp) 36).Valid) (writableB : (copyRegion (b.regs.get .rbp) 36).Valid)
    (apartA : (copyRegion (a.regs.get .rsp) 36).Disjoint (copyRegion (a.regs.get .rbp) 36))
    (apartB : (copyRegion (b.regs.get .rsp) 36).Disjoint (copyRegion (b.regs.get .rbp) 36))
    (grantsA : DataGrants rightsA outputCopy a) (grantsB : DataGrants rightsB outputCopy b) :
    ∃ events, LinkedReplay (profileWrapperFamily fast base) rightsA a events (execute outputCopy a) ∧
      LinkedReplay (profileWrapperFamily fast base) rightsB b events (execute outputCopy b) ∧
      OutputCopied a (execute outputCopy a) ∧ OutputCopied b (execute outputCopy b) ∧ events.length = outputCopy.length := by
  have factsA := copy_output a liveA readableA writableA apartA
  have factsB := copy_output b liveB readableB writableB apartB
  obtain ⟨eventsA, runA⟩ := wrapper_replay_image (output_checked fast) pcA imageA entryA grantsA factsA.live
  obtain ⟨eventsB, runB⟩ := wrapper_replay_image (output_checked fast) pcB imageB entryB grantsB factsB.live
  have matched : eventsA = eventsB := by
    rw [replay_observes runA, replay_observes runB, output_copy_observations a liveA,
      output_copy_observations b liveB, pcA, pcB, sameStack, sameOut]
  exact ⟨eventsA, profile_wrapper_linked runA, profile_wrapper_linked (matched.symm ▸ runB), factsA, factsB, by rw [replay_observes runA, wrapper_observations_length]⟩

#print axioms output_copy_observations
#print axioms profile_output_copy_paired

end Crypto.BlsG2Uncompress.X86_64
