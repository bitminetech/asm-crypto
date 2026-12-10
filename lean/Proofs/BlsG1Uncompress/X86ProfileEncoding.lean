import Proofs.BlsG1Uncompress.X86FiniteInput
import Proofs.BlsG1Uncompress.X86ProfileWrapper
import Proofs.BlsG1Neg.X86CopyTrace

set_option maxRecDepth 20000

namespace Crypto.BlsG1Uncompress.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (execute_append leaWord lea_word_effect)
open Crypto.BlsG1Neg.X86_64 (copySequence copy_sequence_events observations observations_append replay_observes CodeAuthority)
open Crypto.X86_64.Linked (LinkedReplay)

theorem profile_encoding_checked (fast : Bool) :
    checkFragmentIn (profileWrapperBytes fast) 0x117 encodingCopy = true := by
  cases fast <;> decide +kernel

theorem profile_clear_flags_checked (fast : Bool) :
    checkFragmentIn (profileWrapperBytes fast) 0x176 [clearFlags] = true := by
  cases fast <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem encoding_observations (s : Cpu) (live : s.ms = none) :
    observations encodingCopy s =
      [(s.rip, leaWord .rcx .rbx 0 3, []),
       (s.rip + 3#64, leaWord .rdx .rsp 144 8, [])] ++
        Crypto.BlsG1Neg.X86_64.copyEventsSeries (s.rip + 11#64)
          (s.regs.get .rbx) (s.regs.get .rsp + 144#64) 6 := by
  rw [encodingCopy, observations_append]
  have setup : execute [leaWord .rcx .rbx 0 3, leaWord .rdx .rsp 144 8] s =
      { s with
        regs := (s.regs.set .rcx (s.regs.get .rbx)).set .rdx (s.regs.get .rsp + 144#64)
        rip := s.rip + 11#64 } := by
    simp only [execute, List.foldl_cons, List.foldl_nil]
    rw [lea_word_effect _ _ _ _ _ live, lea_word_effect _ _ _ _ _ (by exact live)]
    simp (config := {decide := true}) [Regs.get_set_ne, BitVec.add_assoc]
  rw [setup, copy_sequence_events _ _ (by exact live)]
  simp (config := {decide := true}) [observations, leaWord, Crypto.ChaCha20.X86_64.fromReg,
    Crypto.BlsFpNeg.X86_64.localAccesses, Crypto.Poly1305.X86_64.localAccesses,
    Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses,
    Crypto.X86_64.operandAccess, step, Cpu.stopped, live, Cpu.setReg, Cpu.setRip,
    Ea.addr, Ea.offset, Cpu.getReg, Regs.get_set_ne, Regs.get_set_same, BitVec.add_assoc]

theorem profile_encoding_paired (fast : Bool) {base : Val} {rightsS rightsT : Authority} (s t : Cpu)
    (pcS : s.rip = base + 0x117#64) (pcT : t.rip = base + 0x117#64)
    (sameInput : s.regs.get .rbx = t.regs.get .rbx) (sameStack : s.regs.get .rsp = t.regs.get .rsp)
    (imageS : Crypto.X86_64.FieldReplay.loaded (profileWrapperBytes fast) base s)
    (imageT : Crypto.X86_64.FieldReplay.loaded (profileWrapperBytes fast) base t)
    (codeS : CodeAuthority (profileWrapperBytes fast) base rightsS) (codeT : CodeAuthority (profileWrapperBytes fast) base rightsT)
    (liveS : s.ms = none) (liveT : t.ms = none)
    (sourceS : (Crypto.BlsG1Neg.copyRegion (s.regs.get .rbx) 6).Valid)
    (sourceT : (Crypto.BlsG1Neg.copyRegion (t.regs.get .rbx) 6).Valid)
    (destS : (Crypto.BlsG1Neg.copyRegion (maskedArea s) 6).Valid)
    (destT : (Crypto.BlsG1Neg.copyRegion (maskedArea t) 6).Valid)
    (apartS : (Crypto.BlsG1Neg.copyRegion (s.regs.get .rbx) 6).Disjoint (Crypto.BlsG1Neg.copyRegion (maskedArea s) 6))
    (apartT : (Crypto.BlsG1Neg.copyRegion (t.regs.get .rbx) 6).Disjoint (Crypto.BlsG1Neg.copyRegion (maskedArea t) 6))
    (grantsS : DataGrants rightsS encodingCopy s) (grantsT : DataGrants rightsT encodingCopy t) :
    ∃ events, LinkedReplay (profileWrapperFamily fast base) rightsS s events (execute encodingCopy s) ∧
      LinkedReplay (profileWrapperFamily fast base) rightsT t events (execute encodingCopy t) ∧ events.length = encodingCopy.length := by
  obtain ⟨a, runS⟩ := wrapper_replay_image (profile_encoding_checked fast) pcS imageS codeS grantsS (copy_encoding s liveS sourceS destS apartS).live
  obtain ⟨b, runT⟩ := wrapper_replay_image (profile_encoding_checked fast) pcT imageT codeT grantsT (copy_encoding t liveT sourceT destT apartT).live
  have same : a = b := by
    rw [replay_observes runS, replay_observes runT, encoding_observations s liveS,
      encoding_observations t liveT, pcS, pcT, sameInput, sameStack]
  exact ⟨a, profile_wrapper_linked runS, same.symm ▸ profile_wrapper_linked runT, by rw [replay_observes runS, wrapper_observations_length] <;> rfl⟩

theorem clear_flags_observations (s : Cpu) :
    observations [clearFlags] s = [(s.rip, clearFlags,
      [⟨false, maskedArea s, 1⟩, ⟨true, maskedArea s, 1⟩])] := by
  simp (config := {decide := true}) [observations, clearFlags, maskedArea,
    Crypto.BlsFpNeg.X86_64.localAccesses, Crypto.Poly1305.X86_64.localAccesses,
    Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses,
    Crypto.X86_64.operandAccess, Crypto.ChaCha20.X86_64.fromReg, Ea.addr, Ea.offset]

theorem profile_clear_flags_paired (fast : Bool) {base : Val} {rightsS rightsT : Authority} (s t : Cpu)
    (pcS : s.rip = base + 0x176#64) (pcT : t.rip = base + 0x176#64)
    (sameStack : s.regs.get .rsp = t.regs.get .rsp)
    (imageS : Crypto.X86_64.FieldReplay.loaded (profileWrapperBytes fast) base s)
    (imageT : Crypto.X86_64.FieldReplay.loaded (profileWrapperBytes fast) base t)
    (codeS : CodeAuthority (profileWrapperBytes fast) base rightsS) (codeT : CodeAuthority (profileWrapperBytes fast) base rightsT)
    (liveS : s.ms = none) (liveT : t.ms = none)
    (grantsS : DataGrants rightsS [clearFlags] s) (grantsT : DataGrants rightsT [clearFlags] t) :
    ∃ events, LinkedReplay (profileWrapperFamily fast base) rightsS s events (step clearFlags s) ∧
      LinkedReplay (profileWrapperFamily fast base) rightsT t events (step clearFlags t) ∧ events.length = 1 := by
  have endS : (execute [clearFlags] s).ms = none := (clear_effect s liveS).2.2.1
  have endT : (execute [clearFlags] t).ms = none := (clear_effect t liveT).2.2.1
  obtain ⟨a, runS⟩ := wrapper_replay_image (profile_clear_flags_checked fast) pcS imageS codeS grantsS endS
  obtain ⟨b, runT⟩ := wrapper_replay_image (profile_clear_flags_checked fast) pcT imageT codeT grantsT endT
  have same : a = b := by
    rw [replay_observes runS, replay_observes runT, clear_flags_observations,
      clear_flags_observations, pcS, pcT]
    simp [maskedArea, sameStack]
  exact ⟨a, profile_wrapper_linked runS, same.symm ▸ profile_wrapper_linked runT, by rw [replay_observes runS, wrapper_observations_length] <;> rfl⟩

def afterEncoding (s : Cpu) : Cpu := execute encodingCopy s
def afterMask (s : Cpu) : Cpu := step clearFlags (afterEncoding s)

end Crypto.BlsG1Uncompress.X86_64
