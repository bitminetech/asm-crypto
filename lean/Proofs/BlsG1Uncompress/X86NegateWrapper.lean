import Proofs.BlsG1Uncompress.X86NegateChild
import Proofs.BlsG1Uncompress.X86OutputReplay

set_option maxRecDepth 30000
set_option maxHeartbeats 7000000

namespace Crypto.BlsG1Uncompress.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event byteView)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded decodeAt fetch_loaded)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (leaWord lea_word_effect execute_append)
open Crypto.BlsG1Neg.X86_64 (copySequence copy_sequence copied_words_memory CodeAuthority observations
  replay_observes observations_append copyEventsSeries copy_sequence_events)
open Crypto.BlsG1Neg (copyRegion)

def negateCopy : List Instr := [leaWord .rcx .rsp 48 5, leaWord .rdx .rsp 144 8] ++ copySequence 6

def negateArgs : List Instr := [leaWord .rdi .rsp 144 8, leaWord .rsi .rsp 48 5]

def negateSite (fast : Bool) : Instr := negateInstruction fast

theorem negate_copy_checked (fast : Bool) :
    checkFragmentIn (profileWrapperBytes fast) 0x222 negateCopy = true := by
  cases fast <;> decide +kernel

theorem negate_args_checked (fast : Bool) :
    checkFragmentIn (profileWrapperBytes fast) 0x283 negateArgs = true := by
  cases fast <;> decide +kernel

theorem negate_site_checked (fast : Bool) :
    decodeAt decodeChunk (profileWrapperBytes fast) 0x290 = some (negateSite fast) := by
  cases fast <;> decide +kernel

theorem negate_prepared (s : Cpu) (live : s.ms = none) :
    BinaryPrepared s (execute negateArgs s) 144 48 13 := by
  simp only [negateArgs, execute, List.foldl_cons, List.foldl_nil]
  rw [lea_word_effect _ _ _ _ _ live, lea_word_effect _ _ _ _ _ (by exact live)]
  constructor <;> simp (config := {decide := true}) [Regs.get_set_ne, Regs.get_set_same, BitVec.add_assoc, live]

theorem negate_call_effect {base : Val} (fast : Bool) (s : Cpu)
    (pc : s.rip = base + 0x290#64) (live : s.ms = none)
    (target : canonical (negateAt fast base) = true) :
    step (negateSite fast) s = { s with
      regs := s.regs.set .rsp (s.regs.get .rsp - 8#64)
      mem := s.mem.writeSize .q (s.regs.get .rsp - 8#64) (base + 0x295#64)
      rip := negateAt fast base } := by
  have resume : s.rip + 5#64 = base + 0x295#64 := by rw [pc, BitVec.add_assoc]; rfl
  let d := if fast then Crypto.BlsG1Uncompress.ADX.x86NegDelta else x86NegDelta
  have dest : s.rip + 5#64 + BitVec.ofInt 64 (d - 0x290 - 5) = negateAt fast base := by
    rw [resume]
    cases fast <;> simp only [d, negateAt, if_false, if_true, Bool.false_eq_true,
      x86NegDelta, Crypto.BlsG1Uncompress.ADX.x86NegDelta, BitVec.add_assoc] <;> bv_omega
  have opcode : negateSite fast = ⟨.call (.rel (BitVec.ofInt 64 (d - 0x290 - 5))), 5⟩ := by
    cases fast <;> rfl
  rw [opcode, step_call_rel _ live (by rw [dest]; exact target), dest, resume]
  rfl

theorem negate_call_replay {base : Val} {rights : Authority} (fast : Bool) (s : Cpu)
    (pc : s.rip = base + 0x290#64) (live : s.ms = none)
    (image : loaded (profileWrapperBytes fast) base s)
    (grants : PermittedAccesses rights s (negateSite fast) (callPush s)) :
    LinkedReplay (profileWrapperFamily fast base) rights s
      [(s.rip, negateSite fast, callPush s)] (step (negateSite fast) s) := by
  have fetched := fetch_loaded image pc (by decide : 0x290 < 2^64) (negate_site_checked fast)
  have form : WrapperForm () (negateSite fast) := by cases fast <;> exact .call _
  have observed : Crypto.BlsFpNeg.X86_64.localAccesses s (negateSite fast) = some (callPush s) := by cases fast <;> rfl
  exact .step (family := profileWrapperFamily fast base) (r := ()) live fetched form observed grants (.nil _)

structure NegateCopied (s t : Cpu) : Prop where
  pc : t.rip = s.rip + 97#64
  memory : byteView t.mem = BlsFp12Conjugate.copyWords (byteView s.mem) (maskedArea s) ((s.regs.get .rsp + 48#64)) 6
  stack : t.regs.get .rsp = s.regs.get .rsp
  output : t.regs.get .rbp = s.regs.get .rbp
  header : t.regs.get .r12 = s.regs.get .r12
  live : t.ms = none

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem copy_negate_input (s : Cpu) (live : s.ms = none)
    (readable : (copyRegion ((s.regs.get .rsp + 48#64)) 6).Valid)
    (writable : (copyRegion (maskedArea s) 6).Valid)
    (separate : (copyRegion ((s.regs.get .rsp + 48#64)) 6).Disjoint (copyRegion (maskedArea s) 6)) :
    NegateCopied s (execute negateCopy s) := by
  let setup := execute [leaWord .rcx .rsp 48 5, leaWord .rdx .rsp 144 8] s
  have args : setup = { s with
      regs := (s.regs.set .rcx ((s.regs.get .rsp + 48#64))).set .rdx (maskedArea s),
      rip := s.rip + 13#64 } := by
    simp only [setup, execute, List.foldl_cons, List.foldl_nil]
    rw [lea_word_effect _ _ _ _ _ live, lea_word_effect _ _ _ _ _ (by exact live)]
    simp (config := {decide := true}) [maskedArea, Regs.get_set_ne, BitVec.add_assoc]
  have facts := copy_sequence 6 setup (by rw [args]; exact live)
  have src : setup.regs.get .rcx = (s.regs.get .rsp + 48#64) := by rw [args]; simp
  have dst : setup.regs.get .rdx = maskedArea s := by rw [args]; simp
  rw [negateCopy, execute_append]
  change NegateCopied s (execute (copySequence 6) setup)
  refine ⟨?_, ?_, ?_, ?_, ?_, facts.live⟩
  · rw [facts.pc, args, BitVec.add_assoc]
    rfl
  · rw [facts.memory, src, dst, show setup.mem = s.mem by rw [args]]
    exact copied_words_memory 6 s.mem _ _ readable writable separate
  · rw [facts.kept .rsp (by decide) (by decide) (by decide), args]
    simp (config := {decide := true}) [Regs.get_set_ne]
  · rw [facts.kept .rbp (by decide) (by decide) (by decide), args]
    simp (config := {decide := true}) [Regs.get_set_ne]
  · rw [facts.kept .r12 (by decide) (by decide) (by decide), args]
    simp (config := {decide := true}) [Regs.get_set_ne]

theorem negate_copy_observations (s : Cpu) (live : s.ms = none) :
    observations negateCopy s =
      [(s.rip, leaWord .rcx .rsp 48 5, []), (s.rip + 5#64, leaWord .rdx .rsp 144 8, [])] ++
        copyEventsSeries (s.rip + 13#64) (s.regs.get .rsp + 48#64) (maskedArea s) 6 := by
  rw [negateCopy, observations_append]
  have setup : execute [leaWord .rcx .rsp 48 5, leaWord .rdx .rsp 144 8] s =
      { s with
        regs := (s.regs.set .rcx (s.regs.get .rsp + 48#64)).set .rdx (maskedArea s),
        rip := s.rip + 13#64 } := by
    simp only [execute, List.foldl_cons, List.foldl_nil]
    rw [lea_word_effect _ _ _ _ _ live, lea_word_effect _ _ _ _ _ (by exact live)]
    simp (config := {decide := true}) [Regs.get_set_ne, BitVec.add_assoc, maskedArea]
  rw [setup, copy_sequence_events _ _ (by exact live)]
  simp (config := {decide := true}) [observations, leaWord, fromReg,
    Crypto.BlsFpNeg.X86_64.localAccesses, Crypto.Poly1305.X86_64.localAccesses,
    Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses,
    Crypto.X86_64.operandAccess, step, Cpu.stopped, live, Cpu.setReg, Cpu.setRip,
    Ea.addr, Ea.offset, Cpu.getReg, Regs.get_set_ne, Regs.get_set_same, BitVec.add_assoc, maskedArea]

theorem profile_negate_copy_paired (fast : Bool) {base : Val} {rightsA rightsB : Authority} (a b : Cpu)
    (pcA : a.rip = base + 0x222#64) (pcB : b.rip = base + 0x222#64)
    (imageA : loaded (profileWrapperBytes fast) base a) (imageB : loaded (profileWrapperBytes fast) base b)
    (entryA : CodeAuthority (profileWrapperBytes fast) base rightsA)
    (entryB : CodeAuthority (profileWrapperBytes fast) base rightsB)
    (liveA : a.ms = none) (liveB : b.ms = none)
    (sameStack : a.regs.get .rsp = b.regs.get .rsp)
    (readableA : (copyRegion (a.regs.get .rsp + 48#64) 6).Valid) (readableB : (copyRegion (b.regs.get .rsp + 48#64) 6).Valid)
    (writableA : (copyRegion (maskedArea a) 6).Valid) (writableB : (copyRegion (maskedArea b) 6).Valid)
    (apartA : (copyRegion (a.regs.get .rsp + 48#64) 6).Disjoint (copyRegion (maskedArea a) 6))
    (apartB : (copyRegion (b.regs.get .rsp + 48#64) 6).Disjoint (copyRegion (maskedArea b) 6))
    (grantsA : DataGrants rightsA negateCopy a) (grantsB : DataGrants rightsB negateCopy b) :
    ∃ events, LinkedReplay (profileWrapperFamily fast base) rightsA a events (execute negateCopy a) ∧
      LinkedReplay (profileWrapperFamily fast base) rightsB b events (execute negateCopy b) ∧
      NegateCopied a (execute negateCopy a) ∧ NegateCopied b (execute negateCopy b) ∧ events.length = negateCopy.length := by
  have factsA := copy_negate_input a liveA readableA writableA apartA
  have factsB := copy_negate_input b liveB readableB writableB apartB
  obtain ⟨eventsA, runA⟩ := wrapper_replay_image (negate_copy_checked fast) pcA imageA entryA grantsA factsA.live
  obtain ⟨eventsB, runB⟩ := wrapper_replay_image (negate_copy_checked fast) pcB imageB entryB grantsB factsB.live
  have matched : eventsA = eventsB := by
    rw [replay_observes runA, replay_observes runB, negate_copy_observations a liveA,
      negate_copy_observations b liveB, pcA, pcB]; simp only [maskedArea, sameStack]
  exact ⟨eventsA, profile_wrapper_linked runA, profile_wrapper_linked (matched.symm ▸ runB), factsA, factsB, by rw [replay_observes runA, wrapper_observations_length]⟩

end Crypto.BlsG1Uncompress.X86_64
