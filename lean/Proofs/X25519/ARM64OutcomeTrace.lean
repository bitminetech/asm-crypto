import Proofs.X25519.ARM64Outcome
import Proofs.X25519.Specification

namespace Crypto.X25519.Ladder.ARM64

open Crypto.ARM64.Imported
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (Replay fragment_replay)
open Crypto.AES128CTR.ARM64 (PublicRegisters replay_public needsFlags checkPublicFragment)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Ed25519.Freeze.ARM64 (outputWords)

def outputCode (zero : Bool) :=
  computeProbe ++ [skipOutput] ++ if zero then [] else commitOutput

def outputEvents (s : Arm64.State) : List InstructionObservation :=
  let tested := runDecoded computeProbe s
  let next := execute skipOutput tested
  decodedEvents computeProbe s ++ [instructionObservation skipOutput tested] ++
    (if tested.readReg64 .x13 = 0#64 then [] else decodedEvents commitOutput next)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in

private theorem branch_step {base : BitVec 64} {s : Arm64.State}
    (pc : s.pc = base + 676#64) (loaded : (image base).CodeLoaded s.mem) (live : s.status = .Running) :
    Replay (image base) s [skipOutput] [instructionObservation skipOutput s] (execute skipOutput s) := by
  have relative : (s.pc - base).toNat = 676 := by rw [pc, address_delta]; rfl
  have declared : (image base).fetch s.pc = some skipOutput := by
    change ((image base).readWordOff (s.pc - base).toNat).bind Arm64.decode = _
    rw [relative]
    exact outcome_bytes.2.1
  have after : (execute skipOutput s).status = .Running := by
    rw [skipOutput_effect]
    split <;> exact live
  exact .step live declared (loaded_fetch_of_fetch loaded declared) (.nil _ after)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in

theorem output_replay {base : BitVec 64} (s : Arm64.State)
    (pc : s.pc = base + 660#64) (loaded : (image base).CodeLoaded s.mem) (live : s.status = .Running)
    (writes : ∀ i : Fin 4, s.mem.canWrite
      (s.readReg64 .x20 + BitVec.ofNat 64 (i.val * 8)) 8 = true) :
    Replay (image base) s (outputCode (decide (zeroProbe (outputWords s) = 0#64)))
      (outputEvents s) (finishOutput s) := by
  let tested := runDecoded computeProbe s
  let next := execute skipOutput tested
  obtain ⟨probe, _, resultAddress, _, _, memory, status, location⟩ := computeProbe_effect s
  have beginPC : s.pc = base + BitVec.ofNat 64 660 := pc
  have live' := status.trans live
  obtain ⟨prefixEvents, prefixPath⟩ := fragment_replay outcome_bytes.1 beginPC loaded live'
  have testedPC : tested.pc = base + 676#64 := by
    show (runDecoded computeProbe s).pc = _
    rw [location, pc, BitVec.add_assoc]
    rfl
  have testedLoaded : (image base).CodeLoaded tested.mem := memory.symm ▸ loaded
  have branch := branch_step testedPC testedLoaded live'
  have combined := prefixPath.append branch
  have prefixExact := prefixPath.decoded_events
  have probeTest : tested.readReg64 .x13 = zeroProbe (outputWords s) := probe
  have stepOut : finishOutput s = if tested.readReg64 .x13 = 0#64 then next
      else runDecoded commitOutput next := rfl
  have observe : outputEvents s = decodedEvents computeProbe s ++
      [instructionObservation skipOutput tested] ++
      (if tested.readReg64 .x13 = 0#64 then [] else decodedEvents commitOutput next) := rfl
  rw [stepOut, observe, ← prefixExact]
  unfold outputCode
  by_cases zero : tested.readReg64 .x13 = 0#64
  · have h : zeroProbe (outputWords s) = 0#64 := probeTest.symm.trans zero
    simp only [h, decide_true, if_true, if_pos zero, List.append_nil]
    exact combined
  · have h : zeroProbe (outputWords s) ≠ 0#64 := fun h => zero (probeTest.trans h)
    have advance : next = tested.advancePC := by
      unfold next
      rw [skipOutput_effect, if_neg zero]
    have nextPC : next.pc = base + BitVec.ofNat 64 680 := by
      rw [advance, pc_advance, testedPC, BitVec.add_assoc]
      rfl
    have currentMemory : next.mem = s.mem := by rw [advance, mem_advance]; exact memory
    have nextLoaded : (image base).CodeLoaded next.mem := currentMemory.symm ▸ loaded
    have destination : next.readReg64 .x20 = s.readReg64 .x20 := by
      rw [advance, reg_advance]
      exact resultAddress
    have writable (i : Fin 4) : next.mem.canWrite (next.readReg64 .x20 + BitVec.ofNat 64 (i.val * 8)) 8 = true := by
      rw [currentMemory, destination]
      exact writes i
    have nextLive : next.status = .Running := branch.done_running
    have successLive := (commitOutput_effect next writable).2.2.2.1.trans nextLive
    obtain ⟨events, suffix⟩ := fragment_replay outcome_bytes.2.2.1 nextPC nextLoaded successLive
    have eventsExact := suffix.decoded_events
    simp only [h, decide_false, Bool.false_eq_true, if_false, if_neg zero, ← eventsExact]
    exact combined.append suffix

attribute [local irreducible] runDecoded

private theorem commit_public_check : checkPublicFragment [20#5] commitOutput = true := by
  decide +kernel

private theorem commit_no_flags : needsFlags commitOutput = false := by
  decide +kernel

private theorem public_output {s t : Arm64.State}
    (pc : s.pc = t.pc) (sp : s.sp = t.sp)
    (destination : s.readReg64 .x20 = t.readReg64 .x20) : PublicRegisters [20#5] s t :=
  ⟨pc, sp, fun _ h => by simp only [List.mem_singleton] at h; subst_vars; exact destination⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem outcome_events_agree {base : BitVec 64} {s t : Arm64.State}
    (pcS : s.pc = base + 660#64) (pcT : t.pc = base + 660#64)
    (stack : s.sp = t.sp) (output : s.readReg64 .x20 = t.readReg64 .x20)
    (loadedS : (image base).CodeLoaded s.mem) (loadedT : (image base).CodeLoaded t.mem)
    (liveS : s.status = .Running) (liveT : t.status = .Running)
    (writesS : ∀ i : Fin 4, s.mem.canWrite
      (s.readReg64 .x20 + BitVec.ofNat 64 (i.val * 8)) 8 = true)
    (writesT : ∀ i : Fin 4, t.mem.canWrite
      (t.readReg64 .x20 + BitVec.ofNat 64 (i.val * 8)) 8 = true)
    (disclosed : zeroProbe (outputWords s) = 0#64 ↔ zeroProbe (outputWords t) = 0#64) :
    outputEvents s = outputEvents t := by
  let a := runDecoded computeProbe s
  let b := runDecoded computeProbe t
  obtain ⟨za, _, da, _, spa, ma, la, pa⟩ := computeProbe_effect s
  obtain ⟨zb, _, db, _, spb, mb, lb, pb⟩ := computeProbe_effect t
  have inputS : s.pc = base + BitVec.ofNat 64 660 := pcS
  have inputT : t.pc = base + BitVec.ofNat 64 660 := pcT
  obtain ⟨left, leftReplay⟩ := fragment_replay outcome_bytes.1 inputS loadedS (la.trans liveS)
  obtain ⟨right, rightReplay⟩ := fragment_replay outcome_bytes.1 inputT loadedT (lb.trans liveT)
  obtain ⟨prefixEq, continued⟩ := replay_public leftReplay rightReplay
    (public_output (pcS.trans pcT.symm) stack output)
    (by intro impossible; contradiction) (by decide +kernel)
  have first : decodedEvents computeProbe s = decodedEvents computeProbe t :=
    leftReplay.decoded_events.symm.trans (prefixEq.trans rightReplay.decoded_events)
  have probeA : a.readReg64 .x13 = zeroProbe (outputWords s) := za
  have probeB : b.readReg64 .x13 = zeroProbe (outputWords t) := zb
  have same : a.readReg64 .x13 = 0#64 ↔ b.readReg64 .x13 = 0#64 := by rw [probeA, probeB, disclosed]
  have pcAB : a.pc = b.pc := continued.pc
  have spAB : a.sp = b.sp := continued.stack
  have branchEvents (h : a.readReg64 .x13 = 0#64 ↔ b.readReg64 .x13 = 0#64) :
      instructionObservation skipOutput a = instructionObservation skipOutput b := by
    unfold instructionObservation
    change (⟨a.pc, (execute skipOutput a).pc, a.sp, (execute skipOutput a).sp, []⟩ : InstructionObservation) =
      ⟨b.pc, (execute skipOutput b).pc, b.sp, (execute skipOutput b).sp, []⟩
    rw [skipOutput_effect a, skipOutput_effect b]
    by_cases zero : a.readReg64 .x13 = 0#64
    · rw [if_pos zero, if_pos (h.mp zero), pc_set_pc, pc_set_pc, sp_set_pc, sp_set_pc, pcAB, spAB]
    · have other : b.readReg64 .x13 ≠ 0#64 := fun test => zero (h.mpr test)
      rw [if_neg zero, if_neg other, pc_advance, pc_advance, sp_advance, sp_advance, pcAB, spAB]
  unfold outputEvents
  change (decodedEvents computeProbe s ++ [instructionObservation skipOutput a]) ++
      (if a.readReg64 .x13 = 0#64 then [] else decodedEvents commitOutput (execute skipOutput a)) =
    (decodedEvents computeProbe t ++ [instructionObservation skipOutput b]) ++
      (if b.readReg64 .x13 = 0#64 then [] else decodedEvents commitOutput (execute skipOutput b))
  rw [first, branchEvents same]
  by_cases zero : a.readReg64 .x13 = 0#64
  · rw [if_pos zero, if_pos (same.mp zero)]
  · have other : b.readReg64 .x13 ≠ 0#64 := fun h => zero (same.mpr h)
    rw [if_neg zero, if_neg other, skipOutput_effect, skipOutput_effect, if_neg zero, if_neg other]
    have placeA : a.advancePC.pc = base + BitVec.ofNat 64 680 := by
      rw [pc_advance, show a.pc = s.pc + 16 from pa, pcS, BitVec.add_assoc, BitVec.add_assoc]
      rfl
    have placeB : b.advancePC.pc = base + BitVec.ofNat 64 680 := by
      rw [pc_advance, show b.pc = t.pc + 16 from pb, pcT, BitVec.add_assoc, BitVec.add_assoc]
      rfl
    have liveMemA : a.advancePC.mem = s.mem := ma
    have liveMemB : b.advancePC.mem = t.mem := mb
    have addrA : a.advancePC.readReg64 .x20 = s.readReg64 .x20 := da
    have addrB : b.advancePC.readReg64 .x20 = t.readReg64 .x20 := db
    have allowA (i : Fin 4) : a.advancePC.mem.canWrite (a.advancePC.readReg64 .x20 + BitVec.ofNat 64 (i.val * 8)) 8 = true := by
      rw [liveMemA, addrA]
      exact writesS i
    have allowB (i : Fin 4) : b.advancePC.mem.canWrite (b.advancePC.readReg64 .x20 + BitVec.ofNat 64 (i.val * 8)) 8 = true := by
      rw [liveMemB, addrB]
      exact writesT i
    have doneA := (commitOutput_effect _ allowA).2.2.2.1.trans (la.trans liveS)
    have doneB := (commitOutput_effect _ allowB).2.2.2.1.trans (lb.trans liveT)
    obtain ⟨_, successS⟩ := fragment_replay outcome_bytes.2.2.1 placeA (liveMemA.symm ▸ loadedS) doneA
    obtain ⟨_, successT⟩ := fragment_replay outcome_bytes.2.2.1 placeB (liveMemB.symm ▸ loadedT) doneB
    have samePublic : PublicRegisters [20#5] a.advancePC b.advancePC :=
      public_output (placeA.trans placeB.symm) spAB (addrA.trans (output.trans addrB.symm))
    have absentFlags : needsFlags commitOutput = true → a.advancePC.pstate = b.advancePC.pstate := by
      rw [commit_no_flags]
      intro impossible
      contradiction
    have sameSuffix := (replay_public successS successT samePublic absentFlags commit_public_check).1
    rw [← successS.decoded_events, ← successT.decoded_events, sameSuffix]

end Crypto.X25519.Ladder.ARM64
