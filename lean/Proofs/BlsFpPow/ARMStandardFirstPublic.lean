import Proofs.BlsFpPow.ARMStandardTopCopyPublic
import Proofs.BlsFpPow.ARMStandardFirstLatchExact

namespace Crypto.BlsFpPow.ARM64.Standard
open Arm64
open Crypto.Poly1305 (Word)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.AES128CTR.ARM64 (PublicRegisters replay_public)
open Crypto.BlsFpNeg.ARM64 (readWords)
open EthLib.Cryptography.Bls (Fp)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem first_latch_paired {base : Word} {s t : State}
    (pcS : s.pc = base + 272#64) (pcT : t.pc = base + 272#64)
    (codeS : (imageAt base .wrapper).CodeLoaded s.mem) (codeT : (imageAt base .wrapper).CodeLoaded t.mem)
    (liveS : (runDecoded firstLatch s).status = .Running) (liveT : (runDecoded firstLatch t).status = .Running)
    (stack : s.sp = t.sp) (index : s.readReg64 .x21 = t.readReg64 .x21) :
    ∃ events, events.length = 2 ∧ LinkedExecution (imageAt base) s events (runDecoded firstLatch s) ∧
      LinkedExecution (imageAt base) t events (runDecoded firstLatch t) := by
  have bytes : Checked 272 firstLatch := by decide +kernel
  obtain ⟨_, replayS, pathS⟩ := wrapper_fragment bytes pcS codeS liveS
  obtain ⟨_, replayT, pathT⟩ := wrapper_fragment bytes pcT codeT liveT
  have known : PublicRegisters [21#5] s t := by
    refine ⟨pcS.trans pcT.symm, stack, ?_⟩
    intro r member
    simp only [List.mem_singleton] at member
    subst r
    exact index
  have trace := (replay_public replayS replayT known (by intro h; contradiction) (by decide +kernel)).1
  exact ⟨_, replayS.event_count, pathS, trace.symm ▸ pathT⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem first_digit_paired {base : Word} {c d : Invocation base} {s t : State} (i : Fin 96) (chosen : Fin 16)
    (workS : WorkingMemory c s) (workT : WorkingMemory d t) (liveS : s.status = .Running) (liveT : t.status = .Running)
    (pcS : s.pc = base + 224#64) (pcT : t.pc = base + 224#64)
    (digitS : s.readReg64 .x22 = BitVec.ofNat 64 chosen.val) (digitT : t.readReg64 .x22 = BitVec.ofNat 64 chosen.val)
    (indexS : s.readReg64 .x21 = BitVec.ofNat 64 i.val) (indexT : t.readReg64 .x21 = BitVec.ofNat 64 i.val)
    (dstS : s.readReg64 .x19 = (outputArea c.cpu).base) (dstT : t.readReg64 .x19 = (outputArea d.cpu).base)
    (addrS : s.readReg64 .x20 = (exponentArea c.cpu).base) (addrT : t.readReg64 .x20 = (exponentArea d.cpu).base)
    (a b : Fp)
    (tableS : ∀ j : Fin 16, (readWords s.mem (slot c.cpu (tableSlot j)).base).value = powerValue a j.val)
    (tableT : ∀ j : Fin 16, (readWords t.mem (slot d.cpu (tableSlot j)).base).value = powerValue b j.val)
    (codeS : (imageAt base .wrapper).CodeLoaded s.mem) (codeT : (imageAt base .wrapper).CodeLoaded t.mem)
    (mulS : (imageAt base .product).CodeLoaded s.mem) (mulT : (imageAt base .product).CodeLoaded t.mem)
    (stack : c.cpu.sp = d.cpu.sp) :
    ∃ outS outT events, events.length = 14 ∧ LinkedExecution (imageAt base) s events outS ∧
      LinkedExecution (imageAt base) t events outT ∧ RoundEntry c outS a i.val chosen.val ∧
      RoundEntry d outT b i.val chosen.val := by
  obtain ⟨early, count, one, two⟩ := top_copy_paired chosen digitS digitT workS workT liveS liveT pcS pcT codeS codeT stack
  obtain ⟨_, _, copiedS, otherS, retS, _, activeS, workingS, wcodeS, _, r19s, r20s, r21s, _, _⟩ :=
    top_copy_exact c chosen digitS workS liveS pcS codeS mulS
  obtain ⟨_, _, copiedT, otherT, retT, _, activeT, workingT, wcodeT, _, r19t, r20t, r21t, _, _⟩ :=
    top_copy_exact d chosen digitT workT liveT pcT codeT mulT
  have atS : (topResult s).pc = base + 272#64 := by rw [retS, pcS]; bv_omega
  have atT : (topResult t).pc = base + 272#64 := by rw [retT, pcT]; bv_omega
  have valueS : (readWords (topResult s).mem (slot c.cpu 0).base).value = powerValue a chosen.val := by rw [copiedS]; exact tableS chosen
  have valueT : (readWords (topResult t).mem (slot d.cpu 0).base).value = powerValue b chosen.val := by rw [copiedT]; exact tableT chosen
  have keptS : ∀ j : Fin 16, 0 < j.val → (readWords (topResult s).mem (slot c.cpu (tableSlot j)).base).value = powerValue a j.val := by
    intro j pos
    rw [otherS (tableSlot j) (slot_separated c (by change 0 < j.val + 1; omega))]
    exact tableS j
  have keptT : ∀ j : Fin 16, 0 < j.val → (readWords (topResult t).mem (slot d.cpu (tableSlot j)).base).value = powerValue b j.val := by
    intro j pos
    rw [otherT (tableSlot j) (slot_separated d (by change 0 < j.val + 1; omega))]
    exact tableT j
  have ixS := r21s.trans indexS
  have ixT := r21t.trans indexT
  obtain ⟨_, _, entryS⟩ := first_latched_exact c a chosen.val i workingS activeS atS ixS (r19s.trans dstS) (r20s.trans addrS) valueS keptS wcodeS
  obtain ⟨_, _, entryT⟩ := first_latched_exact d b chosen.val i workingT activeT atT ixT (r19t.trans dstT) (r20t.trans addrT) valueT keptT wcodeT
  have sp := workingS.stack.trans ((congrArg (· - 912#64) stack).trans workingT.stack.symm)
  obtain ⟨late, lateCount, three, four⟩ := first_latch_paired atS atT wcodeS wcodeT entryS.live entryT.live sp (ixS.trans ixT.symm)
  refine ⟨_, _, early ++ late, ?_, one.append three, two.append four, entryS, entryT⟩
  rw [List.length_append, count, lateCount]

end Crypto.BlsFpPow.ARM64.Standard
