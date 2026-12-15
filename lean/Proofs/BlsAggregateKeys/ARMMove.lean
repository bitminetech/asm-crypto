import Proofs.BlsAggregateKeys.ARMAddPair

namespace Crypto.BlsAggregateKeys.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded caller_region_read caller_region_write)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.BlsG1Double (pointRegion pointValue coordinates)
open Crypto.BlsFp12Conjugate (copiedRegion copyWords copied_outside)
open Crypto.BlsG1AddAffine (copied_point)
open Crypto.BlsFp2Inverse.ARM64 (keeps_read keeps_write)
open EthLib.Cryptography.Bls (Fp G1)

set_option maxRecDepth 18000
set_option maxHeartbeats 4000000

structure Moved (s : State) (i : Nat) (p : G1 Fp) (t : State) : Prop where
  active : Active s t
  pc : t.pc = s.pc + 200#64
  regs : Registers s i t
  value : pointValue t.mem (layoutAt s).low = coordinates p

structure Copying (s : State) : Prop where
  proved : ∀ i ≤ 9, Copied s (copied s i) i
  read : ∀ i : Fin 18, s.mem.canRead (pairSource s + BitVec.ofNat 64 (8 * i.val)) 8 = true
  write : ∀ i : Fin 18, s.mem.canWrite (pairTarget s + BitVec.ofNat 64 (8 * i.val)) 8 = true

def moving (s : State) := runDecoded copyStart s
def moved (s : State) := copied (moving s) 9
def moveTrace (s : State) := decodedEvents copyStart s ++ transferTrace (moving s) 9

variable {s t : State} {i : Nat} {p : G1 Fp}

theorem Added.move (h : Added s i p t) (v : Placed s) (r : AdditionImage (addBase s.pc) s)
    (code : (wrapper s.pc).CodeLoaded s.mem) :
    LinkedExecution (imageAt s.pc) t (moveTrace t) (moved t) ∧
    Moved s i p (moved t) ∧ Copying (moving t) := by
  obtain ⟨_,before⟩ := h.active.path
  obtain ⟨src,dst,num,site,sp,mem,live,out,key,cnt⟩ := vector_start t
  have start := segment copy_sites.1 h.pc (before.keeps_code code) (live.trans h.active.live)
  have path := before.append start
  have target : pairTarget (moving t) = (layoutAt s).low := dst.trans h.active.stack
  have source : pairSource (moving t) = (layoutAt s).low + 288#64 :=
    src.trans (congrArg (· + 288#64) h.active.stack)
  have resultV : (pointRegion ((layoutAt s).low+288#64)).Valid := by
    have val : ((layoutAt s).result 288).Valid :=
      v.good.extent _ _ (by change 2640+288+144 ≤ 3168;decide)
    rw [Stack.result_eq] at val;exact val
  have sep := v.good.result_separate 288 (by decide) (by change 288+144+96 ≤ 528;decide)
  have apart := sep.1
  rw [Stack.accumulator_eq,Stack.result_eq] at apart
  have read : ∀ j : Fin 18, (moving t).mem.canRead (pairSource (moving t) + BitVec.ofNat 64 (8 * j.val)) 8 = true := by
    rw [source]
    intro j
    apply keeps_read path
    apply caller_region_read _ _ resultV
    · intro x hit
      apply r.readStack x
      apply v.good.inside _ _ v.good.workspace_fits
      apply sep.2.2
      rw [Stack.result_eq];exact hit
    · change 8 * j.val + 8 ≤ 144;omega
  have write : ∀ j : Fin 18, (moving t).mem.canWrite (pairTarget (moving t) + BitVec.ofNat 64 (8 * j.val)) 8 = true := by
    rw [target]
    intro j
    apply keeps_write path
    apply caller_region_write _ _ v.acc.1
    · exact fun x hit => r.writeStack x (v.good.inside _ _ v.good.workspace_fits _ (v.good.acc_inside _ hit))
    · change 8 * j.val + 8 ≤ 144;omega
  have proof := copy_prefix (moving t) num (by rw [target];exact v.acc.1)
    (by rw [source];exact resultV) (.inr (by rw [target,source];exact apart)) read write
  have atLoop : (moving t).pc = s.pc + 184#64 := by rw [moving,site,h.pc,BitVec.add_assoc];rfl
  have run := transfer_path s.pc (moving t) (path.keeps_code code) atLoop
    (live.trans h.active.live) proof 9 le_rfl
  have final := proof 9 le_rfl
  have written : (moved t).mem = copyWords t.mem (layoutAt s).low ((layoutAt s).low+288#64) 18 := by
    rw [moved,final.memory,target,source,moving,mem]
  refine ⟨start.append run,⟨⟨⟨_,path.append run⟩,final.stack.trans (sp.trans h.active.stack),
    final.live.trans (live.trans h.active.live),h.active.memory.trans ?_⟩,?_,
    ⟨final.output.trans (out.trans h.regs.output),final.key.trans (key.trans h.regs.key),
     final.count.trans (cnt.trans h.regs.count)⟩,?_⟩,⟨proof,read,write⟩⟩
  · rw [written]
    exact Preserves.accumulator v.good (copied_outside _ _ _ 18 v.acc.1)
  · rw [moved,final.pc,if_pos rfl,atLoop,BitVec.add_assoc];rfl
  · rw [written,copied_point];exact h.value

end Crypto.BlsAggregateKeys.ARM64
