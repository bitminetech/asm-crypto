import Proofs.SHA512Update.ARM64PublicTiming
import Proofs.SHA512Final.ARM64Equal

namespace Crypto.Ed25519.Hash.ARM64

open Arm64
open Crypto.ARM64.Imported (runDecoded CPUProjection)
open Crypto.AES128CTR.ARM64 (decoded_register_frame preservesRegisters)
open Crypto.SHA512Block.ARM64
open Crypto.SHA512Blocks.ARM64 (returned computed prepared nativeGate nativeReturn)
open Crypto.SHA512Blocks.ARM64.Caller
open Crypto.Reference.SHA512Block (Word)

theorem projected_x18 {a b : State} (h : CPUProjection a = CPUProjection b) :
    a.readReg64 .x18 = b.readReg64 .x18 := by
  have kept := congrArg (fun s : State => s.readReg64 .x18) h
  exact kept

private def platformReg (r : Nat) : Bool := r == 18

theorem decoded_x18 (code : List Instr) (s : State)
    (safe : code.all (preservesRegisters platformReg) = true) :
    (runDecoded code s).readReg64 .x18 = s.readReg64 .x18 :=
  (decoded_register_frame _ _ _ safe).regs 18#5 rfl

theorem branch_x18 (s : State) (d : Word) :
    (runDecoded [.bl d] s).readReg64 .x18 = s.readReg64 .x18 := rfl

macro "x18_step" : tactic =>
  `(tactic| first
    | refine (decoded_x18 _ _ (by decide +kernel)).trans ?_
    | refine (branch_x18 _ _).trans ?_)

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

private theorem return_x18 (s : State) (n : Nat) :
    (returned s n).readReg64 .x18 = s.readReg64 .x18 := by
  unfold returned computed prepared
  x18_step
  refine ((Crypto.SHA512OneShot.ARM64.runBlocks_keepsRegisters _ n).regs 18#5 (by decide)).trans ?_
  exact decoded_x18 _ _ (by decide +kernel)

private theorem tailCopy_x18 (s : State) (n : Nat) :
    (Crypto.SHA512OneShot.ARM64.copyPrefix s n).readReg64 .x18 = s.readReg64 .x18 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Crypto.SHA512OneShot.ARM64.copyPrefix]
    x18_step
    x18_step
    exact ih

private theorem copyBuffer_x18 (s : State) (n : Nat) :
    (Crypto.SHA512OneShot.ARM64.copyBuffer s n).readReg64 .x18 = s.readReg64 .x18 := by
  unfold Crypto.SHA512OneShot.ARM64.copyBuffer
  x18_step
  exact tailCopy_x18 _ _

private theorem updateReturn_x18 (s : State) (n : Nat) :
    (updateReturned s n).readReg64 .x18 = s.readReg64 .x18 := by
  unfold updateReturned updateReady updateCopied
  x18_step
  x18_step
  refine (copyBuffer_x18 _ _).trans ?_
  exact decoded_x18 _ _ (by decide +kernel)

namespace Update

open Crypto.SHA512Update.ARM64

private theorem described_x18 (s : State) : (described s).readReg64 .x18 = s.readReg64 .x18 := by
  unfold described opened front updatePushed
  x18_step
  exact decoded_x18 _ _ (by decide +kernel)

private theorem tailOnly_x18 (s : State) : (tailOnly s).readReg64 .x18 = s.readReg64 .x18 := by
  unfold tailOnly
  x18_step
  exact described_x18 s

private theorem refill_x18 (s : State) (n : Nat) :
    (refillRouted (described s) n).readReg64 .x18 = s.readReg64 .x18 := by
  unfold refillRouted refillCopied refillStarted
  x18_step
  refine (copyBuffer_x18 _ _).trans ?_
  x18_step
  exact described_x18 s

private theorem short_x18 (s : State) : (shortOutput s).readReg64 .x18 = s.readReg64 .x18 := by
  unfold shortOutput
  dsimp only
  split
  · exact (updateReturn_x18 _ _).trans (tailOnly_x18 s)
  · unfold finish
    x18_step
    x18_step
    exact refill_x18 _ _

private theorem fresh_x18 (s : State) (n : Nat) :
    (freshOutput s n).readReg64 .x18 = s.readReg64 .x18 := by
  unfold freshOutput
  split
  · exact short_x18 s
  · refine (updateReturn_x18 _ _).trans ((return_x18 _ _).trans ?_)
    unfold fullEntry fullSite
    x18_step
    x18_step
    exact tailOnly_x18 s


private theorem bufferEntry_x18 (site : BufferSite) (s : State) :
    (site.enter s).readReg64 .x18 = s.readReg64 .x18 := by
  cases site <;> unfold BufferSite.enter <;> x18_step <;> exact decoded_x18 _ _ (by decide +kernel)

private theorem alignedState_x18 (s : State) (n : Nat) :
    (refillAlignedState s n).readReg64 .x18 = s.readReg64 .x18 :=
  (return_x18 _ 1).trans ((bufferEntry_x18 _ _).trans (refill_x18 s n))

private theorem directCall_x18 (s : State) (n : Nat) :
    (refillDirectCall s n).readReg64 .x18 = s.readReg64 .x18 := by
  unfold refillDirectCall refillDirectGate
  x18_step
  x18_step
  exact alignedState_x18 _ _

private theorem aligned_x18 (s : State) (n : Nat) :
    (alignedOutput s n).readReg64 .x18 = s.readReg64 .x18 := by
  unfold alignedOutput
  dsimp only
  split
  · exact (updateReturn_x18 _ _).trans (directCall_x18 _ _)
  · refine (updateReturn_x18 _ _).trans ((return_x18 _ _).trans ?_)
    unfold fullEntry fullSite
    x18_step
    x18_step
    exact directCall_x18 _ _

private theorem unalignedPrefix_x18 (s : State) (n : Nat) :
    (unalignedPrefix s n).readReg64 .x18 = s.readReg64 .x18 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [unalignedPrefix]
    x18_step
    exact ih

private theorem unalignedRounds_x18 (s : State) (n : Nat) :
    (unalignedRounds s n).readReg64 .x18 = s.readReg64 .x18 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [unalignedRounds]
    unfold unalignedNext
    x18_step
    refine (return_x18 _ 1).trans ((bufferEntry_x18 _ _).trans ?_)
    unfold callStart copyStart
    x18_step
    refine (unalignedPrefix_x18 _ 128).trans ?_
    x18_step
    x18_step
    exact ih

private theorem slow_x18 (s : State) (n : Nat) :
    (slowTail s n).readReg64 .x18 = s.readReg64 .x18 := by
  unfold slowTail slowRounds refillSlowStart
  x18_step
  refine (unalignedRounds_x18 _ _).trans ?_
  x18_step
  exact alignedState_x18 _ _

end Update

open Crypto.SHA512Update.ARM64

def updateOutput (s : State) (size : Nat) : State :=
  if fill s = 0#64 then freshOutput s size
  else if (fill s).toNat + (messageCount s).toNat < 128 then shortOutput s
  else if (refillAlignedState s (refillCount s)).readReg64 .x20 &&& 7#64 = 0#64 then alignedOutput s size
  else updateReturned (slowTail s ((size - refillCount s) / 128)) ((size - refillCount s) % 128)

theorem updateOutput_x18 (s : State) (n : Nat) :
    (updateOutput s n).readReg64 .x18 = s.readReg64 .x18 := by
  unfold updateOutput
  split
  · exact Update.fresh_x18 _ _
  · split
    · exact Update.short_x18 _
    · split
      · exact Update.aligned_x18 _ _
      · exact (updateReturn_x18 _ _).trans (Update.slow_x18 _ _)

namespace Final

open Crypto.SHA512OneShot.ARM64 (padBlock mark clearPrefix)

private theorem zeroPrefix_x18 (s : State) (n : Nat) :
    (seedZeroPrefix s n).readReg64 .x18 = s.readReg64 .x18 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [seedZeroPrefix]
    x18_step
    x18_step
    exact ih

private theorem padding_x18 (s : State) (n : Word) :
    (paddingBranch s n).readReg64 .x18 = s.readReg64 .x18 := by
  unfold paddingBranch padBlock mark finalStarted finalSaved
  x18_step
  x18_step
  refine (zeroPrefix_x18 _ _).trans ?_
  x18_step
  x18_step
  exact decoded_x18 _ _ (by decide +kernel)

private theorem clear_x18 (s : State) (n : Nat) :
    (clearPrefix s n).readReg64 .x18 = s.readReg64 .x18 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [clearPrefix]
    x18_step
    exact ih

private theorem beforeLength_x18 (s : State) (n : Word) :
    (beforeLength s n).readReg64 .x18 = s.readReg64 .x18 := by
  unfold beforeLength
  split
  · exact padding_x18 _ _
  · unfold clearExtraBuffer extraReturned extraEntry extraCall
    refine (clear_x18 _ _).trans ?_
    x18_step
    refine (return_x18 _ 1).trans ?_
    x18_step
    x18_step
    exact padding_x18 _ _

private theorem emit_x18 (s : State) (n : Nat) :
    (emitDigest s n).readReg64 .x18 = s.readReg64 .x18 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [emitDigest]
    x18_step
    exact ih

theorem done_x18 (s : State) (n : Word) :
    (finalDone s n).readReg64 .x18 = s.readReg64 .x18 := by
  unfold finalDone finalReturned finalReturning finalOutput digestStart shortReturned shortEntry shortCall
    paddedFinal seedLengthRun
  x18_step
  x18_step
  refine (emit_x18 _ _).trans ?_
  x18_step
  refine (return_x18 _ 1).trans ?_
  x18_step
  x18_step
  x18_step
  exact beforeLength_x18 _ _

end Final

end Crypto.Ed25519.Hash.ARM64

