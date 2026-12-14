import Proofs.KzgChallenge.X86AcceleratedEntry

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1800000

namespace Crypto.Kzg.Challenge.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta paddingBlockCount)
open Crypto.HMACSHA256 (EncodedByteList)
open Crypto.X86_64 (Event NativeSerial SameContext byteView platformState)
open Crypto.X86_64.SHA (stablePlatform nativeCallCode paddingCode preparedCallCode)
open Crypto.Kzg.FrFromDigest (digestAt)

def recordSHA (e : Crypto.X86_64.SHA.Event) : Event :=
  (e.observation.pc, e.instruction, e.observation.accesses)

section InstructionCount
open Crypto.X86_64.SHA

def loopSteps (n : Nat) : Nat :=
  (blockTest.length + compressionInstructions.length + advanceLoop.length) * n + blockTest.length

private theorem loop_length (n : Nat) : (blockLoopCode n).length = loopSteps n := by
  induction n with
  | zero => simp only [blockLoopCode, loopSteps, Nat.mul_zero, Nat.zero_add]
  | succ n ih =>
    simp only [blockLoopCode, List.length_append, ih, loopSteps, Nat.mul_succ]
    rw [Nat.add_comm _ (_ * n + _), Nat.add_right_comm]

def hardwareSteps : Nat :=
  (paddingCode (ByteArray.mk (Array.replicate 131152 0))).length + readInitialState.length +
    (loopSteps (131152 / 64) + paddingTest.length + paddingSwitch.length +
      loopSteps (if 131152 % 64 < 56 then 1 else 2) + paddingTest.length +
      digestInterleave.length + digestReturn.length)

private theorem hardware_length (input : ByteArray) (size : input.size = 131152) :
    (nativeCallCode input).length = hardwareSteps := by
  have bytes : (ByteArray.mk (Array.replicate 131152 0)).size = 131152 := Array.size_replicate
  simp only [hardwareSteps, nativeCallCode, preparedCallCode, preparedLoopsCode, List.length_append,
    loop_length, paddingCode, paddingBlockCount, size, bytes]

end InstructionCount

def hashSteps (i : Image) : Nat :=
  if i.accelerated then hardwareSteps else Crypto.X86_64.callSteps 131152

theorem stable_of_platform {a b : Cpu} (h : platformState a = platformState b) :
    stablePlatform a = stablePlatform b :=
  congrArg (fun p => (p.1, p.2.1, p.2.2.2)) h

variable {i : Image} {base : Val} {c d : Invocation i base} {a b x y : Cpu} {l r : List Event}

inductive HashRun (c : Invocation i base) (a b : Cpu) : List Event → Prop where
  | scalar {trace : List Event} (slow : i.accelerated = false)
      (ran : NativeSerial (callTarget i base true) a b (message c.blob c.commitment) 131200 c.authority trace) :
      HashRun c a b trace
  | sha {trace : List Crypto.X86_64.SHA.Event} (fast : i.accelerated = true)
      (ran : Accelerated.Hash (callTarget i base true) a b c.blob c.commitment c.authority trace)
      (holds : ∀ p, Crypto.X86_64.SHA.protectedBytes (callTarget i base true) a 131200 p →
        (scope i base c.cpu).protected p)
      (stores : ∀ p, (Crypto.X86_64.SHA.borrowScope (callTarget i base true) a 131200).exclusive p →
        (scope i base c.cpu).exclusive p) :
      HashRun c a b (trace.map recordSHA)

theorem HashRun.public (u : HashRun c a b l) (v : HashRun d x y r)
    (same : SameContext a x (message c.blob c.commitment) (message d.blob d.commitment)) : l = r := by
  cases u with
  | scalar slow first =>
    cases v with
    | scalar _ second => exact hash_public first second same
    | sha fast => simp [slow] at fast
  | sha fast first =>
    cases v with
    | scalar slow => simp [fast] at slow
    | sha _ second =>
      exact congrArg (List.map recordSHA) (Accelerated.same_trace first second same.stack same.input same.output same.link)

theorem HashRun.steps (u : HashRun c a b l) : l.length = hashSteps i := by
  cases u with
  | scalar slow ran => rw [ran.steps, message_size, hashSteps, slow, if_neg (by decide)]
  | sha fast ran =>
    have count := congrArg List.length ran.tape
    rw [List.length_map] at count
    rw [List.length_map, count, hashSteps, fast, if_pos rfl]
    exact hardware_length _ (message_size _ _)

theorem HashRun.platform (u : HashRun c a b l) : stablePlatform b = stablePlatform a := by
  cases u with
  | scalar _ ran => exact stable_of_platform ran.platform
  | sha _ ran => exact ran.platform

structure HashReturn (a b : Cpu) : Prop where
  pc : b.rip = a.mem.readSize .q (a.regs.get .rsp)
  stack : b.regs.get .rsp = a.regs.get .rsp + 8
  dest : b.regs.get .rbx = a.regs.get .rbx
  work : b.regs.get .r13 = a.regs.get .r13
  live : b.ms = none
  frame : ∀ p, ¬(Crypto.X86_64.outputRegion a).Contains p → ¬(Crypto.X86_64.stackRegion a).Contains p →
    b.mem.read p = a.mem.read p

theorem HashRun.result (u : HashRun c a b l) (abi : HashABI c.cpu a) : HashReturn a b := by
  cases u with
  | scalar _ ran =>
    exact ⟨ran.result.pc, ran.result.stack, ran.result.saved 0, ran.result.saved 3, ran.result.live, ran.result.frame⟩
  | sha _ ran =>
    refine ⟨ran.result.pc, ran.result.stack, ran.result.saved _ (.inl rfl),
      ran.result.saved _ (.inr (.inr (.inr (.inl rfl)))), ?_, ?_⟩
    · have alive := ran.result.live
      cases h : b.ms with
      | none => rfl
      | some => simp [Cpu.stopped, h] at alive
    · intro p data stack
      apply ran.result.frame
      · have outside : ¬(Crypto.X86_64.SHA.callMemory (callTarget i base true) a 131200).frame.Contains p := by
          intro hit
          apply stack
          have available := ran.entry.stackAvailable
          change (a.regs.get .rsp - 136#64).toNat ≤ p.toNat ∧ p.toNat < (a.regs.get .rsp - 136#64).toNat + 136 at hit
          change (a.regs.get .rsp - 504#64).toNat ≤ p.toNat ∧ p.toNat < (a.regs.get .rsp - 504#64).toNat + 512
          have bound := c.availableStack
          have avail : 504 ≤ (a.regs.get .rsp).toNat := by
            have endStack := Crypto.HMACSHA256.frame_base_end (c.cpu.regs.get .rsp) 64 (by omega)
            rw [abi.stack]
            change (c.cpu.regs.get .rsp - 64#64).toNat + 64 = _ at endStack
            omega
          have first := Crypto.HMACSHA256.frame_base_end (a.regs.get .rsp) 136 available
          have second := Crypto.HMACSHA256.frame_base_end (a.regs.get .rsp) 504 avail
          change (a.regs.get .rsp - 136#64).toNat + 136 = _ at first
          change (a.regs.get .rsp - 504#64).toNat + 504 = _ at second
          omega
        exact Nat.le_trans (show 128 ≤ 136 by decide)
          (caller_outside_delta _ ran.entry.memory.frameValid p outside)
      · intro j hj eq
        exact data (eq.symm ▸ caller_region_contains_offset _ ran.entry.memory.digestValid j hj)

theorem dispatch (c : Invocation i base) (abi : HashABI c.cpu a) (loaded : HashLoaded i base a)
    (pc : a.rip = callTarget i base true) (live : a.ms = none)
    (encoded : EncodedByteList (byteView a.mem) (a.regs.get .rdi) (message c.blob c.commitment))
    (ret : canonical (a.mem.readSize .q (a.regs.get .rsp)) = true) :
    ∃ out events, HashRun c a out events ∧ digestAt (byteView out.mem) (a.regs.get .rsi) =
      (Crypto.Reference.sha256 (message c.blob c.commitment)).2 := by
  cases speed : i.accelerated with
  | false =>
    have code : Crypto.X86_64.ImageLoaded (callTarget i base true) a.mem := by
      simpa only [HashLoaded, hashBytes, speed, Bool.false_eq_true, if_false, Crypto.X86_64.ImageLoaded] using loaded
    obtain ⟨out, trace, ran, digest⟩ := execute_hash c.blob c.commitment pc live encoded
      (hash_resources c a speed abi code) ret
    exact ⟨out, trace, .scalar speed ran, digest⟩
  | true =>
    obtain ⟨entry, holds, stores⟩ := Accelerated.resources c speed abi loaded pc live encoded ret
    obtain ⟨out, trace, ran⟩ := Accelerated.execute entry
    exact ⟨out, _, .sha speed ran holds stores, ran.digest⟩

#print axioms dispatch

end Crypto.Kzg.Challenge.X86_64
